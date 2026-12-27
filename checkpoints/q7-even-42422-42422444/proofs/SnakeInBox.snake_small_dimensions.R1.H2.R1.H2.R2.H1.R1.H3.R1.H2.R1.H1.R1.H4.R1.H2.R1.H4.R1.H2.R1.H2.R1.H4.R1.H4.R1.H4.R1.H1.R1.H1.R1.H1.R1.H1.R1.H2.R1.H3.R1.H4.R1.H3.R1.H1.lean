import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s27018 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 109960223064116) (lf 90117) (lf 90117)) (node (lf 1035927981531652230) (lf 126455380754484) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8634004080183119200394) (lf 1117018066946818144) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 206716307161192) (lf 8560289163674697580624) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1302673) (lf 1008911878707740736) (lf 1302673) (lf 1302673)) (node (lf 97318457409680) (lf 128655343173684) (lf 97318457409680) (lf 97318457409680)) (node (lf 14497235140) (lf 107762877497376) (lf 14497235140) (lf 14497235140)) (lf 3244315)) (node (node (lf 12416458901) (lf 126459139121254) (lf 12416458901) (lf 12416458901)) (node (lf 12684992669) (lf 128655074967606) (lf 12684992669) (lf 12684992669)) (node (lf 53332287299617) (lf 127556503011396) (lf 53332287299617) (lf 53332287299617)) (lf 3539291)) (node (node (lf 14966579355) (lf 100067101294632) (lf 14966579355) (lf 14966579355)) (node (lf 13758963909) (lf 112163608510536) (lf 13758963909) (lf 13758963909)) (node (lf 66527500755017) (lf 972878684648833046) (lf 66527500755017) (lf 66527500755017)) (lf 1116978477548142603))) (node (node (node (lf 1597603) (lf 136348502523956) (lf 1597603) (lf 1597603)) (node (lf 129204227498147) (lf 105564659695680) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449747535) (lf 114358605185036) (lf 7449747535) (lf 7449747535)) (lf 17248936159)) (node (node (lf 3288604689) (lf 1008916276754251848) (lf 3288604689) (lf 3288604689)) (node (lf 169328347856916) (lf 1117002666804314164) (lf 169328347856916) (lf 169328347856916)) (node (lf 66526963769431) (lf 130852890460196) (lf 66526963769431) (lf 66526963769431)) (lf 3457321)) (node (node (lf 120407194837147) (lf 900805692213231644) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325087) (lf 1026926280639512634) (lf 12819325087) (lf 12819325087)) (node (lf 1013431976446263456) (lf 127557845188696) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3457393)) (node (node (lf 10805813393) (lf 126450682724392) (lf 10805813393) (lf 10805813393)) (node (lf 56630687948871) (lf 1053965471529566280) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407411962059) (lf 7453250302382673575962) (lf 131407411962059) (lf 131407411962059)) (lf 13691346984))) (node (node (node (lf 581639) (lf 125356539822091) (lf 581639) (lf 581639)) (node (lf 103915728511117) (lf 15302492332) (lf 103915728511117) (lf 103915728511117)) (node (lf 8781650092566125297862) (lf 114359142055956) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17249018049)) (node (node (lf 14161191059) (lf 15705145483) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 128657490919476) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 118758665027626) (lf 1794139) (lf 1794139)) (lf 3408183)) (node (node (lf 1279039888305635348) (lf 8043600157037493141532) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 141300197744817) (lf 1026940574290886714) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108474425509) (lf 7969687071156861091852) (lf 128108474425509) (lf 128108474425509)) (lf 9060024331)) (node (node (lf 11208532131) (lf 112163608395816) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874311) (lf 125359359623264) (lf 57729796874311) (lf 57729796874311)) (node (lf 1076488969238724782) (lf 7969930276531855818784) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 100067101294603))) (node (node (node (lf 86321394720901) (lf 1008908580441292858) (lf 86321394720901) (lf 86321394720901)) (node (lf 12819243183) (lf 15705342124) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322190992) (lf 122055857782806) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3162383)) (node (node (lf 10537312389) (lf 1008926172627337306) (lf 10537312389) (lf 10537312389)) (node (lf 105016045559979) (lf 7379562420672666271798) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690001999) (lf 13960151120) (lf 53332690001999) (lf 53332690001999)) (lf 3547567)) (node (node (lf 846763051944411276) (lf 981870486714236956) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13624713411) (lf 981896881838440512) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777095) (lf 7010456383720266088468) (lf 131407277777095) (lf 131407277777095)) (lf 819740903148535836)) (node (node (lf 125355869642914) (lf 1008926169741606952) (lf 125355869642914) (lf 125355869642914)) (node (lf 128107668906181) (lf 126459138850902) (lf 128107668906181) (lf 128107668906181)) (node (lf 135255098540210) (lf 972878686393663536) (lf 135255098540210) (lf 135255098540210)) (lf 123156845821963)))) (node (node (node (node (lf 1138821) (lf 119855827861556) (lf 1138821) (lf 1138821)) (node (lf 57727649128487) (lf 112162401255478) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912724082885) (lf 1117021365884354662) (lf 114912724082885) (lf 114912724082885)) (lf 141303956299961)) (node (node (lf 1433739) (lf 125357211607104) (lf 1433739) (lf 1433739)) (node (lf 3691421747) (lf 981890277923356724) (lf 3691421747) (lf 3691421747)) (node (lf 14497120404) (lf 122056528871456) (lf 14497120404) (lf 14497120404)) (lf 3440925)) (node (node (lf 101165808402580) (lf 15705342091) (lf 101165808402580) (lf 101165808402580)) (node (lf 35738356211759) (lf 1053962171786674230) (lf 35738356211759) (lf 35738356211759)) (node (lf 12986944728738332016672) (lf 118760544075846) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3375457)) (node (node (lf 8191210140627843104918) (lf 119858310889512) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13490495621) (lf 1035940077903855688) (lf 13490495621) (lf 13490495621)) (node (lf 7047028777) (lf 6272613645666841002010) (lf 7047028777) (lf 7047028777)) (lf 11543863336))) (node (node (node (lf 2483200005) (lf 837769590141796363) (lf 2483200005) (lf 2483200005)) (node (lf 129205167022243) (lf 1035933478955040832) (lf 129205167022243) (lf 129205167022243)) (node (lf 6375989319) (lf 130851279847436) (lf 6375989319) (lf 6375989319)) (lf 16577847487)) (node (node (lf 11879456909) (lf 1035937872303685643) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 15302492212) (lf 34638307581975) (lf 34638307581975)) (node (lf 1549304248956297302) (lf 107763280150566) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3260715)) (node (node (lf 120409073901723) (lf 112161730035740) (lf 120409073901723) (lf 120409073901723)) (node (lf 1581121) (lf 8265042167208377647162) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 130857453863016) (lf 1859683) (lf 1859683)) (lf 3252619)) (node (node (lf 123705863938193) (lf 1008906378532012072) (lf 123705863938193) (lf 123705863938193)) (node (lf 127007083520195) (lf 1117018065336205384) (lf 127007083520195) (lf 127007083520195)) (node (lf 130857656139946) (lf 7453277323980437848090) (lf 130857656139946) (lf 130857656139946)) (lf 123154362794024))) (node (node (node (lf 1138699) (lf 128655075369014) (lf 1138699) (lf 1138699)) (node (lf 846773498580123788) (lf 119858310889558) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6510223433) (lf 130851816718356) (lf 6510223433) (lf 6510223433)) (lf 3227907)) (node (node (lf 12013756563) (lf 123154362794070) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 128657893621812) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224209946) (lf 104465416306736) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3391803)) (node (node (lf 88521223397517) (lf 8043618171436002656284) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115288670369) (lf 8486511182484352008250) (lf 106115288670369) (lf 106115288670369)) (node (lf 127558718603428) (lf 6272631652368769122316) (lf 127558718603428) (lf 127558718603428)) (lf 102263641554955)) (node (node (lf 11476983971) (lf 1035937872303685672) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745221) (lf 15705342156) (lf 57730333745221) (lf 57730333745221)) (node (lf 663601) (lf 7453250307880231714852) (lf 663601) (lf 663601)) (lf 105564660097088))) (node (node (node (lf 95118293049477) (lf 128655343173643) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 864791188308672564) (lf 16040452267) (lf 16040452267)) (node (lf 6107619411) (lf 91269800181786) (lf 6107619411) (lf 6107619411)) (lf 3293455)) (node (node (lf 10256777031044682629126) (lf 1035947770123173978) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015911211163) (lf 918844287360761910) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913153249393488019486) (lf 15973417070) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3342663)) (node (node (lf 4228128799) (lf 1026940572277620764) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 981890277923536960) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526567) (lf 7969714097152671875092) (lf 131407143526567) (lf 131407143526567)) (lf 900805696441352220)) (node (node (lf 125355869642884) (lf 125359358738472) (lf 125355869642884) (lf 125355869642884)) (node (lf 1044953874296258756) (lf 136355146301526) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 8121147447) (lf 8781695110963702595632) (lf 8121147447) (lf 8121147447)) (lf 126455380754443)))) (node (node (node (node (lf 1204359) (lf 123154631229492) (lf 1204359) (lf 1204359)) (node (lf 1333122667527872548) (lf 128655075672118) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 114362968260804) (lf 87970325725196) (lf 114362968260804) (lf 114362968260804)) (lf 1153058410315186392)) (node (node (lf 1695879) (lf 128655746490432) (lf 1695879) (lf 1695879)) (node (lf 12550856883) (lf 128655745876020) (lf 12550856883) (lf 12550856883)) (node (lf 47834326425623) (lf 12349374500) (lf 47834326425623) (lf 47834326425623)) (lf 3178785)) (node (node (lf 118759605141652) (lf 128658296324107) (lf 118759605141652) (lf 118759605141652)) (node (lf 106115691405471) (lf 1035953270835429430) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025179297) (lf 114362765934666) (lf 123710025179297) (lf 123710025179297)) (lf 3514795)) (node (node (lf 53330676293649) (lf 136350985551912) (lf 53330676293649) (lf 53330676293649)) (node (lf 125907840311429) (lf 1035937872303800392) (lf 125907840311429) (lf 125907840311429)) (node (lf 136904835915977) (lf 7453223280784909303834) (lf 136904835915977) (lf 136904835915977)) (lf 102263641554984))) (node (node (node (lf 11074117765) (lf 900819990092513334) (lf 11074117765) (lf 11074117765)) (node (lf 8633913990596238000266) (lf 981894681473007688) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966989007) (lf 91269397528596) (lf 14966989007) (lf 14966989007)) (lf 140753999085758)) (node (node (lf 14027202705) (lf 13691314262) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091763) (lf 119852807929908) (lf 105015777091763) (lf 105015777091763)) (node (lf 1843417) (lf 118758396592166) (lf 1843417) (lf 1843417)) (lf 3309873)) (node (node (lf 8043618172539944263818) (lf 864776894657495068) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1441187619047604256) (lf 1008918479200059450) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369789603) (lf 7969660049559096819724) (lf 15369789603) (lf 15369789603)) (lf 3449251)) (node (node (lf 15101075617) (lf 112162668757032) (lf 15101075617) (lf 15101075617)) (node (lf 1035937878814244998) (lf 126457528238166) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1957999) (lf 7969903251635556663322) (lf 1957999) (lf 1957999)) (lf 15301148683))) (node (node (node (lf 614411) (lf 864793387331960843) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 136350985551958) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573321) (lf 91269531746326) (lf 123709085573321) (lf 123709085573321)) (lf 3482023)) (node (node (lf 29139004465171) (lf 126452897726550) (lf 29139004465171) (lf 29139004465171)) (node (lf 16711688377) (lf 136354743648308) (lf 16711688377) (lf 16711688377)) (node (lf 122610245001371) (lf 114361021104176) (lf 122610245001371) (lf 122610245001371)) (lf 3309887)) (node (node (lf 103914386186381) (lf 1026926278626246684) (lf 103914386186381) (lf 103914386186381)) (node (lf 9445602264933595545776) (lf 128658162794554) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892455) (lf 7453277316283856453644) (lf 1892455) (lf 1892455)) (lf 123154362793995)) (node (node (lf 15235113123) (lf 119860458373160) (lf 15235113123) (lf 15235113123)) (node (lf 12101532535098593321030) (lf 136355146989688) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 679987) (lf 7969786164642314584102) (lf 679987) (lf 679987)) (lf 13691617291))) (node (node (node (lf 6346382602072256233604) (lf 900825487650652224) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450033) (lf 1008906378532012084) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 108861986488346) (lf 1728707) (lf 1728707)) (lf 3162391)) (node (node (lf 12282224791) (lf 1117012563684425818) (lf 12282224791) (lf 12282224791)) (node (lf 855787295844155546) (lf 981896881167351862) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101321375) (lf 118760007204926) (lf 15101321375) (lf 15101321375)) (lf 3195211)) (node (node (lf 6375596055) (lf 1026943870812553244) (lf 6375596055) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 1026940574693539904) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394310) (lf 828750302432985110) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 981870489734168604)) (node (node (lf 88859811084653856798556166) (lf 136355146301480) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175256455500754599946) (lf 9150593986731289870426) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2040055) (lf 999907981276201030) (lf 2040055) (lf 2040055)) (lf 136350985707640)))) (node (node (node (node (lf 1335435) (lf 126452897726516) (lf 1335435) (lf 1335435)) (node (lf 96218878664867) (lf 1008908582655885370) (lf 96218878664867) (lf 96218878664867)) (node (lf 114362968211596) (lf 12349177868) (lf 114362968211596) (lf 114362968211596)) (lf 2097340)) (node (node (lf 7600842271574581133446) (lf 109960223178824) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550824083) (lf 981894675969933364) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151174) (lf 114360215797796) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227941)) (node (node (lf 85232590831888008332066826) (lf 136355146301451) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575599) (lf 1117021362663129142) (lf 12953575599) (lf 12953575599)) (node (lf 141302345441489) (lf 122059750096976) (lf 141302345441489) (lf 141302345441489)) (lf 3539303)) (node (node (lf 10805829789) (lf 5771788328) (lf 10805829789) (lf 10805829789)) (node (lf 56629748359235) (lf 1053962172994633800) (lf 56629748359235) (lf 56629748359235)) (node (lf 128108541542600) (lf 6494019610548032061466) (lf 128108541542600) (lf 128108541542600)) (lf 105557411561483))) (node (node (node (lf 13221798021) (lf 981884783385329718) (lf 13221798021) (lf 13221798021)) (node (lf 103915460059301) (lf 128656283631688) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040714443) (lf 104463537258516) (lf 16040714443) (lf 16040714443)) (lf 2105593)) (node (node (lf 1812127763) (lf 15302492171) (lf 1812127763) (lf 1812127763)) (node (lf 101717107859607) (lf 15704178740) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930377) (lf 96768432144426) (lf 136904298930377) (lf 136904298930377)) (lf 3473717)) (node (node (lf 18143888236565) (lf 125354794975260) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389105) (lf 981886979388653626) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772442819) (lf 6125012663782550487052) (lf 15772442819) (lf 15772442819)) (lf 3187075)) (node (node (lf 2885984291) (lf 125356808290344) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453701) (lf 125358956970074) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943823) (lf 882806692772347936) (lf 16040943823) (lf 16040943823)) (lf 15704612904))) (node (node (node (lf 1663115) (lf 102260353220619) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 128657491591258) (lf 4228243495) (lf 4228243495)) (node (lf 123709085524113) (lf 107762206408726) (lf 123709085524113) (lf 123709085524113)) (lf 3195149)) (node (node (lf 10537312403) (lf 15704612950) (lf 10537312403) (lf 10537312403)) (node (lf 1414164371814629418) (lf 8043618185729653817398) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122060489179290) (lf 130853695766576) (lf 122060489179290) (lf 122060489179290)) (lf 3440961)) (node (node (lf 103914386137229) (lf 1008918477186793500) (lf 103914386137229) (lf 103914386137229)) (node (lf 4765294659) (lf 900825484362317888) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 5682272796012252938260) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 94568469200907)) (node (node (lf 1315073083908046852) (lf 136353133035560) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 119311039013063) (lf 128657490919510) (lf 119311039013063) (lf 119311039013063)) (node (lf 2023603) (lf 972878685722574886) (lf 2023603) (lf 2023603)) (lf 11543863382))) (node (node (node (lf 647215) (lf 105558888153099) (lf 647215) (lf 647215)) (node (lf 106114751783085) (lf 900822184887795764) (lf 106114751783085) (lf 106114751783085)) (node (lf 14564352197) (lf 90170691190816) (lf 14564352197) (lf 14564352197)) (lf 3293463)) (node (node (lf 14563860629) (lf 128657893941344) (lf 14563860629) (lf 14563860629)) (node (lf 12685107373) (lf 981884780365398070) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 111063828348996) (lf 1843297) (lf 1843297)) (lf 3359067)) (node (node (lf 12819112095) (lf 1117018062383415324) (lf 12819112095) (lf 12819112095)) (node (lf 125907571876035) (lf 1035953271506518080) (lf 125907571876035) (lf 125907571876035)) (node (lf 1908841) (lf 7674638250666331865110) (lf 1908841) (lf 1908841)) (lf 1035913683047514123)) (node (node (lf 127005875364007) (lf 11543429172) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314784459) (lf 1053968771272458330) (lf 129207314784459) (lf 129207314784459)) (node (lf 2023607) (lf 8560226107782356140102) (lf 2023607) (lf 2023607)) (lf 102258474123275))))) (node (node (node (node (node (lf 155653) (lf 13691314228) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 15704883252) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478226456714) (lf 1117021365481701472) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 206716307161176) (lf 8560289168072744091736) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1433745) (lf 1008911876090232843) (lf 1433745) (lf 1433745)) (node (lf 105564995960976) (lf 1116994970222805044) (lf 105564995960976) (lf 105564995960976)) (node (lf 14497235092) (lf 108862389141536) (lf 14497235092) (lf 14497235092)) (lf 3277083)) (node (node (lf 14563942549) (lf 126459138850827) (lf 14563942549) (lf 14563942549)) (node (lf 864795044787617948) (lf 1116992771199778870) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1585320401457315920) (lf 130855037943876) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3277151)) (node (node (lf 12819095703) (lf 109962706092072) (lf 12819095703) (lf 12819095703)) (node (lf 125907840344261) (lf 981896882375311432) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500754985) (lf 999900282413105174) (lf 66527500754985) (lf 66527500754985)) (lf 1116978478823964700))) (node (node (node (lf 7158066364012550996100) (lf 136347495333899) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167038635) (lf 981890283426496576) (lf 129205167038635) (lf 129205167038635)) (node (lf 5302214727) (lf 118756651761676) (lf 5302214727) (lf 5302214727)) (lf 17248936127)) (node (node (lf 5436088337) (lf 125357748445256) (lf 5436088337) (lf 5436088337)) (node (lf 1387137825643986964) (lf 13690912820) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426882121) (lf 93469628776486) (lf 66526426882121) (lf 66526426882121)) (lf 3522857)) (node (node (lf 102814874558611) (lf 112160655343644) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819292335) (lf 918844287629197370) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214564909216) (lf 130856380121176) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3482023)) (node (node (lf 12953329821) (lf 15703900200) (lf 12953329821) (lf 12953329821)) (node (lf 98530627489893313900199942) (lf 9150593976835685220424) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407411962027) (lf 7674611231267590848538) (lf 131407411962027) (lf 131407411962027)) (lf 9060401192))) (node (node (node (lf 1237127) (lf 125356540518454) (lf 1237127) (lf 1237127)) (node (lf 103915460010125) (lf 126457528811622) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 118757188632596) (lf 1712209) (lf 1712209)) (lf 17248821441)) (node (node (lf 10403111059) (lf 136353133158520) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 1117012562409111604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909840411) (lf 122057199960106) (lf 52232909840411) (lf 52232909840411)) (lf 3424567)) (node (node (lf 1279039888305635340) (lf 1026920781068025884) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115557171377) (lf 1053962172055109690) (lf 106115557171377) (lf 106115557171377)) (node (lf 125909316706469) (lf 6272613637970259607564) (lf 125909316706469) (lf 125909316706469)) (lf 11543830539)) (node (node (lf 11476967587) (lf 109956934729768) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745223) (lf 128657894506592) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449747505) (lf 8560226086891635212320) (lf 7449747505) (lf 7449747505)) (lf 100067101990966))) (node (node (node (lf 95118293082253) (lf 125356808290315) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040468655) (lf 136354744074360) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322158224) (lf 127553416003606) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3211535)) (node (node (lf 1237015) (lf 125358956404826) (lf 1237015) (lf 1237015)) (node (lf 105016045559963) (lf 8043645207327418089526) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690001951) (lf 14497022040) (lf 53332690001951) (lf 53332690001951)) (lf 3195205)) (node (node (lf 846764701413179532) (lf 125354795253788) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 14161584323) (lf 125358017347648) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777063) (lf 7969687075554907602964) (lf 131407277777063) (lf 131407277777063)) (lf 837755296490422283)) (node (node (lf 1026915284114751620) (lf 125358956036136) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668971721) (lf 15705342038) (lf 128107668971721) (lf 128107668971721)) (node (lf 2023543) (lf 1044936280431722544) (lf 2023543) (lf 2023543)) (lf 123156846174304)))) (node (node (node (node (lf 1204357) (lf 119852807651339) (lf 1204357) (lf 1204357)) (node (lf 57727649128485) (lf 100067101556790) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912724082829) (lf 81373255860236) (lf 114912724082829) (lf 114912724082829)) (lf 136905775456441)) (node (node (lf 1695883) (lf 1035933476472012864) (lf 1695883) (lf 1695883)) (node (lf 3959857203) (lf 1008911876090232884) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 127554087092256) (lf 52232775721031) (lf 52232775721031)) (lf 3490077)) (node (node (lf 118757994446996) (lf 136354743771256) (lf 118757994446996) (lf 118757994446996)) (node (lf 35738356211743) (lf 9150566945342316298294) (lf 35738356211743) (lf 35738356211743)) (node (lf 1585320401054597152) (lf 122059079008326) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3408225)) (node (node (lf 1318945) (lf 123156845821992) (lf 1318945) (lf 1318945)) (node (lf 125907571875973) (lf 128656552296520) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500509225) (lf 7010483408616565243930) (lf 66527500509225) (lf 66527500509225)) (lf 9060122664))) (node (node (node (lf 4630683653) (lf 837769595577647158) (lf 4630683653) (lf 4630683653)) (node (lf 6862972516324592599178) (lf 1116998272247857216) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731143) (lf 82473304375316) (lf 7449731143) (lf 7449731143)) (lf 16577716415)) (node (node (lf 14026940557) (lf 128656283328584) (lf 14026940557) (lf 14026940557)) (node (lf 11437512784544503578662) (lf 126457528238132) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1549304248486510664) (lf 108862791794726) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3309867)) (node (node (lf 120409073868947) (lf 981879287236476956) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356162593) (lf 1026930678686089274) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023779) (lf 5534689831825006821388) (lf 15504023779) (lf 15504023779)) (lf 3375481)) (node (node (lf 123708011454621) (lf 125356539822120) (lf 123708011454621) (lf 123708011454621)) (node (lf 127007486173379) (lf 1117021363871088712) (lf 127007486173379) (lf 127007486173379)) (node (lf 130857655943338) (lf 909828290133966874) (lf 130857655943338) (lf 130857655943338)) (lf 123151745089547))) (node (node (node (lf 106507) (lf 128655075401782) (lf 106507) (lf 106507)) (node (lf 846771849111306380) (lf 15302230102) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436416017) (lf 84672461881366) (lf 5436416017) (lf 5436416017)) (lf 3260675)) (node (node (lf 14161240211) (lf 123151745466379) (lf 14161240211) (lf 14161240211)) (node (lf 12953526455) (lf 1117015860944044084) (lf 12953526455) (lf 12953526455)) (node (lf 1558295504352788506) (lf 107763951239216) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3440955)) (node (node (lf 103914654638235) (lf 1026922980091314204) (lf 103914654638235) (lf 103914654638235)) (node (lf 141300197695665) (lf 1053965470590042170) (lf 141300197695665) (lf 141300197695665)) (node (lf 1044961022799544484) (lf 6272640659568023879692) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 105562176487435)) (node (node (lf 12013854883) (lf 128656282812456) (lf 12013854883) (lf 12013854883)) (node (lf 57730333810761) (lf 136354744336504) (lf 57730333810761) (lf 57730333810761)) (node (lf 1657385142991847472) (lf 7305703376888051138596) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 105564659515403))) (node (node (node (lf 112710479093893) (lf 128655343837242) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226791) (lf 112162400288820) (lf 12819226791) (lf 12819226791)) (node (lf 5839151171) (lf 93468823470106) (lf 5839151171) (lf 5839151171)) (lf 3178773)) (node (node (lf 10256777044239291965446) (lf 1035947767908483083) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 102816351084699) (lf 900819986804178998) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025195727) (lf 107764890763326) (lf 123710025195727) (lf 123710025195727)) (lf 3424585)) (node (node (lf 2080595991) (lf 8486484144393913319452) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 125357211172928) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941383) (lf 7453250299084138692628) (lf 135805726941383) (lf 135805726941383)) (lf 112160656121884)) (node (node (lf 1368103) (lf 126459138850856) (lf 1368103) (lf 1368103)) (node (lf 1044953874766045382) (lf 1026943874973302874) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7986798679) (lf 891817192172601406) (lf 7986798679) (lf 7986798679)) (lf 15704883211)))) (node (node (node (node (lf 1335431) (lf 15301926964) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 1116992774689718326) (lf 1400875) (lf 1400875)) (node (lf 936861435992506508) (lf 90169349013516) (lf 936861435992506508) (lf 936861435992506508)) (lf 1153058410315186360)) (node (node (lf 1433759) (lf 1116998269764829248) (lf 1433759) (lf 1433759)) (node (lf 12282388643) (lf 1116998268757737524) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 107763145932836) (lf 52232641372183) (lf 52232641372183)) (lf 3211553)) (node (node (lf 1269787) (lf 1117019160485757030) (lf 1269787) (lf 1269787)) (node (lf 12953575611) (lf 128658162761782) (lf 12953575611) (lf 12953575611)) (node (lf 141302345490641) (lf 118760812511306) (lf 141302345490641) (lf 141302345490641)) (lf 3539297)) (node (node (lf 10625612834976808796176) (lf 105557411659816) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15369543813) (lf 128656282927176) (lf 15369543813) (lf 15369543813)) (node (lf 136904835899593) (lf 6272640667264605274138) (lf 136904835899593) (lf 136904835899593)) (lf 102258474024971))) (node (node (node (lf 13221601413) (lf 112162400952374) (lf 13221601413) (lf 13221601413)) (node (lf 8633913991695749628042) (lf 1008916279237279816) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040730831) (lf 93468420816916) (lf 16040730831) (lf 16040730831)) (lf 140753998954686)) (node (node (lf 936845490254913676) (lf 119860458774618) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 101717107957927) (lf 123151745466420) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885001) (lf 122056931524646) (lf 16711885001) (lf 16711885001)) (lf 3375413)) (node (node (lf 8043618171440365453450) (lf 112160655441948) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 175926222913568) (lf 125358017298490) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772475619) (lf 5682272791614206427148) (lf 15772475619) (lf 15772475619)) (lf 3473785)) (node (node (lf 8265006124671624773776) (lf 102260353220648) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1035941177416278150) (lf 15705145430) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16040943847) (lf 8191264180520473935898) (lf 16040943847) (lf 16040943847)) (lf 15301959720))) (node (node (node (lf 1155211) (lf 900822189115768890) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 1008926174841929818) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556937) (lf 93468555034646) (lf 123709085556937) (lf 123709085556937)) (lf 3547567)) (node (node (lf 1243008891726479364) (lf 126450683002891) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 136352328261814) (lf 128658296324148) (lf 136352328261814) (lf 136352328261814)) (node (lf 120410684874907) (lf 118759067680816) (lf 120410684874907) (lf 120410684874907)) (lf 3350935)) (node (node (lf 88521223348365) (lf 8265042150715703230492) (lf 88521223348365) (lf 88521223348365)) (node (lf 9445602264933595545760) (lf 1117018064396681274) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 57731273252903) (lf 909828289194442764) (lf 57731273252903) (lf 57731273252903)) (lf 126452897726475)) (node (node (lf 8338730055520019054755) (lf 123158993305640) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12101532535098593321028) (lf 1008926169741606998) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1666396739890462770) (lf 8191147093527231856678) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 13691617419))) (node (node (node (lf 7526974222789667537028) (lf 112163072041024) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4362477609) (lf 125356539822132) (lf 4362477609) (lf 4362477609)) (node (lf 1728659) (lf 114359544709146) (lf 1728659) (lf 1728659)) (lf 3211543)) (node (node (lf 819742003734659206) (lf 125359359058016) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 846779546229620890) (lf 125358017265718) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14967070927) (lf 122058542137406) (lf 14967070927) (lf 14967070927)) (lf 3359063)) (node (node (lf 86441664369572614550798358) (lf 9150593952646429409308) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1613893) (lf 1053962172457762880) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 7969714098252183502870) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 981870486713761803)) (node (node (lf 88859811120685952352403462) (lf 100067101294644) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206509478091) (lf 1035953273251348570) (lf 129206509478091) (lf 129206509478091)) (node (lf 16712130791) (lf 1044943977549987910) (lf 16712130791) (lf 16712130791)) (lf 100064618266676)))) (node (node (node (node (lf 1597579) (lf 126450682724363) (lf 1597579) (lf 1597579)) (node (lf 102816082665643) (lf 125356809224250) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695823) (lf 107761535320076) (lf 1695823) (lf 1695823)) (lf 17249001711)) (node (node (lf 2214731789) (lf 109960491614280) (lf 2214731789) (lf 2214731789)) (node (lf 837769598262853778) (lf 1008916274136809524) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103367511432038939215151126) (lf 118758262374436) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211559)) (node (node (lf 85232590957989897410068490) (lf 136355146457208) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953575583) (lf 918839889582620730) (lf 12953575583) (lf 12953575583)) (node (lf 123709622460577) (lf 127557308317776) (lf 123709622460577) (lf 123709622460577)) (lf 3285391)) (node (node (lf 123705863954589) (lf 119852807651368) (lf 123705863954589) (lf 123705863954589)) (node (lf 47834058006599) (lf 9150566955237920948296) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117020816129425608) (lf 828755800259641370) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 109960223064104))) (node (node (node (lf 1105927) (lf 981884780365135883) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 1117002670294368328) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 107762072190996) (lf 14966972615) (lf 14966972615)) (lf 2105569)) (node (node (lf 10134659219) (lf 15302492299) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 136347495612468) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272265) (lf 107763548586026) (lf 15101272265) (lf 15101272265)) (lf 3506485)) (node (node (lf 18143888236557) (lf 128653329858588) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389089) (lf 1008908577555529786) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772442787) (lf 6272586616372495335436) (lf 15772442787) (lf 15772442787)) (lf 3219847)) (node (node (lf 2886000675) (lf 900825483422728232) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964805) (lf 1035947774753685594) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943791) (lf 891813892027105312) (lf 16040943791) (lf 16040943791)) (lf 136348502523944))) (node (node (node (lf 1155085) (lf 102263910219834) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 1117012565899018330) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322191048) (lf 108861718052886) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3244301)) (node (node (lf 10537312389) (lf 136348502523990) (lf 10537312389) (lf 10537312389)) (node (lf 1414164371814629402) (lf 8264979114614571089974) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 120410617757850) (lf 12752191550) (lf 120410617757850) (lf 120410617757850)) (lf 3473729)) (node (node (lf 720662262378037388) (lf 125358017052700) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5033730115) (lf 1026930679088742464) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118798886) (lf 5903633724897170210836) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 94568470110236)) (node (node (lf 125905692565667) (lf 119852807929896) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107132035271) (lf 125359358738518) (lf 128107132035271) (lf 128107132035271)) (node (lf 1859795) (lf 7969885243834116915238) (lf 1859795) (lf 1859795)) (lf 119858310889483))) (node (node (node (lf 81605370723245044590002182) (lf 105562445103168) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 112162668757044) (lf 106114751766673) (lf 106114751766673)) (node (lf 14564352149) (lf 91270202834976) (lf 14564352149) (lf 14564352149)) (lf 3326231)) (node (node (lf 12416458903) (lf 128657893621771) (lf 12416458903) (lf 12416458903)) (node (lf 12685107357) (lf 1008906378532274230) (lf 12685107357) (lf 12685107357)) (node (lf 53332690018385) (lf 114362363281476) (lf 53332690018385) (lf 53332690018385)) (lf 3391835)) (node (node (lf 14966595743) (lf 9150620974244193681436) (lf 14966595743) (lf 14966595743)) (node (lf 13758931139) (lf 128658162843712) (lf 13758931139) (lf 13758931139)) (node (lf 8121032807) (lf 7969786155846221561878) (lf 8121032807) (lf 8121032807)) (lf 128653330538524)) (node (node (lf 819750800901554310) (lf 119858310889524) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314800843) (lf 1117021365079048282) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781943) (lf 8191327255104513048646) (lf 16577781943) (lf 16577781943)) (lf 102263909990452))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9060401204) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 136350985551924) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634058123378647646346) (lf 1117019166726881382) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 206716307046488)) (node (node (lf 1695889) (lf 125357211574336) (lf 1695889) (lf 1695889)) (node (lf 105564995944592) (lf 900825483422728244) (lf 105564995944592) (lf 105564995944592)) (node (lf 118761350267028) (lf 114359947362336) (lf 118761350267028) (lf 118761350267028)) (lf 3375389)) (node (node (lf 14564139157) (lf 15705342087) (lf 14564139157) (lf 14564139157)) (node (lf 1564735) (lf 8265123229802647207990) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315872) (lf 111063962566726) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3318163)) (node (node (lf 14966579351) (lf 13691617320) (lf 14966579351) (lf 14966579351)) (node (lf 112713432342661) (lf 1008918480139583560) (lf 112713432342661) (lf 112713432342661)) (node (lf 8121032777) (lf 7305766419586253045782) (lf 8121032777) (lf 8121032777)) (lf 11543830568))) (node (node (node (lf 1409392645) (lf 136348770959412) (lf 1409392645) (lf 1409392645)) (node (lf 129204361715875) (lf 1008911881190768704) (lf 129204361715875) (lf 129204361715875)) (node (lf 6375989323) (lf 122055186694156) (lf 6375989323) (lf 6375989323)) (lf 17248805055)) (node (node (lf 5436219409) (lf 125357748478024) (lf 5436219409) (lf 5436219409)) (node (lf 169328347742228) (lf 119860458373172) (lf 169328347742228) (lf 169328347742228)) (node (lf 66526963769417) (lf 96768163708966) (lf 66526963769417) (lf 66526963769417)) (lf 3195179)) (node (node (lf 120407060603027) (lf 981870486713860124) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819292319) (lf 900822185827434554) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214564843680) (lf 127558247841886) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3359091)) (node (node (lf 15100813469) (lf 900819985864507432) (lf 15100813469) (lf 15100813469)) (node (lf 98531217821735768226848774) (lf 1035953272043389000) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407411765419) (lf 8781415875692177211418) (lf 131407411765419) (lf 131407411765419)) (lf 5771689995))) (node (node (node (lf 1368199) (lf 1035927978913873974) (lf 1368199) (lf 1368199)) (node (lf 846773498580123812) (lf 15705145516) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 53331750412361) (lf 122055723565076) (lf 53331750412361) (lf 53331750412361)) (lf 3162371)) (node (node (lf 12013723795) (lf 136353133035531) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 125359358738484) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154224275530) (lf 130853293113386) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3522871)) (node (node (lf 1279038238836817932) (lf 1053942378832248860) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115557171361) (lf 9150566947541339553850) (lf 106115557171361) (lf 106115557171361)) (node (lf 128108474179749) (lf 7010483400919983849484) (lf 128108474179749) (lf 128108474179749)) (lf 9060122635)) (node (node (lf 12013838499) (lf 1008916274136809512) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852101) (lf 1117015866581385312) (lf 48933703852101) (lf 48933703852101)) (node (lf 860241) (lf 8560262115688654241824) (lf 860241) (lf 860241)) (lf 102266124582923))) (node (node (node (lf 112710479126669) (lf 1035930177937129530) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745452199) (lf 1117019162968784998) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229187940496) (lf 130851950936086) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3244303)) (node (node (lf 47832447049751) (lf 125358956036107) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916399648923) (lf 1026926280371077174) (lf 103916399648923) (lf 103916399648923)) (node (lf 52232909938767) (lf 14899675230) (lf 52232909938767) (lf 52232909938767)) (lf 3162439)) (node (node (lf 2214846491) (lf 128653330137116) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 128656552230976) (lf 15235326147) (lf 15235326147)) (node (lf 135805324288199) (lf 6272613642368306118676) (lf 135805324288199) (lf 135805324288199)) (lf 837755301926486044)) (node (node (lf 125355399856260) (lf 1035947767908483112) (lf 125355399856260) (lf 125355399856260)) (node (lf 8560262142083443769540) (lf 136354743648342) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8121147495) (lf 7969885249331675054128) (lf 8121147495) (lf 8121147495)) (lf 15302230027)))) (node (node (node (node (lf 1335429) (lf 119856096297012) (lf 1335429) (lf 1335429)) (node (lf 10920940892388331929636) (lf 981884785868357686) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 112713566560397) (lf 82472767504396) (lf 112713566560397) (lf 112713566560397)) (lf 141303956185273)) (node (node (lf 1302663) (lf 1035933474257109003) (lf 1302663) (lf 1302663)) (node (lf 3557187603) (lf 125357210992692) (lf 3557187603) (lf 3557187603)) (node (lf 52232775720983) (lf 91270471270436) (lf 52232775720983) (lf 52232775720983)) (lf 3522845)) (node (node (lf 118759605059732) (lf 136354743648267) (lf 118759605059732) (lf 118759605059732)) (node (lf 96111964126363120197550110) (lf 1026943872557383734) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025179345) (lf 127556637229126) (lf 123710025179345) (lf 123710025179345)) (lf 3440993)) (node (node (lf 53330676293663) (lf 15302230056) (lf 53330676293663) (lf 53330676293663)) (node (lf 15369609413) (lf 1117004871196672072) (lf 15369609413) (lf 15369609413)) (node (lf 136904835916005) (lf 7453205266386399789082) (lf 136904835916005) (lf 136904835916005)) (lf 100064618266664))) (node (node (node (lf 4630814725) (lf 864791193073483830) (lf 4630814725) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 112163609215048) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448523) (lf 84672327663636) (lf 14027448523) (lf 14027448523)) (lf 16040845503)) (node (node (lf 11879587985) (lf 1117002667811340360) (lf 11879587985) (lf 11879587985)) (node (lf 11437512784544503578646) (lf 15705145396) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101272265) (lf 111061815083046) (lf 15101272265) (lf 15101272265)) (lf 3178801)) (node (node (lf 6862900449933387776138) (lf 125355869569052) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926223028272) (lf 9150485882748046737466) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772459235) (lf 6272559594774731063308) (lf 15772459235) (lf 15772459235)) (lf 3408249)) (node (node (lf 12953329809) (lf 128655074705448) (lf 12953329809) (lf 12953329809)) (node (lf 927851487757353094) (lf 123158993305686) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 129207784521898) (lf 7453340374375221149722) (lf 129207784521898) (lf 129207784521898)) (lf 123154631229480))) (node (node (node (lf 221195) (lf 1116992772206690358) (lf 221195) (lf 221195)) (node (lf 846773498580074636) (lf 126455380754518) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912858317001) (lf 87970996813846) (lf 114912858317001) (lf 114912858317001)) (lf 3318163)) (node (node (lf 7748434236364146507923) (lf 15301926998) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 126459138850868) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245066955) (lf 108863462883376) (lf 122610245066955) (lf 122610245066955)) (lf 3506491)) (node (node (lf 86322065875085) (lf 9150422815860589019164) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197630113) (lf 9150593969139103825978) (lf 141300197630113) (lf 141300197630113)) (node (lf 125909249589412) (lf 828755799320117260) (lf 125909249589412) (lf 125909249589412)) (lf 109960223064075)) (node (node (lf 15235080355) (lf 1117002666804314152) (lf 15235080355) (lf 15235080355)) (node (lf 99135754527527676485877828) (lf 128658297159782) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 974899) (lf 7231916401692590342182) (lf 974899) (lf 974899)) (lf 109962706608200))) (node (node (node (lf 112711552835717) (lf 1116994971229945914) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452263) (lf 100061329932340) (lf 16040452263) (lf 16040452263)) (node (lf 5839151123) (lf 96767358402586) (lf 5839151123) (lf 5839151123)) (lf 3195157)) (node (node (lf 84023517546408279781031942) (lf 1117012563415990362) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 855787295844221098) (lf 1026930678417653814) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101321435) (lf 108864402407486) (lf 15101321435) (lf 15101321435)) (lf 3457353)) (node (node (lf 4228112411) (lf 1053962170041843740) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 128655746056256) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941351) (lf 5903651740395191353366) (lf 135805726941351) (lf 135805726941351)) (lf 85770967367708)) (node (node (lf 56628540153895) (lf 15705341992) (lf 56628540153895) (lf 56628540153895)) (node (lf 1044953874766045380) (lf 8486511200076538052698) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 7986798647) (lf 972881985465417790) (lf 7986798647) (lf 7986798647)) (lf 136350985674872)))) (node (node (node (node (lf 1597575) (lf 15301246987) (lf 1597575) (lf 1597575)) (node (lf 10994520702000933650442) (lf 112162669690938) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114362968260748) (lf 91268860657676) (lf 114362968260748) (lf 114362968260748)) (lf 1153058410315055288)) (node (node (lf 1695903) (lf 1116998268757737483) (lf 1695903) (lf 1695903)) (node (lf 12282388627) (lf 112163608395828) (lf 12282388627) (lf 12282388627)) (node (lf 65427317907479) (lf 108862657576996) (lf 65427317907479) (lf 65427317907479)) (lf 3244321)) (node (node (lf 50031738724379) (lf 1117019159478976523) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691372703) (lf 1117018064128245814) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025113761) (lf 127556905664586) (lf 123710025113761) (lf 123710025113761)) (lf 3359079)) (node (node (lf 10625756950164884652048) (lf 109955995041832) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8412634141899923931268) (lf 1117002666804428872) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1117020816129425608) (lf 828753601236353050) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 102263909990440))) (node (node (node (lf 11074183301) (lf 100064618528822) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 125357748748360) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 96766955749396) (lf 13893198023) (lf 13893198023)) (lf 140753462083774)) (node (node (lf 1543675923) (lf 123158993625184) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 15301525556) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777865) (lf 127554489745446) (lf 1777865) (lf 1777865)) (lf 3391797)) (node (node (lf 8043618172539877081226) (lf 85767678754844) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691421881) (lf 128656552181818) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007363) (lf 5903633720499123699724) (lf 15504007363) (lf 15504007363)) (lf 3506553)) (node (node (lf 1335331) (lf 981886979388424232) (lf 1335331) (lf 1335331)) (node (lf 1035941177349128326) (lf 136353133035606) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411994831) (lf 8560199061995336056858) (lf 131407411994831) (lf 131407411994831)) (lf 126452897726504))) (node (node (node (lf 1269899) (lf 112162668757003) (lf 1269899) (lf 1269899)) (node (lf 4228259887) (lf 125358956707930) (lf 4228259887) (lf 4228259887)) (node (lf 114912724066449) (lf 96767089967126) (lf 114912724066449) (lf 114912724066449)) (lf 3383707)) (node (node (lf 10537312403) (lf 126453166162006) (lf 10537312403) (lf 10537312403)) (node (lf 1531963) (lf 136355146301492) (lf 1531963) (lf 1531963)) (node (lf 122060489244874) (lf 122057602613296) (lf 122060489244874) (lf 122060489244874)) (lf 3375425)) (node (node (lf 103914654638229) (lf 1026930676672823324) (lf 103914654638229) (lf 103914654638229)) (node (lf 9445602264933595480224) (lf 1117021362931564602) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 56631493189671) (lf 7453376395475658784780) (lf 56631493189671) (lf 56631493189671)) (lf 136348502523915)) (node (node (lf 1351717) (lf 15302492200) (lf 1351717) (lf 1351717)) (node (lf 119310502125765) (lf 125358956036182) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023651) (lf 8560081975002093977638) (lf 2023651) (lf 2023651)) (lf 11543830614))) (node (node (node (lf 7527046280383705464964) (lf 112163071459339) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362477585) (lf 128655074705460) (lf 4362477585) (lf 4362477585)) (node (lf 14698569923) (lf 118757591285786) (lf 14698569923) (lf 14698569923)) (lf 3227927)) (node (node (lf 10805764245) (lf 1035951068658057312) (lf 10805764245) (lf 10805764245)) (node (lf 855786745484361882) (lf 128656552149046) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14967070879) (lf 127556100358206) (lf 14967070879) (lf 14967070879)) (lf 3490135)) (node (node (lf 10805829787) (lf 1035953269090598940) (lf 10805829787) (lf 10805829787)) (node (lf 1459205866317692932) (lf 9150566950839874437184) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 9076843046387410583718) (lf 6494001593950499291158) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 981870490002604060)) (node (node (lf 100617059360931) (lf 109962706092084) (lf 100617059360931) (lf 100617059360931)) (node (lf 120410282221763) (lf 128658163056730) (lf 120410282221763) (lf 120410282221763)) (node (lf 16712130743) (lf 1044953873154637912) (lf 16712130743) (lf 16712130743)) (lf 100059182432267)))) (node (node (node (node (lf 1335443) (lf 15704580148) (lf 1335443) (lf 1335443)) (node (lf 129204361732267) (lf 900825490133680192) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436465223) (lf 108861046964236) (lf 5436465223) (lf 5436465223)) (lf 17249001695)) (node (node (lf 3288473613) (lf 981894678989979720) (lf 3288473613) (lf 3288473613)) (node (lf 29140480991253) (lf 125357747929140) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777753) (lf 122056797306916) (lf 1777753) (lf 1777753)) (lf 3260711)) (node (node (lf 87421711769747) (lf 85765396955164) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819325111) (lf 8043645209526441345082) (lf 12819325111) (lf 12819325111)) (node (lf 141302345375905) (lf 130855843250256) (lf 141302345375905) (lf 141302345375905)) (lf 3408241)) (node (node (lf 12953329823) (lf 123151745187880) (lf 12953329823) (lf 12953329823)) (node (lf 56630687899719) (lf 1026943873765343304) (lf 56630687899719) (lf 56630687899719)) (node (lf 136355080093896) (lf 7010528444612839030810) (lf 136355080093896) (lf 136355080093896)) (lf 109960491499560))) (node (node (node (lf 188423) (lf 1008906381149601846) (lf 188423) (lf 188423)) (node (lf 103915460059277) (lf 119860459044954) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040714439) (lf 108861583835156) (lf 16040714439) (lf 16040714439)) (lf 2105537)) (node (node (lf 10403094675) (lf 126457528238091) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841255) (lf 125358956036148) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711950553) (lf 108863060230186) (lf 16711950553) (lf 16711950553)) (lf 3522869)) (node (node (lf 15944730714125) (lf 1116978477548339228) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197744825) (lf 125356808519738) (lf 141300197744825) (lf 141300197744825)) (node (lf 8634112179769926238370) (lf 7010456379322219577356) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3416479)) (node (node (lf 3422871587) (lf 112163071459368) (lf 3422871587) (lf 3422871587)) (node (lf 57729259987013) (lf 128657491853402) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911055) (lf 7969885240535582031904) (lf 16040911055) (lf 16040911055)) (lf 11543150603))) (node (node (node (lf 9887580933094851559428) (lf 981886982408585274) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11879702699) (lf 125359359361120) (lf 11879702699) (lf 11879702699)) (node (lf 8265082710607389065360) (lf 114359276273686) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3260685)) (node (node (lf 1286293) (lf 136347495612427) (lf 1286293) (lf 1286293)) (node (lf 1414162721943142426) (lf 1026922981836144694) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1826911) (lf 13154844740) (lf 1826911) (lf 1826911)) (lf 3506497)) (node (node (lf 846764701413228692) (lf 128656551936028) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 5033746499) (lf 9150485886046581620800) (lf 5033746499) (lf 5033746499)) (node (lf 108203214755541699262988326) (lf 6125012668180596998164) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 85770967089180)) (node (node (lf 125905692565637) (lf 15301525544) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107668906183) (lf 1035951066443415638) (lf 128107668906183) (lf 128107668906183)) (node (lf 1859763) (lf 8191291208715307974694) (lf 1859763) (lf 1859763)) (lf 119858311290970))) (node (node (node (lf 1187979) (lf 981890280943468608) (lf 1187979) (lf 1187979)) (node (lf 864788446912544912) (lf 1008908577555300404) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14161584277) (lf 96767761055776) (lf 14161584277) (lf 14161584277)) (lf 3162395)) (node (node (lf 14563942551) (lf 1117015861950873696) (lf 14563942551) (lf 14563942551)) (node (lf 12953559213) (lf 125356540084278) (lf 12953559213) (lf 12953559213)) (node (lf 53332690018337) (lf 118760409858116) (lf 53332690018337) (lf 53332690018337)) (lf 3440987)) (node (node (lf 10671579287) (lf 1117021360918298652) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311491) (lf 1117018064799334464) (lf 125907840311491) (lf 125907840311491)) (node (lf 7047274569) (lf 855785094336987158) (lf 7047274569) (lf 7047274569)) (lf 128653329661963)) (node (node (lf 1035923583015338118) (lf 123156845822004) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314768067) (lf 1035953273654001760) (lf 129207314768067) (lf 129207314768067)) (node (lf 2039929) (lf 8560262136579375169606) (lf 2039929) (lf 2039929)) (lf 105562176487476))))) (node (node (node (node (node (lf 1106053) (lf 5771788299) (lf 1106053) (lf 1106053)) (node (lf 57727112241189) (lf 900819992575541302) (lf 57727112241189) (lf 57727112241189)) (node (lf 8634058124478159274122) (lf 136355147186296) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 141303956300009)) (node (node (lf 1302667) (lf 125357210992651) (lf 1302667) (lf 1302667)) (node (lf 1466419) (lf 112163071459380) (lf 1466419) (lf 1466419)) (node (lf 14094467220) (lf 118757993938976) (lf 14094467220) (lf 14094467220)) (lf 3391773)) (node (node (lf 14564139169) (lf 15705341963) (lf 14564139169) (lf 14564139169)) (node (lf 35738356244535) (lf 1026940574022451254) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457250336) (lf 114362497499206) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3342687)) (node (node (lf 14966841503) (lf 11543429160) (lf 14966841503) (lf 14966841503)) (node (lf 15369576645) (lf 125358017413192) (lf 15369576645) (lf 15369576645)) (node (lf 8121032745) (lf 6125039693076896153626) (lf 8121032745) (lf 8121032745)) (lf 11543052299))) (node (node (node (lf 2483134469) (lf 837769595309211702) (lf 2483134469) (lf 2483134469)) (node (lf 129205167055019) (lf 125357211877440) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449731147) (lf 127552744914956) (lf 7449731147) (lf 7449731147)) (lf 16577847519)) (node (node (lf 10805715085) (lf 1035937874518523976) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 123158993305652) (lf 1499191) (lf 1499191)) (node (lf 12691900407449987498056) (lf 12349390886) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3244331)) (node (node (lf 120409073885339) (lf 125354794876956) (lf 120409073885339) (lf 120409073885339)) (node (lf 7084410014100092207262) (lf 8043681238323460374586) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1153045214162190496) (lf 130856782774366) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3391859)) (node (node (lf 106113677893777) (lf 981884780365135912) (lf 106113677893777) (lf 106113677893777)) (node (lf 98531217821735768159698950) (lf 128658162909256) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130857656139978) (lf 7305703371390492999706) (lf 130857656139978) (lf 130857656139978)) (lf 119855827861544))) (node (node (node (lf 1630343) (lf 1035927976698888203) (lf 1630343) (lf 1630343)) (node (lf 792728653582860428) (lf 136353133461624) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465225) (lf 127553281785876) (lf 5436465225) (lf 5436465225)) (lf 3195139)) (node (node (lf 14161207443) (lf 119855827861590) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 1035951066443415604) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154224275482) (lf 12349472816) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3359035)) (node (node (lf 88521223397525) (lf 918836589034422300) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115557105825) (lf 1026943872825819194) (lf 106115557105825) (lf 106115557105825)) (node (lf 127558718603460) (lf 7969714092754625363980) (lf 127558718603460) (lf 127558718603460)) (lf 100064618266635)) (node (node (lf 15235063971) (lf 125357747929128) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874309) (lf 126459139686502) (lf 57729796874309) (lf 57729796874309)) (node (lf 860209) (lf 8560289137286418513952) (lf 860209) (lf 860209)) (lf 102266125246522))) (node (node (node (lf 112711552868493) (lf 1035930175722176523) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226795) (lf 136355146727544) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 87971265249306) (lf 1728595) (lf 1728595)) (lf 3260687)) (node (node (lf 10256632915856606773254) (lf 125358956437594) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911276699) (lf 1053947878135300150) (lf 105015911276699) (lf 105015911276699)) (node (lf 105784551419033653416149022) (lf 15570763880) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3260743)) (node (node (lf 2214846487) (lf 1116978477548617756) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 1117004870659801152) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 7010483405318030360596) (lf 128108608413863) (lf 128108608413863)) (lf 864776894657298443)) (node (node (lf 1026915284114751620) (lf 1117012562409111592) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 972891882211819716) (lf 1117019159478976598) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8121147479) (lf 8560181059691454447664) (lf 8121147479) (lf 8121147479)) (lf 15302230155)))) (node (node (node (node (lf 1597573) (lf 123154362794036) (lf 1597573) (lf 1597573)) (node (lf 1333122667527872550) (lf 125356540788790) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 114912724033677) (lf 84671790792716) (lf 114912724033677) (lf 114912724033677)) (lf 136904835801273)) (node (node (lf 1433735) (lf 128655745875979) (lf 1433735) (lf 1433735)) (node (lf 3959873587) (lf 1035933474257109044) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 96768029491236) (lf 48934106488855) (lf 48934106488855)) (lf 3490079)) (node (node (lf 118759605141654) (lf 136354743804024) (lf 118759605141654) (lf 118759605141654)) (node (lf 106115691405495) (lf 1053965470321606710) (lf 106115691405495) (lf 106115691405495)) (node (lf 141302345490649) (lf 130855172161606) (lf 141302345490649) (lf 141302345490649)) (lf 3490145)) (node (node (lf 53330676293661) (lf 15704883240) (lf 53330676293661) (lf 53330676293661)) (node (lf 13758931077) (lf 125357748043848) (lf 13758931077) (lf 13758931077)) (node (lf 128108608659657) (lf 7969714100451206758426) (lf 128108608659657) (lf 128108608659657)) (lf 100059182333963))) (node (node (node (lf 10000375941) (lf 864791188308672523) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695816810634) (lf 109962706206792) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027448519) (lf 87970862596116) (lf 14027448519) (lf 14027448519)) (lf 140753999085790)) (node (node (lf 14027071633) (lf 1117002668079775816) (lf 14027071633) (lf 14027071633)) (node (lf 11437512780695877238806) (lf 136353133035572) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711950553) (lf 114360350015526) (lf 16711950553) (lf 16711950553)) (lf 3260721)) (node (node (lf 8043492070650799079562) (lf 1116987276057837596) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926223028256) (lf 981896881435787322) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789635) (lf 7010429357724455305228) (lf 15369789635) (lf 15369789635)) (lf 3424633)) (node (node (lf 15100813457) (lf 864793387331960872) (lf 15100813457) (lf 15100813457)) (node (lf 8486430125394151096454) (lf 15302492246) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071985919098699946) (lf 7453376403172240179226) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 15301926952))) (node (node (node (lf 352267) (lf 864793392096739386) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 15704883286) (lf 1433647) (lf 1433647)) (node (lf 123709085573325) (lf 90170020102166) (lf 123709085573325) (lf 123709085573325)) (lf 3449251)) (node (node (lf 1220629) (lf 15301525515) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 15705342004) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066907) (lf 111062486171696) (lf 122610245066907) (lf 122610245066907)) (lf 3522875)) (node (node (lf 103914386186389) (lf 8043645193033766928412) (lf 103914386186389) (lf 103914386186389)) (node (lf 7121298999747529801888) (lf 1035953271103864890) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 127558718357668) (lf 7453250294686092181516) (lf 127558718357668) (lf 127558718357668)) (lf 9060401163)) (node (node (lf 12013887651) (lf 13690912808) (lf 12013887651) (lf 12013887651)) (node (lf 12101532535098123534404) (lf 1117019165116268646) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 811059) (lf 7305703377987562766374) (lf 811059) (lf 811059)) (lf 109962706092043))) (node (node (node (lf 112711552966797) (lf 1116994970222805003) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040583343) (lf 981884780365135924) (lf 16040583343) (lf 16040583343)) (node (lf 1794259) (lf 107762474844186) (lf 1794259) (lf 1794259)) (lf 3227925)) (node (node (lf 12282159251) (lf 1117012562409111563) (lf 12282159251) (lf 12282159251)) (node (lf 855787295844221082) (lf 1053952276181876790) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101321423) (lf 114361960628286) (lf 15101321423) (lf 15101321423)) (lf 3490121)) (node (node (lf 4228112407) (lf 9150566931048665137180) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 8265123235300205346880) (lf 15235375299) (lf 15235375299)) (node (lf 131407143297191) (lf 828747003898052630) (lf 131407143297191) (lf 131407143297191)) (lf 85767678558219)) (node (node (lf 30239724199971) (lf 136354743648296) (lf 30239724199971) (lf 30239724199971)) (node (lf 1663051) (lf 1053965472737525850) (lf 1663051) (lf 1663051)) (node (lf 7986667575) (lf 936857586492899398) (lf 7986667575) (lf 7986667575)) (lf 136350985551883)))) (node (node (node (node (lf 1204363) (lf 15301959732) (lf 1204363) (lf 1204363)) (node (lf 1342097980609806346) (lf 981886984891613242) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 112713499443340) (lf 96766418878476) (lf 112713499443340) (lf 112713499443340)) (lf 2105533)) (node (node (lf 1695919) (lf 112163608911944) (lf 1695919) (lf 1695919)) (node (lf 12550824099) (lf 109956934729780) (lf 12550824099) (lf 12550824099)) (node (lf 65426780905495) (lf 111061680865316) (lf 65426780905495) (lf 65426780905495)) (lf 3277089)) (node (node (lf 85231410240267290920763402) (lf 1117019160754192486) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953575607) (lf 1053968768856539190) (lf 12953575607) (lf 12953575607)) (node (lf 141302345490593) (lf 118761215164496) (lf 141302345490593) (lf 141302345490593)) (lf 3424615)) (node (node (lf 10625756967207516225552) (lf 13690634280) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 47833655337027) (lf 1026940575230410824) (lf 47833655337027) (lf 47833655337027)) (node (lf 136355080093924) (lf 7453232287984164061210) (lf 136355080093924) (lf 136355080093924)) (lf 105562176487464))) (node (node (node (lf 13221666949) (lf 100061329932299) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 1035937877001551944) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 12349243412) (lf 14966972619) (lf 14966972619)) (lf 135255903944894)) (node (node (lf 1812111379) (lf 15302492295) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 126450683002932) (lf 105015777091735) (lf 105015777091735)) (node (lf 2040025) (lf 130853024677926) (lf 2040025) (lf 2040025)) (lf 3424565)) (node (node (lf 1286173) (lf 981870486713958428) (lf 1286173) (lf 1286173)) (node (lf 106115691421873) (lf 1117004870257147962) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007331) (lf 7453160222693544607756) (lf 15504007331) (lf 15504007331)) (lf 3539321)) (node (node (lf 2617548835) (lf 1008908577555300392) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 1008926176989413466) (lf 1646665) (lf 1646665)) (node (lf 131407411994799) (lf 7969741125347505913888) (lf 131407411994799) (lf 131407411994799)) (lf 15704580136))) (node (node (node (lf 1400971) (lf 102263641784378) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 1035947772606201946) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556881) (lf 12349259798) (lf 123709085556881) (lf 123709085556881)) (lf 3178765)) (node (node (lf 1220755) (lf 15704580182) (lf 1220755) (lf 1220755)) (node (lf 34638576050203) (lf 918836590779252790) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489244826) (lf 127555160834096) (lf 122060489244826) (lf 122060489244826)) (lf 3408193)) (node (node (lf 103914654638221) (lf 9150485866255372320796) (lf 103914654638221) (lf 103914654638221)) (node (lf 9445602264933327044768) (lf 918844288031850560) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 61029808136231) (lf 8191264172823892541452) (lf 61029808136231) (lf 61029808136231)) (lf 85770966990876)) (node (node (lf 29139809902627) (lf 15705145384) (lf 29139809902627) (lf 29139809902627)) (node (lf 128106595147973) (lf 1035947767908483158) (lf 128106595147973) (lf 128106595147973)) (node (lf 2023635) (lf 891813892429758502) (lf 2023635) (lf 2023635)) (lf 11543429131))) (node (node (node (lf 253969) (lf 105562176667712) (lf 253969) (lf 253969)) (node (lf 11215908654132681310224) (lf 1116992771199516724) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14698569875) (lf 127553684439066) (lf 14698569875) (lf 14698569875)) (lf 3277079)) (node (node (lf 12416376981) (lf 1035951066443415563) (lf 12416376981) (lf 12416376981)) (node (lf 12953559227) (lf 1117004869988712502) (lf 12953559227) (lf 12953559227)) (node (lf 1008928926708908190) (lf 108864805060676) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3178841)) (node (node (lf 10805829783) (lf 128658162548764) (lf 10805829783) (lf 10805829783)) (node (lf 13490495683) (lf 1026943873228472384) (lf 13490495683) (lf 13490495683)) (node (lf 9076870067985174806694) (lf 828753600967917590) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1008892084880637963)) (node (node (lf 127005875298467) (lf 13691617332) (lf 127005875298467) (lf 127005875298467)) (node (lf 129206375243971) (lf 1117018066544164954) (lf 129206375243971) (lf 129206375243971)) (node (lf 2023655) (lf 7969930297422576746566) (lf 2023655) (lf 2023655)) (lf 102263641554996)))) (node (node (node (node (lf 1597587) (lf 15704612916) (lf 1597587) (lf 1597587)) (node (lf 102815948431523) (lf 112163072344128) (lf 102815948431523) (lf 102815948431523)) (node (lf 6376005711) (lf 111060070252556) (lf 6376005711) (lf 6376005711)) (lf 17249001663)) (node (node (lf 5435957261) (lf 981894679258415176) (lf 5435957261) (lf 5435957261)) (node (lf 169328347856932) (lf 128656282812468) (lf 169328347856932) (lf 169328347856932)) (node (lf 53332287348809) (lf 127554355527716) (lf 53332287348809) (lf 53332287348809)) (lf 3309863)) (node (node (lf 102815008792731) (lf 837755296490520604) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325103) (lf 8265006138411358617658) (lf 12819325103) (lf 12819325103)) (node (lf 1153045214564909264) (lf 122060286967896) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3441009)) (node (node (lf 15100813471) (lf 15301247016) (lf 15100813471) (lf 15100813471)) (node (lf 56630687883331) (lf 8486511190180933402696) (lf 56630687883331) (lf 56630687883331)) (node (lf 136355080077512) (lf 7305676349792728727578) (lf 136355080077512) (lf 136355080077512)) (lf 13691314216))) (node (node (node (lf 319495) (lf 125356540485686) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 123158993928288) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 111060607123476) (lf 16040845519) (lf 16040845519)) (lf 17249018081)) (node (node (lf 12013707411) (lf 15705145355) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 1035947767908483124) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885001) (lf 114360618450986) (lf 16711885001) (lf 16711885001)) (lf 3359031)) (node (node (lf 18143888187405) (lf 819740899860201500) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691323553) (lf 128655343403066) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108474425541) (lf 7453178237092054122508) (lf 128108474425541) (lf 128108474425541)) (lf 3383707)) (node (node (lf 6644097059) (lf 125357210992680) (lf 6644097059) (lf 6644097059)) (node (lf 48933703852103) (lf 1117012568046501978) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911023) (lf 8560181050895361425440) (lf 16040911023) (lf 16040911023)) (lf 11543863348))) (node (node (node (lf 1206973497100812292) (lf 981886979388424203) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11879702695) (lf 126459139424358) (lf 11879702695) (lf 11879702695)) (node (lf 941365585509941392) (lf 118757322850326) (lf 941365585509941392) (lf 941365585509941392)) (lf 3293453)) (node (node (lf 1220741) (lf 1008926169741606923) (lf 1220741) (lf 1220741)) (node (lf 105016045559987) (lf 1053944579600367670) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332690034775) (lf 13289062470) (lf 53332690034775) (lf 53332690034775)) (lf 3522881)) (node (node (lf 846764701413228684) (lf 1117004868243882012) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 13356277955) (lf 112163071639616) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118569510) (lf 6272586620770541846548) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 85765396856843)) (node (node (lf 94569074278532) (lf 136347495612456) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107132035269) (lf 128657893621846) (lf 128107132035269) (lf 128107132035269)) (node (lf 1728691) (lf 891813893100847152) (lf 1728691) (lf 1728691)) (lf 123156846141536))) (node (node (node (lf 1187975) (lf 981890277923356683) (lf 1187975) (lf 1187975)) (node (lf 105564995961004) (lf 125356808290356) (lf 105564995961004) (lf 105564995961004)) (node (lf 14564237461) (lf 12349341728) (lf 14564237461) (lf 14564237461)) (lf 3195163)) (node (node (lf 14564139159) (lf 1117015860944044043) (lf 14564139159) (lf 14564139159)) (node (lf 12953559197) (lf 1035927976699150390) (lf 12953559197) (lf 12953559197)) (node (lf 53332689952801) (lf 122058944790596) (lf 53332689952801) (lf 53332689952801)) (lf 3490139)) (node (node (lf 12819095707) (lf 11543150632) (lf 12819095707) (lf 12819095707)) (node (lf 15369543875) (lf 1117021363334217792) (lf 15369543875) (lf 15369543875)) (node (lf 7047274537) (lf 891813891356016662) (lf 7047274537) (lf 7047274537)) (lf 1116978478555529244)) (node (node (lf 1035927981061849222) (lf 15302230068) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8043708269824413548682) (lf 128658163105888) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1693419988264484952) (lf 8560262142076933308496) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 105557411659787))))))
set_option maxRecDepth 524288 in
private def p27018 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x45a02fc04b00bd085e02782168233013408c411b809a046a1d1c04107450e9602083a483e700fc0f940e9807a03a2075c03d01d5039e01e80e680bb012c02e43f180a20fc2375c7310e2d1b8639886ea8d871cc436146878e7a1a1a324c7290c911a6639486988cdf1ca433746618e721982322c7390c891b7e37086de8d9f1b8436746bd8dc21af2351c6e10d451a36370868c82e71c440b947038e221c3a37fc7110dfd1bd638886f48ddf1c44377468b8e221a2a376c7230dd9174e39f85d28dc71cfc38a46d38da61c1a34bc71b0e051a3e38d86968c8f1cec323464b8e761b8a2e9c7250ba505ce3478172800b192c00246498c920012323c647000919163228004816f059405b4e978be63a5a731c0571cc5397e02b8e5e9cc3015c7304e5180ae39421ffc05907fd01d6029807483f701140fd440180b21002202c059080907fe02281fe83fb01140fe4201808a0802119c057046508ae02b822a845b015c116422f80ae08ba70cc0571c3108c602b8230875f011c1d740f3808603ca039c05300e501c602980709c2b015470a412f80aa04ba096c055025904ce02a81328763011c1d843b3808e0eca71dc3671c75080e02282029e1718ec30c4e358a5e0dc205bc04d016e04e408b46a58a72008a33ac40f08bd198e3218e4289cb145471a407b8d4e1a94394873b0cea198c03d80e8876b011c1da407b89ca01ea382c2f905e11b46057845e86af1c14368434f86ae185c1a7467d8e7219f2750cea103e53c2605a80e69e0f092c782c0a905053c0e02a81811dfd386e02b8e1a8ccf199c03d4edd807e3b72780c4bb0a4d3bfe058843101313ace759805e9dfb098c1414efb9c9a15da378c73b0de1100e02c84029d4f01ec75380e8880f01642034ef9808a097c04c40ed82da01340764ef7810a025c14040ed81720aa40764ef5810a0a0a779c51b08c53bc6040809305013bbe1be854c8cc3198403d41f19d4207c2393c73d0e4e174a76ec0b902d6013c16b82a9022e3b74776cea90d013a8e002807b1d46191a355c7050d553bae0e182488dd31b4c3744eb39d6601ea774c03104763b9e0e181de9dcb198c03d4ee39d9a0cca770c0a904f93b7e0e08ea49dbb02e4073421585ae085276dc46909be131a76ac0931da93b6602782149daf083435087328d931cf43644ed581020a0a769c0ad05053b4635587050cbd3b3e0d885269d9b1cbc36c4ecb871a1532350c7230d413b2623285048df71cf437d4ec78b1a1522740c27306591b1e74086c68e5f1cc439746698cd201ea762c28b0541195632a86c69d870a2c14f4721814e1c82760c28b05b61b1c39f872b0c013afe21980989d770a2c75d4ebd842e01ec75186a481db00f403d8ea701d93aee14f8e7705b53ae639f86c68cb31cec32c4eb1809e00fc0dd8eb1042e1a6c75bc73b0d493ad60b2813b00f60174759c6610e72195a332c66500f53ac60dd81f0874f0d7424983a69d5f0164756c42d01313aae753807a8d631ac403d4ea98e5219d2753c6750e521992358c6670cee039a326c64d0d611c8602981530e4119c639c86709d4b09ac02282b503f51a0e38d86828cff1cec33f46e58e721b92751c73b0cc53a7e03d8e9f0d2104c602a81308cdb1cec33641e980ae07a271cc0591c711a7e326869e9d431a7c03d864d0cd107a6133822e83c3078400681e88d5b09dc03d86ad1d3f1ce43304721805e01c2328c6510e413a76023835f07613a6e007802103bd3a661c38480826b015409a46c5894a11242c28e568ca7194c3624e779cee1b1a0e6c1cb039a178274bc4b31d2b16443084e93822a0502748c0cf021539ae73586c69d1f1cb435ac73d0d693a362378e8b87021202327c72f0c9e1b641964e8984e20cb2743c5eb073a1262742c46f09053a0e36e832e8dab38f401146558caa1b52740c6550daa0cba73fc32f055a39f636a86bf8e7e1afa73dc18f065d39e60d080dd02b91ade35b832f0c9e1b6273bc73f0d6539d614481ed055515760f6839d0556173c2ae46f98df21cfc3424e738be218c2738c6ff0e221b32737c73f0df139b637c8e6b8e7e1caa379c73f0de539a617782f1052e08b229ec53d0bc1399e3448e658e621ada29ec01d003e14f2731c1d104d208b2730c2670455397e132822c9cbb0e342084e5b895e18fc3084e5987f2104272bc5ff0a06119639787310e19116e22d808508c9395631c8612838b07140e182f29ca70bbc17980570386099c1164e51838608e41154e4f86260bba713c3671c4d393602c843506ce101a5e3cbcb0af62f1a725ce4b1a2e0f046844e4b9c82346c1e18d069c930be41794e478102021427b4e458c7a390e17e86189c830f2c1df8d0c875b011c1d646778e3619da71fc08b0122008a71ec1c5038e178271dc047086a0eb271cc437080d38de02386110be60ed271ac4311c6705ec27b4e3180fe02340d94e2f8be21852716c43108c538ae0568349050538a62f885f70b29389e02c843507fd389628e86189c47144c30c4e2180b20d84204842d07fd387e18086189c3b0bfc30c4e1b84d208ba70cc1c90455114622884590131385e31f82cf097a185270ac0cb025d384e2f486029c2311c423980229c1f180c2e6829e9c1b0a3c18382d88407072413282029c17137c23484c49c1307b41064e0788922f12702c39d0799) (q (ReplayFast.packedGroup 6 0x6aa42dce130942216a69cc5870f6534ce6998d39055234f26aec05300aa35746974d5f9abe0b6a6b2c63d0c31357e365872f1ab5350e02c805509da1362696c0571abe34b409d813d1ac934b66af805300ae34b409c8d429ab7161c30041ab8356057a6acc1a301ba056a695cd591a5604ec6ad4fdb80b201547a24fd985fe014c02a81a302bd3f5e17f805300ae0154123834902bd3f56004801903bd3f4e72287f09fa3014c02b824a9adb0aa46254d5d9aba0aa46ac8d6d027e34ca7e7c087002e03ca7e6c63d0c65361e26e84c69abb014c02a8d871aba04fc69c4d5f80a6015c02a8d3b1b1204fc6af4d8b8492359e044807d05053586004801903c9230602c805711823ca445d4d2f80a601546978d609a8b17a47e64d2f9a5e359c09e8d449ac335846c54fc78d7a3f1a7e6c2ad0c06194e32987369f97118c20a4fc9811201f41404fc78e6e18026b0cd61027e34f2697c139027634ba6a3c13d1a8d3f1613281c903f93f0e01980749f83073c0e885e08cd3013c12886689f7f07040fe4fbd92060c040394fbb810211827dcc0b108c1191601f81b70c893ede05c8ea69f6b02740508c109f6713ec2744fb182fe0ba40964faf815a3eb60bc80989f5702b47d4c17b01313e9e21e83b2846b097411a8fa5838608aa707c32f0dae1b6435a872f1c1d3e8e7d0809900aa0bca6a5c25104a6352a768c05d1da23b6208bc16b0172045a7d0c05704ce02627cfc0c902693a9e01e8ea69ddb02d409e816b022e3bb40744f9d807215140f24f9b8072008a7ccc63b0c5d3e5e2fd85e09f2b05f47c9c0c301e5244621a89109d57059c75580ea850b05fc1748267064d09fe142808304fd3e4673286d89f1f0c3c14882ec9f1b01bc0b14f8b95a2161c4cf4f89817a04b27bdc38109113dc62ed85469ed711bc2404e5984d2394248ac2d10c2924461b383ae920702ac03a48f788de121a475c06f024e0582469c46f117b0e3424348a9870e1222446c6cb1cca3b12433c2231c91211e29685a690370fe426a47e98e16140a3bcc12709ad1d4e29880228dff1cd4301461d917a240c7b5863d111a18ec47b861d0d9a1a2c7b287790ea60124026805100961fa4488806f0dfe23ac1fc8f29082e34fc110837d0722049401146ff9206187436686ff0d96399402680511f12132c2e8881a8c3b1874481481b871a121c06782a110351886298852f004518767b5863b11ee188439a87030c722454423861d11d6234c2f384a109ba1b1428188a9088622f41c18e59122118867b58639122a234c2f3863b11ee1284301461d9ed6211c30e8621009a013c7c487e91206244429685e10b520a1c1118f70908f3dec4758f6b0c72245431d88f710ce1cb442384a111a5219e7b5863b11ee013437d8edb11a5211e7bd88eb1f123dac31c89150c2e384c42385f91f1617847c68867063a18dc17685a312213e36026804f05ba17343014f8b809a013c14382911ee13e267b5863b11ee18e448a863d111a0134028846709961c0437d868d0e163d943bc88bd0fd2240c037838d11a6106426f84a10886140a7c3c46f09a93e1623784d69ee7175c26a4f6b9ee61c0436787e90c32013402782f91ed53e0e2f38f818c063dfe766832e833706a40cd80989efb03742414f7985f218627b9cf7911d63dcc47b84ed1ef711bc26a88bd07f224427bcc04d00a2132c23488d29eef0c141974f739eee219c7b98779009a013c3f48e45103622341458f6505ba3ae43424f778c320be43f44f75844616a27b9c61906021fa27b8c2dd10cd3dbe17b86189edb088c1764f6b90ce206c7b4c28b05b93d9e0e1822c9ecb01340258f63831e050a7b0cedb0dfa1cbc3014f5f80a6029c04c4f5d8016077a1eac35f07aa0eb2797cf2f03253d6e01980729eb3100c203836108313d5e01a81e49dff02bc77f430d84aa0cac1864f558a66169a7a9c05509de13b404c8011025d3d460be80c302593d3e2678e149e9b05bc15480e69e9702f40ba814702593d26096813101961352163c3e3058d1a9629d86a49e8f130427b45558aaa1c9a7a2c46f09b53d0e2fc862e86d70dac1b485e0869b098419c8f3e868f0d341a38618868310bc1d74337866e0d0430c4f418602092a79fc0b105053cf61a186189e7739f41964f398b7218ba79bc52d0a8d3cd6131827c9dff14540d94699830e0c9a0ecc261030e3bfa0dcc1b9042e1a640ec4f338a6616b205dc0bb01e53cc60ca8f2f80ba19643494f2d88760ed2795c43b07653ca629685ac9e4f0d7c792c43b07593c8e14582d89e4304f40694f1f885e0eb278ec29f1e371ad436b832c9e3314040ca4f178ac20ed278ace3d03c9001633b80049e27090c30c4f1186be0eb2787c0210729199607486710cd50d961b286649e1b061c27b4e2f9c5e0c9a784c35f07693b0600981de9d6b38f40f34eb3887a3ac61af83ae9c9704dc0694e2f84de18ba39fc42f07691cf604b83268e7700c4053824302ae01c239cc0250e491cc62a281e08e5302ac20780748e4b017432d83658cde034a1b1c36506c61782391c6391c5d1a6634c86a6858f183c2ce42bf857e1764163407b82e201ea38dc04b1d6507c601f81f08e2f17a4760442581363ad210ac04f042903b612c80ec874f10941d347158af2392a388c1671e111c3e12b8eb08e0f00d40ef4117809a) (ReplayFast.packedGroup 6 0x409424b8c2f020e310c1df848f1882145446444978086062c08584b1093a010c6158167008a30c46229025076e0244046804700760b343a888c909ee23f41ce8491092e0e6c23788f5090e17dc7fa8c4120020f0405185ff0e5a414c2f08577050e18b43938c39037e09641548ea0a0a714fc4795025876e024403f84f908924094828c4631881409627c9024a07b07b43dd5025859a40f4812504f877a33ea812c449076e024403f9025209b118c6705025820a024403f83b708924092825c52b0a9110960138424a027404c65a46ef8dde1cd2824c77f031e224a823c091011a120423784f71a3e0eec67f50458b3e1674295854ca08715147ab50418d6a0a9281fc5451ff1078e2a2823f03c51c9609f872484fb0fe42d34241848209f2755c2a904b23aaa81ec4a5093e236a12dc045008e32ac12d82591a1e18b4676502980de1062422c0451962010c62f85f90c4e17dc3159029108a33c281dc72d0d6a0a7a64ec045196632741028cd48eb71d6c3024c2d981e30bc605813b1859303e6078c11027a319a607c13f0272303a81cc74f1d4d40d6224883ca047011c66f83c119cd40060238c47078230f272ac5f11ca90b3625b82cc9877011c61e83b9187521161548844920317c430842cd92020b3439185f105a20b3c31c861120021ea43d7859308921e6a800c08f00fe01140038013196240040f28c9b040a408a480c2cd0886011c48087a90f46127c3cd879f87ce0e043cf4901920240be16887229203240480fc5f5059e18e430a4901859a110c023902f203e0fac2c985911201405624790149e3b0a2478e501fa05e0b34047807f008e001c009901f03ca40d41df8c95040a0a0c666503785f20c9a81ad01f114540c61398332a03f011c8008e41106207b445385f31ff940062c690010892407a817c08f00fe01140218283205e3144652848f203140be02380451955409e1df8caa859b12dc80b82cd0be2377431c8611059e409c817901b20620244046903388de13da818d033012201fc2319030a067024403f90311aba1182818c045195d40be2f886390c221ea4815879b0b261eba815c49f0f45406e815902f0b1a406a817d01f093e4052815d01b200316342c99000a03701fc0478283000e004c0f2902b191e326480d902f03da09cc445502f84e620b2815c20519a2406c480c83f03da2402813c5f1096e18e43088ddd011e01fc0038013204e164c14181e520561ebc816cc9b040a334a1bac35906e940ae0228cb0a053011c69185571a11409e048807f204b118c68b50238506334a810c30505914076048807f2039407e41e81ed11e940762c98462a037024403f859108c50b3625b8dd30599377616890169ba7011c0218d1f18c2123c68542cda02e01142f886390c660b346ee834d1ba61e8c168901984e621da166c5f1096e18e43088633202e34647fa834d0b2233543d188d104e607b443b82cd1069405e25b8722a02b234441a81ed0f45404e1028cd69f1b0c047c64fff8c8a3ffc33050118542403e732870ca01b31ec1048c7ca017023c03f8282a0130c4c803c2f706a9401627b8632a0070114021831d05220b22800c83103da229a7ffc30905553ff602380451ff714ac2ba4ff9800e004c0f24ff79d0e140c37987089feb024403f84629cff01140218317057d0c360b4830c83e3094c0f8416d82d605b473f4ff38bb6177c0e94ff185f20bba7f7c43d075d3fb629985ae9fd716d429985709fd310347f3c36107fd3f962fc8630899f133c09a4fe3839a07ea7f0c0711fbf0bec30c411b8986046a7ecc04f009a32fc1748c729da309447684fd386de17827e8c07f00fa0d8401b8022818f031c0794fcf898204dc16a8115026231ca7e6c393006a15327c7c14f1f113cce21c85a106de100272cc11305b5365617b8f8e9adf010c0d8810a8df31be40a14d6d8bee18ba39fc3e90e7e0fb26afc48908e20e526aec4b31d1535662fc83171f9934d62968f291cb2169a697c3f9082d1f7629587dc9a5b14b410e85a887170c04037824886f30de41c580229a5712c47424c6980b2015c799485b8c82184a3f8c0cf05451f8e1c383e88f8f137428341ab83561f1a16bc6f3093506ae16b81ab0fe11f762c785468fa7170431747c380b2015426c41ab8be219040d584b70c291efe22985268ecb13dc31a42d783560224029801900aa3f6c3ee81fb0f120b5c3e1828f0bd23f3c02a81151ade36541548d5e8eb71cb435a8ec485af35643ad41ab9f9e06ac3b287c3051e022400c805503f63f643ad87d3066a0d143df82d7019e0a847ed86b30fba3ae408a82db1ada31a23e9c7d310b61f8a3e9c08b00fa016402984f90fa6105c20a838108c520ae15087fb8d7a1cdc301479586963cf2004c0530012015c00c81e504951d963b2834b1c850b5e6968d2f05ae35723b2c2fd00a6015c1244339895a12020d5c7c70ff63f3c1688fd3105606ac3b282fd0bd202240298057003201540fd87950b0e356c39986a11fa20754124827106720d241068d2f1aba0aa46958139027a34d27e8c2fd1fa11fee1688fd310561f1c17e87fb10c2216e32186188ff7033c42d872d0d6a1fec7ebc289054106ae0d58fd710c207547ef80cf0ff60a2415186bd0e6e216a7efc2fd1fbb014c02a81609a7b014c02a80dd02c106ae17f805300aa))) (q (q (ReplayFast.packedGroup 6 0xb3422484f711fa11bc2f3848706e60f3e2c285ff0dde0f3a013c48d093e128c16688fc80070edc048807f0006118c013804709d230de66f8cdd07723382274c02709d130be0238c81190a0ee46414c1b808e197e32f8cf71a0e0f1c686465f8d2e34041dc8d1a89d313a432f4c13877232ba3eacc210772306a373cccb07723342001c4b100051ab628c86188d2f0f04827465f98763102274c105000511762958546874f12c422e402780060edc1d3847f0faa1ab4013809100fe010c258810708ba30ac617865f18810f4e618855718910e9e001847f004e1f546098c3718ee0f4c249817109f210a4022803b188230c462384090aa630fc1d386e70d2e13a21e9c0270faa000c3568c1318ee124c1b9849d0af2183c1e986ed0e66181446d4c77808630aa61bcc13076e30da636c79520151c6e01d82530e3530de048807f20a1304e1c687d50d5a0f0462380030c1e3a823eac7d5008e30f23eac47f00051f262588c388e9f023400881350e870bec09746ad800611fc61b434b99be0eec66e43478bce180a001c02709ba000c326834b0e860d1c356863b0a3d1ab608086ac868f1d0c26e83bf09160d1c46481010f911d0e02384dd0086341c6848c5b09f6123446483478202148213ac6011d1e0a82001c347004e0edc048807f008e01140218743198e337c6538c5719c610a424583bb04a605c466e8c3908be103c60c810f0e9e00ec0d8887704ea1c6c0018ea68e8730e401387d50e8521161e183c919ed1f5626e8f0b0c2e411a3a1c347004e13741db8047008630d461e8c371856124c3a190190f451d0e048807f08c6190c30c83450a451c9e047807f1fea3cfc33182808697011c3938c3c868f009c1a583470e8619323e4c4fd19091d0e1a1900a868f185c26e83b70122023c03f84630a460d1c79f434b876e024403f8043069619342318e25021d197602387150cba0efc68d434b8c320d2c80546ad8086321c68b8c5f0cbf13fc24988c88cbb011c38a8d20892f0cd430c40279bf6211424b80270c9a18ec08085268c9b011c66f8ce3077e3382013c497108a37ec3ea80430a2a043c1db809100fe009c22f451398e20be409644259a1a0eec68040ed87763332013c845092e37ec3ea802701da145428983b7008e10946848c8719fa0ef4690861919360114658808f011a411432e8cd3040a0b443cb832b0f0a33c417c82cf064d10960768515076e023c02384251906325467b83c91a1a4114711864d199a19761a18f3e8c9b01140238cab011e023410282d1059e1e5c1958785206e33b2212c3b700860eec1e18c591a02123c6499045008a32a4047807f05a21e8c1418205199503b628a8513012202340228043002a004c3838f131c46105c11c82f91f1e12042eb85db0bbe11bc20385a90c5a16cc32f80ed05920eec654901518b103b602280430849009e24b80ed004d109662f8cb1190e308c63a8cc10cba33c2076c013071a3d5a013d025092e21146fd87d50812103c0768027011e01fc21282830c99197e02380450086316c6558c83183a31c465e8ced0cbb04ec76e464d808e1932212c497108a37ec3ea8409081e03b47118515011e023403f865d05f63d4c212465d881e125c04688451bf61f547118f8f01da102428a8425808a3ed401d80dd0cbe19746588c871a26308c64d8c7504a6014421184248cbf011c0228cab1906307464a8c71040a04ec3ab465d808a010c1e18c63196a322c68a8c77091e094c0b3805108463eda013c5150a263dbc32e80270026198c383465d808e388c1a1864d99ae33341e18cd281db103c2048845092e37ec3ea85150a2640940468047008a010c00990430f923dbc0138e23066a0d0c7c78cc9199a32946698c7d18aa333c60b8c6d091e108c04d80ec804f0ca4138802705fa0932013cfb5011e011c021803b002608ac3a186ad1826009c64a8c4f18f2325c0b38ca308463a7a013c0450086009c02f865d0cbe1a3c3268277040a31ec6288ca382ce065a609c04504a6094465146ad9f6a011c0228043007630746088c13183e30546068d4b02ce081421186ac8f93125c2078409108a37ec3ea8515011e3cfc7118cff05f232e43e482730f0932e60238045008600ec6668ca519a631f462a8ccf182e059c24780510846026c7558cc905c60b846368cb904ae3eda67fc497108a37ec3ea8e23081e0e3442284971bf61f540478f3f0026410c28983b70b3e3494714808f011a004c1238233059e0c9c67f85989a4b03741814cff8b6618c23eac3b70122023c03f80470026347c6728d0b1ba60efc1e183bb1a32349467f9043208e185c3218f3f08be103c12687d4a08f04042915003811e01fc14050018bf2400a6fdc4b110891fee3fd8ec4908b211424b847f1bf60edc048807f200233741dc904ca00321140828496908b409442282cd11fa0edc048807f008e23242518d2108c61c52422cdfb204a400468f904720ae23d44228047008a414c2bb85b311f1415e1ce88c89bf7125c6fd8047020a337a750c3b70b3d37ee7508091011a011c8008dfb20661202750d025059a23f47508496a0034094166900111f9415639686b51fad3a86750900189462322750c47f008e342224bc047092e30f261cc3b71fe906fe28a810a837b06fc0de85d28e4f310c1df8c40892f31140218c2b186e) (ReplayFast.packedGroup 6 0x19c430884451e7e40fc64e4117819e1bba000c003019e010c000810a81cf18ec29340018236009c001813d1a2e0ee420e8cfd0c9a0d240f1800102de045c6784001816a00ec07386b10ce6012c02880010cda308c689840d0841078e04780a50c91045e09e8d1703c6045a1a4c13d1a2e045c0228cb1055233c40f1c63b0a3e18b41a481e319a50d261e8811a83c7170c69141178236009c09e864d000602d468b841d0692033c048808f011a01fc01d81b3026e143c0f18cf10c8e195c153832705aa19943338ea70d06124c6e981171c66049c63a4665827a345c32b80e50892232232bc11b004e04f468b8003016a10741a48647019e078c046807f0366143c326818b008a32c401d86b102e21124166888111fa31b440787a919a60814707464d808a32c404782530c9338ac6694647814a31b466941e3808a32c418281e28a1f012c0268c23029231d21a4c045196200ec1a4833b19a633c412980a5055205bc35882cb0e8d04f60138003076e024403f813d08c5139e199850b0e061b7209ec0b5011a01fc008800709f2145468f81710852124c222867b034a1b4c3b684e7098204bc63a813d0986308c689840b00e5078e15480450086120c81a85d70bbe0b2208dc0270006010c003801318ae02d42878ce1077210748118cdd0c8e05c42498657198e046c01280291832078c648411b8006010c62b80b50a1e19346708027083a191c0b884930cae331c32486730cda046c0218c57016a0114653808d00fe034c09b84b103660cfc15f8cdb055220d232bc04318ae01146538253014a40e2323c11b004e143c67083b919ba408c3268045194e011c0218ce50a221124323883d057e18b43158ce9058a155c2ee857711e9191e672804318ae011465380470552191c66d46498236009c2878ce107723374811864d0006010c62b80b5008a329c0238f4d19b6111467285110892191e316862b19d2155c47a90530aed07be012804b016a059c02e809b0cb6195c75486490cc207bc0734513812201fc33a450f82360edc048807f1de6000c067844780860432222c171092603a2210c07f000e392c03943d18692402a0abc1570c310d1625885268483179c24c86f50dfd046e00180cf016f010c0844077800e3b02013c0470006023c03f8cdf004e01dc684811b19060d141e88d07016e026c0508c1d199a1ab43ca8240816f13e405b86ac87a313e4023804318b6059c05a80e91d521a5433d86d3011a00440518195016e04dc09c8c71025e130430c850f1a16107c2734345808e010c62d800319be009c08d8c8302ce02d40748ea90d2a0edc7fa8d07014611240ca8137027e307405180470086316c0b380b501d219dc0228cab00fe00ec0038071068a32f411b8449088e33343a882530ccd0d1605180470086316c0b380b501d23aa434a86731d6e0114655808d0022013c12b81bb1d4e3b6422282d5032a04b409c8c7080bb04fc02e42e3809e06ec323425b804a017604d805c8237011c03b81071a1101de0238043093a033c0468011042a01dc60e811b18e204bc0a4810a8237011c0218c5b019e085403b8c1d093a02d4048807f000e05ac07486730cfe096c03882e30eda231c24481151fd2215c68282f90236186468585171c650b8e021849d1d21096e023804318b602d40b580e90ce619b433f8077183a12740678091026e034c08c802b19ee3fa468284c31a16042c048808d02ae186428b84f680ef011c0218c5b016a01dc638816b0cca0d1203bc025008e010c62d80b5011a0044097813701a619ac33786710cb603a403b805c842b127474240278006011c0218c5b19be033c01383d11a0e144c684848d0946342c34985270c32096c676821518e23a143a74215808e010c62d80b5008a32ac7a686730cda0b8c75b825900fe001c1a28c1d0e7601c411e8c95197a06dc10a4345804a3c82171c0470086316c05a813702ae034c0128c1c84b71c941a280470086316c05a808f011a00ec1718c71009a1a0419382a709da096c3168d0f0fda10840ab86b1013e30723f6c2cf11da1dfc08a886c8d03011c0218c5b016a01fc00382d505f23f8460e8025027a045c069866f0d010b8e046801105c51c96023804318b60234008816f02d633b463882e382960b8c09646938086145c08545138962009a05bc0470086316c0b380b5008a32ac047808d0076144c0ca86950d263aa433f87111e9a0a9c6768335064e0b5417180b718e1144e023813f183a023403f80470022001c09b81390a2601c2274c13f1e610f460138003019e0f4427484bd008e34342c280471a1a16243dd44e989d21bbe021810a8a37175c24143d18006011c0218c5b004e13a464180b5019e0edc048807f08be0f44244840f183a009428cc09b0e490f462bc80470886337c047849d0c1e0f4437687330c0a146416587bb1e7e224c1398ccc8a33011c30785190086316c0228cab109a0aa46768619011e023419a832705f21fb2274c0470086316c28a851b1a1612346844027876e024403f8463004d12562a383cf8bb6121a013c0470086316c0138d09096e011c683800319be010c62d80271a12041c64184e909fe125406783b711fa0f3c1b98c1b116a121c2eb85db08de167c0488047008a005472e84070b3a16cc2bb44e9808e010c62d80270006033c048808d1a16)) (q (ReplayFast.packedGroup 6 0x1bfe0ba835487a318f41e844658a16119430246f59ed239dc76146f18a16172419946ef83861532373c5770ae616441d646b1870615321c2c38508311ab682a8e128d573dfc709469787221a560ee854c8d270e4420c469180022002340c25d050519fe00087688283063c0a0467d8392099411943d18c6a18cc2fb83d08cef17c4319409b830a03ca02ec09b00b919d604e8ed0883f107c7d9466f84c23eba159c2fb11d5072e0e582b2861b060418640278152009a334c2631c55199e0558fbc8ccb05ec77f466185ee393a261c63d0985032e0c080ca85c7099c171465d8c72240232dc1811e9d168e2d18e628caf18e4739464d84ca3862201c403080211bc1b084868c93049c26c464789ae177c1794613809a013c7b4457d887e09a404c454b992e0814667451d8bb20bb228cc0cf0549144e256851e87ab163430986110ae615c413582b508760f542a5850f838207ea274c2910581133e189863089870c5c7f244a984be0802222c01d00160792159c2b303fd10a60e081fe88430ffc794441d8a5a152203cc07907490fc62ef82c487a310e413485a50b810e9e31d8632827b04f46a38d8e872f15f42c28c0486cb15ec2c389c886b3346c7208d2086af0d5c5d48587138d0d5e2c4858513dd0d265d4833d8af62e92065c0cb099d0a160c08f8884b714dc011423f8ac23fba10ac1c91cbd07be0bf82b71f2506fe7a18326832b14e41fb85a68327088c122411b83460bfc31e8352804f08dc01980708007013405c816b1d45000608d8001004e000c02183b7008a317c62883bf07760f0c62e8c5918c61c9c62a8c3903263184245903f189e08143d141938086033c0df411b8002010c258811b1872317463685c918a9017601284e880030004258805c80eb193c302405d804e000c08d8001032601d402e8449088622d472e88f280bb0edc08384b100ba07bc12d8d11190a08540508194842b02d40ca816706ba108c0288091011a00ec1298285047e124c37882151a31096e1db8107096201740f780b50122023401d8513183e3044028842306ba0d240b38c170142094c142823f09261bc461282159e8e0fc20f7c045195e144c60a405d816a0114012805d0a3231ea02ec3b7012201fc01d805d08c6321202ec025009602d40b3809b03de01720cacc6d19a101d60c980010236041c00180b5004e033c1db809100fe011400a8007042a06541ff84b106ae32bc642816704b6334419e82530142308403a8073060205742688d190852124c81c4357889222d219ec025098202d46428167027e034c33586710cfa111408c8d1909a231ca0cac11b18da06520f7c65b0cb23aa411f80e900f20e5c0f7425b98da046a0cac193081a0edc0008215032a012c610844909621d420cac193081a0edc00082150236041c0138003019e02340088195190a31f4608841d014a096c0b8816b1912319c268874f02c604ba12dc025008a1c6c63d4195832610341db8001042a046c0838003016a009c0468045007600440b3825b1842305460b841d0146112412982850842124c0ca8c25026e303c186c4d1025d096e0b38003016a009c022803b004a04fc04d825b09d21964224823f195e094c668421588120852171c2e11ca10a160b380a11d4d064e00087c9032508fe33983d11dc9064e01383a7047e1b9c12980010236041c61780a11836183c0b38003016a0edc01d850f0faa0a140c983b90892065c210804f19763ba48224193874e094c0838c2f0142059c05a808d00220b8c7a682a90cf23aa41ab8695061a064c16a8137027204b463942e399f600ac1ac8c1b0c1e041c6178167074e1a5c05a83b7007633bc17182cb067a167c2ce852b06ca064c2108cef009a1d547ec87470e8a1c5c3a4436580fe001c09b80711e261532171c167016a00ec3a58421032614742618cbf05c63b92142c23f004e1b9c000811b020e30bc1958285085610742148d1d095233ba142c23f004e1b9c000811b020e30bc1958329074e094c05081670006023401d801106ca0ee42248ceb050a065409b813918de04b47d882d5197606ec28bced90d5619a2142c167016a00ec34a84211d52013c0268711197631bc153828486cb041c617832b074e094c0508167016a00ec67d8cef06b200ac28b8ee505c632fc1b2851d802204dc09c8fb118e5145e139874086cb02d41b2450f804e0e9c11f86e704a6000408d8107185e02840b38003016a00ec0258025027e10840ca819308920cac6778365098710ac2148d1d095318b468c44218d2a1a44754866107a30e6c074423f8002046c083802700060edc1a48c2f1836059c307900320164114194823f0faa009409f809b1e5d0e9e0228c1319510d2604787951e7d0856048807f074d078e402839d103104f609f81391a81045e381850a8003009c0228001077e123c08b865d195e04f446484a5004e0efc08d88c911b60b44167901b205504f6013800107760efc08b8cfb0006123c0678215019e0244046807f0086004400388c7021606943b6812f1f9e31cc42b8eed18423fa40388d1105f2130c30c85171a31045e0018001004e0f0c24780cf022e062c61c84f90a3a14546b78877027a236c24185d703c60cbc182863283c71b6439786010bca234431785b311ad04f624780b5019e023c2fe87a30952120c24486f70bae) (ReplayFast.packedGroup 6 0x40c0b04e09859e0b025f3c28b05122b6a581c47709ad277e1838f1c8c8f082465342a3860214b411185a90546049c323862d05e10a8e29682230b5216b421c908307fe0db41b0854720fa153400a8fb900b20fbc18085b320f642040318287049209c4056857903aa18640af81630c72044c0678bbf155e0a8c35c86b30d4239bc26584691606277c7048be6a10b0c0478550839c8a14b411185ad00b216a4180806f0d2e0e2c1fb824b04c6076c141807f015a008c091815e9f730c0483e8f0b1f7141f611183011e5d3ee629682230b5a16a421c83ff06c215342fe85470af207541b680151c4e0c0483e8063049209c47dc85b30b3a0f9c24e86050e5a1ccc35a86a121020a1c14f8a6b132e3824555508185da41fe31485e0a0fb14b411185a90b5a10e402c830120f716ec04c8321023e0bc283cc5e7113141de238907586f61202839c5f30c7e12e474a47bf8c7e12e43df49158c7e12f448a507185f60c8408f82ee9e03114c7804fbd863e3ef4176444f88ae113c04c414982922982837c49d1ef941b61fa802284b714d412d4f6186f6121a16bc2d70e55145e2508f6084a3094428b506b8c7219dc82f84f6a0d301ac0b150678876383a832c0dd096e120a831c2cf0c29418613486569f233e44150505f8c72195c21f8676a0bb0e047c9505b886e13da82cc4391b1e101a480c44d12013d160938f449ca70bec729505786d60ed282ac4bf20a7164c32e4f618bce3d821eac52b07a941462d8904f89ba383a3b2c09704d21d92826c5871349411e21f84f68ecb18f43b250458bee18c2821c27314391fa63f484c4a0831374166503f860a307a81dc273131140e60198160a06f0de42a342b5856a0bb2512ca2504e6262a377c3130ddd40d621b8400a05709b40fd502589ba18ca7cbc52b1f2d1a4e03586929f97003c03583910c35380e029805900fa022c7e54dff8bf20b4a6e2cdff1b8a13fc70150239a2a0bb280dc4b70cb93f0e2248a949cf339e47e18160a033128454b50159db6137c3f4500b81b2121a720c4371c813fd655284df15453f862c2858713293f6617782f100ae34527e9c05500ae0bc2734c43f1c65394e31c8618829305241c68a449a2b0a5c14c802298c714c40e941499f9e0522377c2f105de015c2ec8e688293052417d8fdf0c4a1bbc766414982923b32116cd151f65052652285df0bb608b417d8ecb0292394a30dcc63082d13a62168406829303747ca8fdf0c72175c7d9861b0292105a116c2fb05220c742fc8f3105da047c7e9822d09d23f027e9c31d05220bb404b826909ee1fb27e7c46f1d9939a631e83131cd20bc47dec2690c613ede2f385e915f51bbe2ef82ed05de06043778edd812e13da274c5df0bae0bec18e82ed042a0b2427480ff1db93ed617685a30bc13ece31e83130c65186e06e848708e23f7c31e861b080e3e542168419029305240844fb186c210027d7c2970a6217827c9c0dd096a1222607c4670ba2303a728c30f1ca13dde2ba85731ea710f41d64f4f819e20aa607cc0f090d3d3671e81de9e8712dc76e461b85221fb467f84390c360db42034f3185220c741774f2f85220c741764f218bca17a458b4eff88921614702440586c21012720c4391c1f18e470743d185ee0f4431e8e409de700bc0384eed819e127438ac7150c093b8e182864e9dbb03742444ed9890e033c0a04ed1894212945c94ecd81ba121a760c5fb1d6f14dc2f04eab805e02a40384e9f8bb6175c74f4ea1894a2e3a74fc1f70aed1c6e0c7871a9d1f17741764e89806e0e52741c0cf1fad39de3458e829ce712d42414e6388de397e01c8035090d1bbe377822c9ca30b2c274464f8c9e1802727c29105e938661388e18993b32742ff46ef8a621bba725c18f17d53906189851c825304a419084d70bae18ca371c6e30e5538ae0c58f769c5307b41ce8dce8ea7153c2a483910ea538961828e88997732ec7094e1983160cca707c5f10c5d37ee0d885229ba70a2414f4d8f86da3f4a6a5c4390131351e17b8291061e0bba6a0c5d709ad0cc6138824480b71a3436f818f05f239241768113060a3d8c198805b04e20922692c0ab00e534760ea829e9a2b17643304d11885a100267fc31d0bf218ca28ec51d0c6533767248ccf85da05fc097410985a6042265dc289207532e6204842d090211c4237840699471ad463b4c9d8e5a1bec7054c97885a118a644c085080d31de76282a105122b722c0c58b0b0227aa636ce8f0c09318e203842d0831318626f86c48c3710e430d8fd3080d312600f8406987f3d2c2914c3b831e30e6224850a97bf12942518bde985f0c1c3554c1f8c7219da60dc001115921c60008870915700044554c19a08a153a609c01d003e08cc04b84068ed3024c04a87688fd31bec3f44c1182263da2607c0cf0541272618282aa9203115404c48eb8c7e186246bcee30c05231e0cc8098907b0dbc20347ed863a1fb2407c63d0c5d1fb62fc86368fab17dc29585768f9317dc2bb476984660084203475587061f720bec2c3018705f4061812e8ea307542a6474f815e118a3a5d03b0c091d2635b8fd687a30c4c1e8474788a6147a39dc58d0a561cea22ec58d08b91d063078c7e8e7717cc2b84715a0821cb21acc71506b11c9e7eb87259f220cca38dc3330e2f3b3430047099cde1c22388c00f03c9)))) (q (q (ReplayFast.packedGroup 6 0x180c39a870300fe001c039850510660a24415813f0ed50ab631e8e1c802323d43d481e3116218f411685d710ae200c2f185f90c061cb437d807f000e0ab417e82ff00e2004441a8839104e1d840dec1151db500462f186030e6a1c0c282808d002204d439586f3051220ac0de8305027e1dc43b6846909360aa4471413f808a010c09c813f1a6506f62f185f70bf2180c39586bf0e6a1c0c39688e90a06028c0de862919e50ab62f185f70bf2180c39a87030e561afc39688f9060a18a42818505014623a40de86fb0d92175441a88271c163c8c1f782130b5e21220dec6f30d7e1bec36486b500760a2415582ad11fa234443284691c163b6c7628ec31e4612640de835d084600a412b800291fb011c68585571a4d23a641c88e9051223f415548f99c8a18f42f186030e6a1c0c282818b20060d52471c045196522c63d484a11161215e31e8f6e845b078c3d488f51c2e178c25086030e5a137c31e84dd045a23e400086b50bae215c44e8ec5096a033c242838711c508b600085d7011a00441168e87025e2274739c0dd1ce53a1e2eb83d109a9385e2eb8001113212d442e48b1800222642eb849d10bb3a2c458485790ae137c42e4de985160b6a58bce6b05b523f60f687a691f3175c401c8f309ad200614782aa83c723d43d488050942011c02288f903c6376c25a869083c717dc0f188010bae12d4745880291f317e43f985f7103207b43c548f58be2000445685d7096a3a2c46148f3811a00447b7861905fe04b245ac4b5162d1f7e653855719bd1ea63ef87a891430a3c18382aa8aeb011c02280430bf615d42ee82c88fbf1f7c00088a111e623e445a48f38bee1f7a464c2f91ed922d63ef8ffd11e522062958047008a41f23efc7df11fa0004450905511e51f7e47a857f119216c402385e50002356c45087330ca21f7c44082730b96110c45a88f3070612d41f348c991921f7e72287de9bab0f3c2a64d1d9eea088c74748f98b1e23ca464c045008e23243e4853311f12326440807f011e0a0c47a8d1d11912c5e1c38f6a9193232447e904f0599232603f808f05060114440827311f2011c6e780431aea2c5c24788c8962f220447a85e51ab61ccc3508001114201fc047828304e615fc58b804511e614b468e8dd1041a0f843a84d1d84e6011c666855719b12c5e02380451bd2379c2ab8dd495bf0e1c3ee49ad80de105a0c9c2f9032519de31c8676909717d470b416d82ca05b203dc03d00f50f562f983d48e4b1c94762427984f609e404c46778be218bc13786768e3f18b4291471d8962148a2accaf515be3a1c58c86570b62436422190e715ce12c431d85f10c2215e44d682730b961c7c375871d0d6a2c0433b8a7509e23c8442588490f7e113c57785bf162e16642f5839d0ab214a42e78d1d1d953a1e56f8b0121b218ec42588490bce43ac26e84ed09e22c242348af508a6113c57790e50c061cac3798e87162e43b62fb85bf0c6143ae2588f2121c718ec2914adf89623c8431d852321ce2b9c1828adf163212c486c8af508a62bbc2c28a1121c6388a56fc9ad096218ec2f886110af243642218273065a284436b86db0df619442e585b10c5e388c58084dd09da0be41808b0915be2514874c469022a131a873cf0b05fa2842872c4a31601438e790863b06020be4291894515be13742768b011612179c23481150c0239b426350d99e423e0631d83449e4318ec425884921b23e0431783a702f209bc79090e1815e3afa790cf2116323e0486fc63b095e147a790d0d91f020e9c0bc863b0c5e09bc0d88ae7060a062c4258849035e026421985bd0a3e12747904f81a1be3e0458c8b010bce13b4584846909ba062c31d90e1034a2512870d0e1098e045456f8f791421438637e87010e5e1b7c30085c70665437e0d88ae6a1bb3a4c7338ec4a1b718c41348fbd05e203240974f818c76144486c861516262bd41c6810109113c867908f80a1b317c458c85f7162e178c2eb863b0af6180439686b514223de456f8a751d8a033c86bc4b109053dfe7bf86009f57098c7d550d586360c6404c4dfb896237ea869c18f0a0943462d4864d0aed433e0298059082d428667e90a11a414336297837f0a8d432e85584da8adb15b42f045758bf615d284ecd1521394326237847302694276708909d0045431e29881db0a9143160ba8134a187049406a8160a18305e40ad50bf8046048c7ec5021a042193a85ec0dd034a12c4291815b0196120a85dc38d083142e61bf8471090d42de02a805705e542d630b8162a15701648554b03824a2c0a859c25d045d42c60678714a15f097413185a8a15b00e42a34f5d803a3d72855c361004542a605a80e8a14f0db41ff50a589621222851c5db0a991ade35b829e82ef0b0407f82c8823b09ac0fe40cd823a05740bb80cca1430ef46844e3f88ee049471f909fa06a136a71fc4d509ae10040928e3e8243048426b509da11a036417d909b8246033407e815ca1330004648879aa11f17ec84a85e09923423c64850978782337a84ac29321291ca60198728a11f423c6635095852a008a849c0010f35424613681fca11f0814653508d9c22008c06c8482a117058c0b08199026942260378414a10f177c160508385360d8a05fc0bf01821782840c0c50bc141f62c685f30ae9231e0d088c6a0f7191c6634fb982be) (q (ReplayFast.packedGroup 6 0x4b2618c2091861323664f8d39191a323c69ccc9f0416081c6524c8d841232321f2d04f1a7215e47b88909096a0f927b8d04f1ee2161c3ce4f718b0a413a735c05900ae015417a85df09b523ce7098e6b1c1904f609e88f28f731ee47bf87b292130e1c7b883388fbb31a448443e5870e022c03e801b21ca11843ee83b507c943961c690cea1b312b445450a985ee42da7f6c05900ae3fb2827d04f210f246c7bf890e9c07380c1c190cea1070a4485b507d80ae01541488e489c9f015c02a831d1c9d41be02b805520d91c1602b80550e0941b617b82f0a09f15e480d45718bee14cc2b850498506091a81fc4b31ef540f6010801f05354096237848701be037414280d720d9395e2958e56879f0e341e78eca9d6f17dc75b5013803e11d47ffc4db0e9a13527eccd5d070211c430d4fb981ba3e327d8c2f91f62087c8114fb1804604ac7ec4fab8a5a007c11182991eea3ca4724843902560ffa7bfc05700b23ca234ac3930d293db611182f903263d8e12580a900e53d3e29881db1d950a361c6806f205226b465c828d0c36037485c4f4985d61782146c06f05f2049c7dc40d1851a03441504f2389ba206a790c3f30b4d3c6621c84d49e1f17a47e38dd29dcb103c7ad4ec78bd23dfa756c1af0a4d3a462fd82c89d0f14cc2d44e718a66399e2d985a886630c1c706832d04260cc272cc2bd0bc1395e13285769c2f09ac7f1436d86da13342034c6d819e3b1424e8c6c9bff0c4c1a8428589b60a1426a41fb8bc215dc0e681fa8ae316cc2b84deb801a3c3a0fdc26b057a07ea6ebc38d0a8d36f62d984c29b6f18e474b43d58c72195c1ea8e0e9aef07547654d73871a12026b4c43f1f55358e2d98e0e8c930fe43244d41887e10dc7aa4d3b8bee16cc2b9480183da200264fd013193d010601e804118b531360b58165189932d61058205196934ce01080190026003417d90229a6307047ab41d99c1e076432b4d278bce137c72b4cf3806e1202659c5e91ab50c3611182f105da1774064830d0b59030605e80c109ad27ae2eb90869227170421f863291fb17b40f688a0876710bc1d948f98c7a435431948f58a3e02bc29148f39a62358c09d8d6891c723a447189ee91d3161c2bd89ea91c715fc60246af8d1e1aba15dc20103fa0aec0e648b19c7a3d5a08cc0b9023121967e0822a909305fc1748f48907310dc7f34827898204ba401cfc11cc11dee2fe859e8ee3190c25881110a46042c24182cb0edb0614063476b885a3ec2379c00b0de51d8614782da8e9b060409641e78072008c1bf81e68e8b013c0268d3a8de7007c1ca466b8042007c84146599bae0aa46f546458c7e149a051c0a31e310abe2958ec684cb072413281fa82df10d41b383b4800b0abc0b7803d0009157e1fc84da8aab13b426b450584da0802271ce671d25138626f850483cf00e40f3436f8bb6135c26d836f206905be15582af02de03a224dce1109010c560ce8315069d12661fe84d489230a3c7b183070d0a3ae416d446d8c7e12e4308446b9ce2131a1d1c4dd207e0cba113c227043605220bac17500aa02bc75643a182ea04b21cfc1cd03fd0c2e02b8053048e1e22184c1cb076a415c01082bb03fd0bbe0b8848d215108be211835d074508b6117822b03a2169a0c8c0ab085a102c039800f07fd063629685a882db07b42af413f860a4092084c5e70ff5039606788f6807714cc7ba40118be2004401d849d008603947188dff021d039601d85d720dd00ee00885e30bae00ec07282cd104204fc2fb85f91226306c426828902120b343d48045008612d47be90491c6235cc2828db70922155438541098076039416680111836175c084413f8076039416688da81cb00ec07285f111b503962f8803b0bf200442fb89130bae0b4c07241098f52011c25a8f7d209238c46de40e5909a1ea426f88ed09ba023c0468047008a010c0728d7f1bae0aa40b683270ef241247188dba81cb01140218493207a35da01dc01100761ff407285e3021217e4416813f10e104263d4887d09be21da01dc7a90076178c008818d031e0644144882b019e0a9c0c585fd008604220c8c5d70bc600040c885f905dd06462fc8830831b178c3d4860302e71cdc36f833302831cd4381805f8b92142a01dc0e509ba1ea42f185d700761d142fc87f31c261cb439a87370d0e1b2438186df100a138c26f84e1101205cc18483070fee1de43ae818f0a16235c0528ee50cb235040898f630282009402f417382e61de43fb84d7051e39620b9ce7b0eb905b602380431afa124c6f540e58bf217dc3d485e30c061cd4381822d21a6385c39586f30d7e1cb435a80010ec21a4441888a70e9a0a246e9882b074203941cf87370dbe1cd438181910a12029419940e5831a0394185816d02e50e8605a846d09350e7e0148047008a00ec069866b073e1264655846b0c890e7e1d0839f1ffd1d863d485e30c061cd4381822d21a6175c3b08e730eb91d863d485e3045a175c00886030e6a1c0c86982ef808612d47be8e310ec2042c1448f4e845b00442f185d700861ff44168871051212d47be8e311d2220aa0f1c2fb05dd04fe25a82891e9e3a12008c22d03c623d43d48091011a18f4458801109ee18ac15688f30bc617e430187350e061cb435a85d700fe001c3b584db07f23914038877b0a0a212409f8fd68ed7) (ReplayFast.packedGroup 6 0x185c2d98fe522363a1a232c58508c938fe1c190fa9bf710e41ff4d3b82f238ba357c053048d16de2db8f5488d711ac3b042778bfa0b4a0cbc0a104ee1abc0cb4ad5860e1d82569c5dd052a40da567cac51272063c5464ac98a9a0f5c2a4480f9e661352045c047096a0eb47a9843b011600342ec880f159218da045c047096a0eb40458ac11c7610ec1d88f530bb2177c40786371592448c7aa848707262f22564c095012e022c68a9095064d2b0606b80df00450f3630187330dda16141e64ab9815e3eb21fac3f520250c3617c830c8ee306c43b8493b803a24ea3b2c0930ec911b625a846c955b190c6fd456f8ade3e6a54fc0b11e692a462998d3a862b0b2c18a43538c760d4a0a9c15322511d16025874494eb02ac7724a03863e436a4d1c2fb217d1b9e2f986e69277002c71f476586321d92377c2f70ddd04a627a812889a3134482d46d5806a1b52454c19d069d0fc62eb83f0903f207c83d83bf077633ea40fd11319ee0f14683471988a60e0c208471784d608022c4c4b51151139e0c784e682db1c6456a881f15722ab438c8ad50bce05b456484a10bfe1cb434387350e061c5c49d8a0315a61c6456a85ff0e6a1c0c0b68ac9134605b456484490b122a7a38bc16d15921c6456a84a10e2e2a440c790d30a16138426e844915823e145568a9f08de044c1c08ed8940705b45648aad1406112453a4a03955a1c6456a85e702da2b2425085ff0e661bb45018e0514eb417454f4a038e322b542f3816d159212842ff8a030e5a1bec1b989ad07de382c7e78ac08e3318e438c8aac9347142c0c58fb914051c665678719071a3d0a38ccacf0e2e2a440b68ac91276063c38c8a750b26268a53aca750baa375a53ac717152205b4564818f0e32184425f89a393462a7c139844909cd245625b90628e332ae40b68ac9093e2a7c82a8ace8e2f391450143518c7a0d42375c5ed10011b0e06b86208d473b241a345ef8be61cec7fd904b04da143a2c4cacf0eaa2ab22bfc4b31d1915762378e7288db037c1c48484841f07dc0e9416d8e2e2b540b68a9f0b1211b42c98ace82db1c5c56a8a751572268c2c4857f0e2e2b5431f85ef097a24543088a9102da09cc2d88657060a0cb436c86c30dd62b3c2c6855d15a505b64d185890afe1c5c56a863f152239240b68ad30b1a2b3a0b6c27303da05b438c86a3041d05b62f7839d02d9162638b85f115a915fe38b8ad50afe1c5c56a857908da16228a9c5f1122929d64258a74a2a312bc241514f909603ca8a6c4af109602ee06380bb0905452e1bb848085af0b5c2ff4a8189623df20bec5f91e620a4418e817c8e2f280c38b84ed15822ae423485e70c76137440f86010e5a1bec2638f791c3e2a0408a893aa21f38ec2084e2b8a563b2a38bc63b0e2d15fe2f989a30afe2b4a3a3c4bb0e8d16262c48a9e88133dac2048f868b1316244d1481f8b0e268a40ec3070ec204e435547178962148c38b81b115211c5e291818b0e2e307c319912f15aa17e48878a751e16280c17c8ec7060e2a0238bc51f0a4623d440e881f1f5a1c5c7078ad48e2f207c40e88f50a46147c7d6862f0bc635b4715910f0e2d3eb62198fac9c5738ac291514986463f9275ac46f1cc63ad2865c5df05220a4c09690caa28f0fd41be8416a28b13cc2dc880ea28716cc7aa4ebd809e3af2394c4890e52149a8a0c22903a544fe167901686a30d44319511b860a446a6ffc63d05ee37fa89ec4a1068d44ee23783f9050a121a89cc5630a090d4e2fb84ef0b7a18ba1a8c63d06a60d446b48630a26f04b4099818109a944d61b583aca26709ac34c51318c863dba897c5f70c6538be7178632a25b10b41ff4fbb812a3eea66ec2f904463eac1518cdca25702f40974d25805e3492894c0a7005e01ca893c70909890e5e2d6824b08723fa21a4c397069131f6010822b046209a40ca4c7998f231f41028c7a9a530ba40654cb784460be41254c479a52311c65b51258b0e356c1398ed6a2470e3c243511b84260b625e9c5e717a6446688c85e70bd217342f1863b0c622be4182831d062e2ce45b4911b17aa09cc19686d70d920b64109818d17b1447e180815ca233446488f5121883210541b08406a23f179c5ec47438e860bb288ec5e70bca2f5a88dc5e713b544662f385e50b662f5a6a5c059008a09b46a54fa980b210dc7d4511788a6106288acfe9090d416e0c0905aa12342442d45113a0f63422888c2ff05ee04b2887c57b15a543fe02290fea21b088c2d6510b87f216b2884c411082e441e0558070a20b17742ea82c09f5b09bc7d650c185fe0d52688c17f2181240e2058903001e3442881c3f31ea94406169860f021543fe0e08362a1fb07340fe50fb8a5a153211fc35f047d3afe0588ebea1f3189c2f0456d8ad215b278fc3db1e3d3b061498e9f1d813afe1318ebe84673f0411950f78a6616942b943a58cf61ba41d2436d8b520db287ac18301e53e6e136843d0b810d8e1b18f9aa1e700841d650f1886e0db23b5c0f105851026204876a847f0f5c11f50ef8602018c0b150eb81ba3e22873c4831efa3e2283dccfd0772345a613c2f9184d413e0398246a01b059c24780ea9ee310f41da4e49897a1842613ce4902fe0bb260bc19f0a4508266138c170412305269cd07b19cd32868068c8a988f081c6504c31986a30c46234c9f8192))) (q (q (ReplayFast.packedGroup 6 0x13ec355448b9ff2122c32c86ab808e12d43f14659891602dc27dc59305a5122e45b808f00fe0a0c35584fb091602dc3a38091011a011425a8e8b0bd60b4c2eb87bf0c1a1ea416684f71c5e3de43c28c79031e13f432c8cd28d57011c25a838107d119961448e9289f7122c05b8101011a01fc0d981071ef6436445b448b8d5609dc3ab90030916199425f809100fe011c02180dd20ba042c0d287a908c20b3427d8493091a37923abc27720ba230c3a4c6391c3d1aae06e85890e8e09cc3d7467f860201bc12646658cca236c32e85931199199625f88da8cb309cc3ab464783da35d46e7848f1ba1138e31d904489170b4c05b427784ee02de24580b7011a01fc02184b5088e043c06e81b2891702dc02280430976122c27183f110b9138e271848b100a010c05b84bb021e069422380cf106a191a245c043016e12ec08781a50316111c067874709c60234022867f0eba122c32c87f3057e0fc4800830521d61fdc2aa8e77101119660c580b70e8e011c32c83050d563b1c247848d0af237c433283ea891702dc023848b0cca0f9c1c388128cff138c2f38043016e12ec08781a5088e033c323448b808e010c6bf8d810916360a323c747031601140218647057e17e418282c5065e0a1c7c846478c8e02dc33f804707ce0e1c41f467f816e114c41946478c761d1c0c580b7008e0a247eb82750d6a15e436b83eb07d20cbc332864689c702dc80b8043096a111c08780dd0316208471888db09c6213433f83050cb2315a33fc0cf0e8e405c3a4884c89c703743bf8821019e0234022804307e24004875886d0aaa3b1427188ec8c8f0e1c182912f11d102de3a38647202e306c3cb87a9016e00040238043021e037424e867f1132063c3518d71092636ea3cbc0430962043a323c18b0f2e0dcc80b8c1b0002213c4188647088e12742588e130f522264416873508de1c0c270889c909f1e5c1b9804500860fc441684b1090120b6046807f10591e5e00088a30e8e405c3cb884f0316010c02282bf060a0fc460d8001113221c4223849d1f0521c600081031ae6225a427c043016e043c258847f01ba1ea46dc818f0cfd1e5e0218797021e0004418818b00860434323c0cf202e306c2f48747008a1a4414482750e4e191c84947978002228c80b8c1b106217a424e86030e6a1c0c3cb818b020612c43d4889909c222742378487071a225a3cbd0171836000441885e9093a180c39686b5016e033c7eb86908cb31e5c02380450cb20aa42478dd88f2f010c3cb8d7d091e37b2416cecd03651e5e023804500861e5a3fec04521311e5e32c8d848e8f1d1c43840ed999603b466947478e8e023c03f8045000e004c3fe88931caa164c3cb828303ca32423fec7fd10e6222c3a3808f00fe01143cb82831dca324439681d50d6a3b0c4278877200220b243bcdd30ff921ce8b28747011e01fc0228797050634e23a3c87d22ce224c43b88730e8e1ea42508d1f096a21c23a3c63b10e61d1c438487390e23a3443990d9110921ce4388e8d0c76040478088729d1b21c4048808d09ee12d44398e8d10e1459e4389055110945962c78884a2c7011c02291618a66457e2d987c890fb1374438887722be1ea426f88730bd621f28afc8710c761d1e3a38872a2bb08a41795039806e40e28adc22310ce0bc42ee86190c463dd27a8c46f1c2939467a88e511f2920d62f385e9106945662798f84a2af169c2d6826910c945562d983d4892b0e3424a51298706151a48ac5f51229380605f847d0da9200629881c10a91194e18388010ca63b926e3cdc70a0238021d2c3750c6d03ae24783a501d534fe02580511a7d446e2668437214d35ee17c82ec9af3384424344858bb6121227dcd7909f635ea85fcac109090dd685f84f6805700ac1ba51138c7643b286dc5e108eb11dc23a8022a17f18ec31843a588560e9283dcf3f012e404a633c52702f6147a55cc63b074e148c55c851e989b443421c8f7484af06bc05942178376095c10b4c4b989a319c0b38c4aa0c714ec11085a8993f0be411182488e871d0c17a457d80ae15f2173c17f05ce327a82dc081012a118a81bc5390a762b02812c31305ee0bb26e1d0251b8613ec6e2502589fa37126b4c6311ad218ca809c0b108c53fde111818c9f9f01bc30d4fad83aa3b0a294c3010a52257a733c5f909da0e9a69ac22103a514a6180852912f125ee19190ec8f0744d42bb46c38bb611bc2388e67080d14a629483010efe1e0c7a786c303ba38444b9c4b11ae51b0e180838d0efe1e0c76585db0d85174e6b985db1d9514a629485d3060225e24b3c4b51ef5174e18089730efe1e0c4b3896f0ba6257a4b3c30112be0c044b384df08d22b7c4ab849f0a56185c1c68ecb1e26105c22483ef0fd1174e17c85d28d87121c2a680df0d852536110853b03a514a618082f9127a14a44b345eb896a3a322e9c38d1e9e4092294c97b12e614a406785d312de11a426f89790b12255c224849f1fed174e23784870bd6257a294c97b0a52174c4af45eb871a25e22e9c97912fa0e3489d4529929a3b143598e6f0bd625cc145896f08d2382c2e983ef12f214a44af897d1a6a3b2a7cdc41d0706167279dc59d1e6d3cd608a8ad491fb0c1c79d88fc9e67060409846c7860e1b1c56a4e938bd209d273bce771d253b962f285830c013b662c7904a9d93) (ReplayFast.packedGroup 6 0x1fcc51a472981ba18ec0d284b10e52058a3f9c83105f63c2c06e8b8700de0acc0b081130fe5100e0938f4522b21184201485b87f23d12429cdd31fae0754427c0cf105920c64188749146921361919112909317c43da8e0e907f40e41ca483587f2450a418c3570f062ea45ce8831106712845c7483181ba2cac5d48b5b153a0a2c302874b0e6e075436f8b87146a20b67c68e190cfd20862d98e1a903308842d642db86020b6a409c26d0c6d202685a8e2f1a2218ca402cf0704891ff65cf84a117211fce3f98ba88fef40f489a47838c76056a207c5db0bbe1e0a0add0bd1502037425881a50912149c2918033081e032c0ad47f3973a2e3c28b8b968fc70c4c31e8fb3208e18c23e6c65b025e0a647da4001800238023ddc0011af115f6000857c8f6f000486d4475800211d23dac00115711ebe00090be8f53000481b46d580021b523d3c0011ad11e8e0008ac08f3f0004569479b8002432a1a8c00106a11e5e0008fa884b7000412d479180023aba1b1c00106c51e360008ebe8f1700047d847858002423a310c0010c411dfe00088f883b300040ec41e78002079a24dc00109351d76000902284f3000413c4757800243523a9c00121c105d600081748ea300044d147478002231a355c00121391a9600090aa8d470004846444f8002113a348c00121291a0600089008cdf000468a466780021d4a1bcc00106f119660008fa08c9f00047d14649800219ba323c0011ebd066e000819a8c830004781409980020262228c00108a1008e00080228c2b00047084575831e40c22a5c3351ee913fe26f86a289f738ec2bb44bf8a66434224cc09301020a0418a42db80de092a16cc28b0c021cb439b86c90dbe0b6c16c832d022a084c138838b12a9125e2b88e272285122e2eb90a722363ce2230c2f922b5111e1118e8f22190fa61c98fcd090d0f8e8578ee085d30f8c174855e87c70fe431685aa87c3206c32485db07f2442c42484d886ab16742a44343800211d424c8022867f14fc2f0433b8bc20cd600086a4859b00042768d431572046a13bc5b30075046e2768f98821f0c7c2dd8630816f16cc6b6408f87f2206c26c8e1d08ee04b2046c3170235011e27690e2808b43140b140158b321972008c00100a6008c7089074800f02b43404001802a02dc16880010e460052000c001095e0052000c0b7002a19040008045002212fc30a4001800e000445140078022005416684dd0f52001c05b8047203a01143fe808f067e307a023c015016e216c022c01505a202da021c0cf04e9005600a804321261aac3d74043808e010c1f18044808700543dd8579002a02dc087878b0002424c13b85e50c021cb435a808d05961e347eb80cf008502363c584471d060232087c579008e110c00a804507be3dac08787a70f5202443d1410f88a622da046c0b71cfe1e3203fc38721f5011e0228015008e1e7c25a8044808712d4021810f021a004403f4045a126005600a8001011a1f3200ac015011a0112048c4a11a4d023672280b680ff02dc31e8091011a010c19a401580fe00541c384fb0b2d0cd60858e850676401200ac0b7002a18f425a8011012202347b584f7092e18ca03fc015096a024403f804707d20fac1c08460811f31fc67284ff19c1001e003863d016d004e6578c99040a3342003c0070026077c72180b6808b023c03f8045000e004c14081df1921043e05b84bb1add005600a80b7021e0cd478540778a9632b200ac0b7021e0d0c25d848b012200541f084ed016e190c0d88f0107fe023c022801306aa0bf403b8527045632341ef83390bb616b4522434386863c2a245d131016d0f8655680b6821f12ec05b80430362043a155c4c107fd09de3da858f0f35056e0ae866702b502de15587af0026001c05b8277055607942ba82cf011e01fc02282830b2e3232155c2770bf2122c13b8747008a010c327827305561ad436b832d060a0b242ef8e99096a122a155c2ab07c202dc13b82cf10420a2c800886c87c3122c05b8277059e0aac41082a1019e1622155c64f0916191c2bc857504ee1d1c02280430cb2206413982ab0d221cb439b86df20620cb40c583050592177435a82a10ea2033c1f0810a8ea31d4414f46918c02179c46846598e8e193c1398ee50e6e1b7c2458277008a010c19683050592177c25a8e988c9f122c32385790aea02dc13b82cf0f761e2c3da85e50c021cb435a864f03aa3b0c80087908c9f0e1c87d87b68c8f1aac2454575891609dc2fd85750b1e3ff22bac0b704ee15d4167874712161ebc2c382730c9e179c466457584ee0c1424585750b1e13ee8b189048917122c8b188aa891702dc13b82cf183600043cd848b0b3a000445181d50e8e01140218cb50a92412c2ee85d5114e0b242c185e51dc5122e05b82770d220b3c60d80010f36122c27d88a71dca1cb435a8ec32002214a27dc0010bf63ff4451448b8af21d1c05b82770d220b3c60d80010f36167413985fb05560a7c35e873720f21802155c04500860a1c2e6902084ef122c0008277115a1e6c418808f00fe011427d82ab05063232155c001106213ec34882890f36001c00981d503ca374c44086b3114e1afc2f681ed05560c142f88639183e392482044fb8002226405b860f00021e6c3a3808f00fe011c0228043050609cc45188810c8e229a245c48b016e)) (q (ReplayFast.packedGroup 6 0x12942518bac97032e042508b8497bb12942518bdc897712ec3aa83830e32114c6c24de58bfa16726ecc59d218d026e87a809b0c651ca639487829b07037417c90b71b061e8a6ddc30715aa04e47634a8195023a845ed4db9a1ca3d3c4638d729b0b05bc1f34d83852e087c1798c27225536066c08d5f8c2e056e17d815a9503128c0b94163834a0c040b180691f1a2a042588d5e9b03069406e84b102ba3e54085437986f215326bfc46f213e3e124e4c6150bbe34ec10f81eb139235ea6bec1d5019e0f3a6bcc545205135c633f800705b535be07080d90c4135b60f68a8e9ad340a435290889a7f018c04c451388a60ce430b841121e2144a69dc615043e3fca69cc2f91e150da61d883690901225e2bf8fd88ca718ec44b44378bca194a1b6c43706d9199e5d4866685cf1764173444785f2111a49dc01f1275242e31d890a975314bc5d44d27809a34fa68ec4711ec10e5e1cb85a88f370a543cd4a038126280a2f7c58d0bdd1e2e86490e68e0b1c143c5475d9fa61d72207c5d7081d0b9e2ef82e70aa9345623e85e08c9f0c8418f864e921334ec1d348ab81ba447a086c10d11551ede2fb87b68b8b17dc68a410d8b8a2ae408646438976190a2e2c5c5021a15e448488aa9a2b16fc2b946438c863b3a2e3c64303623c022e2c57b0b8e17144d18bcc8b8f171456f810c8b8b29842e28e450b8e2ffc5bd897717c612842734d118bce17a457e4cf387021062672c389006a1222670c615196b12d424184b522961e8a0c1c185030618ca656c5e90bca2c42648cec31ba62b7257fcb4109be2cf2407c5e5101d2a762ed900b0c4128d625a8f6a901f179c2f48afe821b04341b243e58602426a1abc5d5101d043664883570bfa0ea451a82d30b0a14ac34a8579218e0f9486680230a92075430a854715de17dc7f080010bc232ec062849d021928d62c28c9106ae15e429585490cc607547f08a351976161c54e4c918b0a28e263fc8f91d090b9e27682e7074d1f360c087cc98f30f0c6764aeda12e338251ac3a920990d5e2fe8356875315e41d485f9146a3cdc1c38aec98af024c76e4c3f86fe1a8a120c46904812bb61b2852b07ca15e48668aed0a8d28d61d48a3507520f942bc83650a5630fc8638ad30a8d30fe2bc83a906ca14ac6eb8a44955b150c5564c1b9c7218ba407c5db09da203c08d4c179ee23cb43174ba986fa151a3b5c3250ed52e9e0c68f290b720ffa595cfc516552e962fc8ba185960b025cfc031006a058a3a3c74702c52e762958ffb06be3dda5cbc5f90f6a18c413682c895a70dfc5694b87819e1eea5adc61510d92cae0fe825f04890d962c2836495db3ddc0fb8ad38a560e4c46b486d8f46435a292c095087e147c436852495833f148484ab9870e3e4a51ac387096a28d2556c4790bc12a764e184a1138928d62bc90cd07ca151c2ed85310f5d271e1c9862093470f942bc8495a19a0e3424a854712ab14c43d1490b8bf20c942788632827f434c09f8e7a920b0ddc351433d8b020cf2116c22d0b5524067688ba091f311bc14248ed88de178246dc10b056e0442461c8c30045235e30a8784858b041c07e82c491a30c8c04c48cd918e120c240837b0f45231e23886150f460e3c24445358a6e176c29a87a30905230e6798482916f10bc89a47f3830e0262228cd59087e130a046c2cb01190ea6474858502e60ea4426835307ca12ec31d889708a21fca263c63b098d229e2788450914b16fc2de809890670c5c41943a9875217f41ab858720ba27521d4c3a911d2161c455827713190ea61d488aa910b03bc01143a98bfa0d5c1d488a690571a442f045719522193473843a98bf20f942bc85fd1f1623a445291430ae214cc1d4888508de0fe42f08785050e0e247b58487093a033c41588ad8bce2eba442c5871372277444289e29157161c4f648a78b0e27a2452c587124d228e17c8d1c872b01a41ca489d80de057a022c04500de20fa44cc5b51fd610d47aa44fb89f63d52061c0c30591225e2788c168e530bec39444ff894213fa442c1150a2d1be637c84ca90fb13b45564873862e130c165878d069d20ce2fc82cb06a11ed6489863082e705cc7228a3482e72d6c3da8639110a05ca3f9cead01311ed65d487b502e62e9c51a888504460be413b863b1e5e0d245d28b9d10e617940ea871b04e2064a3dac7f312a91c9e13989c282e705cc5ad446b8bf21ed20b9c7f310fa05cc31c891508d618e448a895516562a745ce8aed138e063c13986c70e4e04540678e85172d11ae3f9895511262cac4528b8f15da2e5c4248469060e045426e846a8f6b0c141d342d98c2a120a0b9c87d0fe60b645d48b9d106605ca263c7b50c5d0b6644987f3165625545d48b97022a2a745c38ba7146a0b642bc834906a621da16cc28b171e11a42f388a50c76180413a82d90e5a033c18283070df6120c57684c70bae3f9426e87b4912718ec2378e850aaa13b461f488b8bee096c2f048859ef228d20b9cba912aa2e745c78173031e179c440c5c711ad21f625b87f3093a12c41ab817397522d6c4aa8b9d0c0a063c0b948778b6606541d6857090e72ea454e8f0f15d921c62fb85b30c6d21b625881b290bb047c13c483f9d0a120c239908a808b3a14241848908e611c41ca883f00660112418c6331cd218c23f9c2ad0fe618e47ef88308fe7) (ReplayFast.packedGroup 6 0x14ac07e847f080617f410a90b3041e3f245698c1891af03f423f84030c7a0c5c2fc84c304c6244a3cdc3ad0aed0c5610f88d681fb100c18a83170986362c1a7904b0ac60afc4f580fd01ea120a187c3171915083e149820e842b17ec148830f1b2a351c10a8e511d210c561568d8b08fe100c18a863d062e17e42618d5908a21ed4645834f04da38cc88282c113d615341f4879a9b170b2c2014c8b83620b2c1a74337866e1e54160447f9d9e100c20e85fd21f60e1c296837f1efe0e4c64588d70b663b021a8c3170bf20d421f2c66f0d461854011847f07c930fe34a8c3e88eb15346b78dd4880711d46c584031c8a29126c5c5fd083a43ec1c38a9b9dc216723eac3530b6617dc8a1811b1fcd11d623a83871b161f5417e854d0bb614bc298846d1ec21eba3eac475070e43ec52247af896a1eba23ac4751c8a362a23aca45083a17f42ce87d5148906b654d84a5203106760ce81ad1ea50e5e17c8223072d09561fc827d22160884011847509b6206c06490f8832f09541958196956708848318f290b6a0ffa019cf6d006632da54dcab309462a6a770cf071dc13e6e6f2841c9e3f14b478f4d8b80be3e6c20e8d8b1dc13e562968f9522bd3e6e02f8ecf883a43ec2fe8ece9a6b362c69a4f999f8a07d44024f958ac2389c42340c381863fc215acfc505693e462bc841d0219134e79f84d321113e2e1108396945728ac4c842d78bce0b5a7c1c68108313d7e30b84b111e908c67af85e0845708ac1184f6380ae014c03e808920913d8602b8e669ebf074c30a4f558b6606327a9cf7f1e690c9619288d08a1b14342278323074d3d2e04a840096032c040b94cab9956081466644fb8a6613ea515c27314553b8629685f70b663b8427d4f39984e04ba79ac5bb0b720262786c5f70b6602dc3188d411e193c7e2fb85b31e0e450c7138576863318f418c90ec9e0f16cc781c2651d0d3bde0c78449094a142a771c3ef1e511f562d98c8b1b161f52770c18d108e163c13290f69917322c2cf4edd8b1e322a469cf9b21f51b1e0c786c68ab3234c2ac41ff83fe362c4004ed1883a43ec767c3870b393a0e0238e8305993afe6008979031e2df21aac5db06a904b604a812c9d6715e479b810c8ecb1d947d24eaf88a644b270dc63b0b663a1c05b84e3043a386a57acaf519a13ab622784148ed717e43b54ea18cee17025e6cbcd02e53a6621c862e92b311244ac4d258b5a169c2dd8fa482a7054c69285269c3713c419341e99c3607a431843a5864e1ed2115c22b1cc2024c04b85bb074913d61c488f6826304c40bf81810c65048627a81209d2716e42d34e8f9eda00bc65b47d389ee1f4a746c5e70bca2f826c2cd8508213a0e2eb8f4b0aa939fe2bd8b109a8b0a3c1838d449cf70bcc734912a9cef00dc01791169cd30bb40bf82f29223244475985a699e3258c1ce897499d733ac6788ced877633b22dbc5330b6e3e942d64c97992e105a63ec53918fa3862733cf630489381e7038b8c9cab0ebc7f78911012e08b2718c01f1c6139261da83e69c630ff47ff4e1987ee16b2709ca61219e0cd2284c4490a1133f677b9012979b165457648458aae2f321e5ccd1077e33321e4c25f1fc50f161e28cfd07920f2c67d4425a14221142124e1192223fbc42343c599fa34041e28d1a9c0311244e94cfd99fa345c1e38d209bdb38ec7d388469b17099489c818c9b031204872861486970d2c6714ca999560eec65445af9c763d4c2d74c8b9c7615844234b8184d208aa5a8c5a90b56016419a4b13a05a32c22b2c3b30aca3c7a587d027195d2c061d6881e8acb15941b54af599960ee46664aed95da339a573c45b103d2b667958fa71c1d2a7602c84129393098c2e0474199161d0464349458726038447b4891a1ca0e3454e46e38dc618022acc3cf21ca0e3485c861b00621eec7a78071010a02ac2038e5c89ff18ec27f86188a270c74733416381ba058a27fc3810a250396092802280bf017c2ac88911392017c5738403128a2c3c0c7810d02da0e3440e8b0103aa128427f871501ca2c224e4c05f15e9100e02f8af51122100c508489180be2c4a02ec16900b91c86390807108ae149a40ed0e5079e3b2c06b80df0c4113a67618ad8890b37b46ea4403871a03744d69029217223dc274405f80be100c0b685e9021a18041448275019e1cb435a8dd303aa0f3c522440380be2982198c05700a6362a02fc40302da017c14485e9021a36e424e82751afa32ea02fc33108062dec2f4810d0c021cac35f872d0d9205b41448275019e3c3c0ea896712ee017c25890d709120e3c242817317c62d44251881c890b177c17c90b71391017e2f4810d0c021cd43818bff1502017a201c4030bd22d9408686010e5a1ad40b68fd7019e3c3c0ea828906621cac35f86c9096234ac86b848917920e4c4ae88c113922ef479a8b3488072f242f48b65021a180439686b502da3f5c0678f0f03aa0cc420185e9021a180439a870312ba2f0c5c0805f831e017c38d4403896a0e1c242854c866317a408688910c021cb439b86b50dbe0cc4429816c866336044488bc90bd2043430087370dbe1cb4364830101ba2ae40b68f0f03aa0cc45e18bb317162cd4224840301222ef2448c89116ca03745bd8df1879e0e347a78ded83ba1eea5d6c1d51e1d1ede29587b6970b0c1c7404b819702))))) (q (q (q (ReplayFast.packedGroup 6 0x195a733c09509e23812728cf2b1f4e18ba29ec2950a790336066854f871a153a724cfc7054938c623d847d07cd3896139898c9c37362c28983389c33087c10740078496001c1264e059d42383a6eccfc5023a0bb26eac243082d2566240837f0f45254e4ac89529b8707741c98c189b1714c40ed854c8a27176c34a8614856b18ec485851305692d6e2588b5b0c2a0dfc2404d8781ba36061c690a495eb443c57a4d6f9ea244ac86b43b382de0ecc74e8410899b133427b4d4787f23ffa69ec81d004d325e2378c969a670dcc7024c9f871a306264bce631e9931fe296827c938f271c2024c4d8a7e1012560c1c1158121ce237852d11da18941f486908c870df41c886908363242c0d888730c85312617c8f308e131c242704c2d8b6612fa1a8c2fd06a12f7e5308a410a66358c2d9910304fa13da5eecc9708b52f1e08a8ac29783114427b8d5881c3038481c848689eb038427a4baf87ee26b25d2c29111912d961488b2b05f23ef418e87b4806300c48834b2b85220c744644b0382723b6a559c2930bf207341f049eb810a1154724490589be27e2442c44901210b0e110834282ef17ec3488177058607dc44247fd97ba1ff2463c21f1a651e6e44c88768a1b242c2fc850c8abb03741808f930aba39cc1c483770bb611cc30a88c71f1509ee034827a8d5f025c137879a847711e41bd83f70476105a24dc0570d5d0e16482849a80d701ac1c2496584420b6a2b9c3f70045057e03783011ae20b6c33f8f8d02be08741108f3f017a0a0c20a8fd108310d0e581834287bb15dc1ee857282bb048c06a815c92bb312409a46d59c7a1b5414d8d8e8677185419d47978f2e3a6209fc13f193d256e0ca85a90452008a468c0db20d1231e0be908b047616b42d48439214d1c4601087109177078416b48939e6a3c82440c3f918fd1e1673882651521193e25a88c7196901b617c8223196e01b4033847900a619bc3ae8e690c9e3cd41f985aa8e3732dc3c2806d0cdd0ba61148e7a85cf0fe488684470bb60ba20d1c46f1e45050601381a30752256c1738bc105ae2d8c0c78baf0bce128489e81410e35068e0d1802705ae2d8c4ad82e717822bcc2f4818f175e128444041a3804e0b5c5b1895b05ce2f04579805f031e3b1c18381a316650b9e44980271792009c2fc83a90c76256c45d88d105ce3c2c5208baf17720be42f384691666180408a872d0df6361c7af4893804e0b5c02f81a3004e0b5c5b18aa900be2bcc4ae8579096217f44498497178d257678585e90c761804332872d019e1b2486b8d2b0bb6122c2d68a4104260be47068b328d470a5c35149558712122249dc63b11a3242c2fc8f350c5e3f9427788d08347068c5204785919238940c943578a661e12173c35705ce23b242ec2771c35045e39a84a5022d1e7e1d48e7e8e8f3d6c1f346a38a764502312c46f1c6114961c68d80851b0a8c146420f8a6e083a1b6c5db06d911e629c8e1888eb021429244419fba1d1a022c30100890046017801087c30c5c5d243438f860d0a174c2e907c1100e26e8dc2866f0a4c3cf42d79c8a0b5a18ac223061a147216bc027148108562d984e28347088c7b680331d1e002c00788f702fa177479c886682fb443462683fe827f088c223906d114610e442e413d8b0e2632071c1a32181023681e8d8e804f023406684411ec63b64295854d08060cdc4f58403019a14ac220854d011a3d8c569820f06fe1a543c286910bf63454013830102fa007410a908b046e11e40fb833705ad009e20180cd0a5611042a6808d1ec63b642fd83371f22038c4f58605004e185c09f402788820334295854d0d2a02347b1840306fe1a440be8337042a2b4c00e81330f0a11e40fb820f0bf634544ae813d004e0b5e58989d6827b0934003813c81c7033429584410a9a100c0468f6315a6007434a837f02fa0854099878508f2119c10782191db21a442fd8d15066e3e4448583531e16131c04c823d09ba06bc08580e3185a25944f582d6842b14ac2a6837f0d2a0c5410a43378a561a541bf817d15662b4a0becfdb08de1e1207ec2fb1e5d03360668ab902f9033619b817d011a100c2fe8f9b08b625541808d3d08ea0e4c1bf86910bf224ec70f83010b3a19f42a490c70bb6188435180d9019a17e40bb82c50646189431190ef01fa026249dc37f07263f6c348893a92ab3e6c522493b9276188447647439c8e15f2382c63b1c3e1ca233ecf99165513ae27583fb1f0d0d562f385e511a90ad62fc8291063a3f945cb87b501de09a43a1417d9d9e2f7c0be854d0a6214bc46087a31ba905f619b8ecf148a3e4430284030bf202342fe8393070e0dfc0be88c10d2204fc30b8e670cfa0ad423c8177064608ca15ac5f906aa25520bec5f905220c7417c870501860ad40be43379d9e17f42588337148a23041bf8387072637645ad49558bc22554241413f8e6e1b7c39a870317862d9409f895c97bf023452289eb070e15347b185db0a6214bc3d749eb9766128c5c5490197be2402489c5a7223618da46bccab192911fe0fb82c8888311fc52244058bb635bc243408d811a0e1c25a8337a146120207ece9d080a1102046c403011a03f213dc00b01c2422a10ac20f15a503f607e847f0806235c295821504f615347ad82fd0496015c295854d0bf61a541bf83150d2219f419b421591ae) (q (ReplayFast.packedGroup 6 0x1bc0b082da80eb1794371855a8057298c09e847f0b3e00ac64d8a2706661b5c36c86b50e5e18042e685e700ea033c1508ab480eb259c520402b88fe167c2cb8075193604f453181e104fe044466382d3191e331c0c58551093a01e408582b9056e12740f08c35194a33240db816904b207cc34d869d0c961a3c0158cd1014604dc7bd814080570edc1ef83db199600ac6664079876e331c07b855101d6130462a8cd9199a158c806848f194a19e433d81b70d3e1ba403c81f28983158466c40eb876e331c07b855118aa059c0758ccd031612741ed8cd10a02039c52e41118316127415382d30222033c33289fe88ff326c09e827f19ad11de4668a4080eb326c09e827f00ea165c66b4075993604f413f80751bc6378425a859e80eb326c531813d144e09fc16980750b3e335a03ac075060a12d43ee8a4112ce23341c0848101ee11fa09ec13d14c50e9e2cb873e8337066c08dc4ed023609bc1d34425840217dc7f144158c7a133a201c4031b8e37121c5c4c1080d0df679a854a86c72004815427d8c7217c470786990c6106962248d32824b01bc697812507f209f483185ab0bb617742ea821d0abe06941b1824c82c305841098c1085d70a2c302875b0e96213c39b42c39d8a1acc75c828b06020b6c33f821304e20b74392811303162272092c12508ee157a146c85b029109762fa8e0884670c04126824500d20b0a0d0c1d51f2104d62f9861081eb311c27d8c8c81cb19642be837481b33d4c2e040d59c3e03547c68301113a02f402a8e4500de036416d838b08563b548a3828d0269036606c80d51f1a0c0444e80bd01ea015403780e508560df48a389ad1b1e0bac3b48f9e81cb03547c68301113a02f407a80551c8a19fc0728fcb0c4215341be8023043e0682072c67f04ba0c0406a889d1f1a02f406c80f51c8a049c269823281b303547c68301113a02f402a85d70bb2175434b80d90cce1534303838301c90696844864109a9068676a813481b3036406a8f8d0602227405e80f500aa01bc215837d228e26b40d087690269068606a8f8d0602227405e805508562ea430381db01b2175434b85d90bae086c08f806b01cb222c2ce40d98baa1a5c2ec80d51f1a0c0444e80bd00aa391403782db0716076c2158ed51ad2451c79f8e7b0269035606a80e501b203d607a852d0d2e3dfc2158965004503d61be8bae81cb03547bf8df081ab39140378301033203d43499029082a10941be80d502c235c40ed842b024604940728c13012e3b4c1c540d581ea40a41be842501aa257207ac0f5034a380c24a40f59c8a069470180f51ae201bc18085450856430c7e740f5834206640d28e4500de0c0400d8ba906fa451c4d68e4d0f2210b430c8bdd13921d5407a821b071603f477c8efd05a6017c48b87df19d103d60d2801f211603d40808e33102617e430f8cdb145f017c5bf8b19060e2d52409cd8f207a0c8c40982be939339142c9874f1af235c24aece45085635c2072c95d228e03924e1c12708c1245e48b8c08909f075436f884e922f299448b8c05179e08ec40e43d188de351a186c447061a0f42035c68100d635a2023c4b1008d226e1098ee309951fce2b1826d1f7d05ee0bd8b128ea310c43f9473b961e32c21cbc391072d1c9e17b8291215220ca37fcef10dfd1abe2f3803a87230e4487d8fca872f18847778750806714b4151822321f60e5c88580328a1f14ac2c685f31eee143c04b826d075a1cea27dce9113910c5617c820d0f6900ee54b8a2f007639145ac420d85460c5201dcb93171e00ec5c8820d172a17942bd86010e5a1ad4517859d083a07547878ec315d62cac592420d8e4e270c517803b172218e47bc8b2511fa2454575403b807616cc5c9403b945e2e4c01d85f71c4900ee3578b95172605cc4e1858700762c948318a970bf613ec0f5889b03aa3b0c35c86a11b7a08341398b5891372e4c44d8ad321f53896743826509f52f7e2f0821f0a251abe1ea8172833f067c5ef847108de176c2eb863902f241ac74b8915064e09ac3574bdf833e39dc5ef4c9b9c4a289a5efc63902f23de45ef4c67993632641df8c94833f319c2ef85db0bae41cc72d884b033e06bc77a8353114a02643e484e3063e3b0223fc5df0bae11fa73bcc67096e11c42eb85db20aa16347bb84730bbe122487f82ae98cf1f74426c58d203508f61a9890b109a02620aac4ad0c760e0474584530a4e13fc7bd8619222e177c28f8c671cee10440aa8303014e3c4c11e861506da352c4a6442b83ba076c01141f18aae10ac0f84f23a2723b0277dd0591df51096029805908290d061e28341084932762508c9c827f0be431e8313027e0c52613c8670bba443211dc1db04761e8c6f8475d85f20b9c2968ff704461a5c23c875d0cde219c6138e1520fd1fde3fb83ac9e4312b47bd4dcb810602041934cab8ac23e9a628c1d5189f3b2c013417b9b9605ec1028cab091e31420bdcc95091e313a0bcc17902f6307a1b5c36b182d372e6e5848f18a9144660f865709e23cd21d0c5110742135a77ac5f30ac2419c89a4ee1891e31724c3c9871db709cc5104ec78b6613ea760c6572266383a750cdcb1d330eec6654e91812e3bd2747c2650952091a73fcd8f07fd39ee1308d7a9ce7098432b4e67877e33426e5ccab1b950e9631c85f11cce0e9238bc7170a0a) (ReplayFast.packedGroup 6 0x162621d8f2d0b2238da101c505040616a2284c5330ac2389c2d342e59de20b921e2c3591d3a0f1200bc0170de512e66548cb08683348c68183bb1a1d0c8e24f8508862310047ff42fd98be347c2498d0885af19243d34209893a162402e82090946198c16b81e1027a291216bc69b05ae171c0b942c19f92322a104c49d04121a6c5f1420980ba082417e8589093a078409e8bb284c73bc445442099e16162209ecdb91b0e01c202ec81311b2204c2c4804700be242c2fc863b09f212742fe84c709de20044088bb31e1641dc46688331abe3c94149823d013204f419184b903ea16547f282c106220d6413180f701f60d044f68a751942082402e8c30906706bc22b83449027128c408c49d100220440b948018b1213fc4004811971636e451c48019792230413d8a4480e341dc2ac838d01be3dac0384589893a04342c480cf1022128440081d50d362ffa408c49d17c62ecc6dc8a4e900312842f38e490a3d16262c488111785162625284a1007616244004811893a3dec480480197c612845ff474388e611c4215869a8dcb17e417c8f31063a3cbc67f81810e8618c2253cec502e908be139895080ef2c4c46b817b094e1bdc372822f00ed1f7e2b08f251c1d1f761318e728f9b076476a878c8f3b410c1684797840a324a3c8cec302e91de60678678827337a409c8ec4814b112424f8502813b029404e8c20802f007400b88cc8ed3090c0ac8ef28e4317cc74a46e996061382371c5cd0d3f0ea430041a18bd239943978dd30342180234ece650e5e0a7c2e68d5a8d37174c01344b981060c8c49d8b9688c312e4829436183aa033c159c3cf004d0a362968dd6824f0bec2378f450ef2049c1468361206a118473c4007800e42d2146c2b305191a660c2810a8d2716d443b455b8c7a156a0b0cf7f02c10d8e89c83628d1f179c64e467f88523a3a13dc3871c3505ae180827a82bb0bec0ae411982d6046233cd0e51be1125687284948b6b16d488146758f9a3cca298c5311a69199e7098a408c9700bc39046418bae244a30fd0cf1f05143e7ca8a90890b362c2424475886611d2260c84700550b4616885f51e8605cc1c689c085a305cc168881d13810b4649085f50f3a07544ca861f0be205cc320850f0c9627141688e5b097a15144e0898313963c2c2c5824309821062168c2d10be9192e32089a51ba61ad436b86bb0e060a242fa864b05a226ea325c18f0d6e0ccc1828c1f09ba17242834641859e17d230fc5f50e4612dc2fac5f51381181e13b8ee71ea9010e01d828b0bce0e346f88eb3008517d64e6879d02e626544c189a31b7220746f8849d03aa42c2287c2af0b1a43342874445947603545c6412f888a04ba2afc4b71d09156e17e83130419147e4fe8e4509db2a9c26cc4d9158903062d98e7104ee030226cc16d09b22b1c4fe852b0d2e17dc40885b309da418c01180bf1be113662a8851f158a2a9c26c838d0ab513662af8a8b133a09cc26c913f14e1157e5628aa713fa20442af458b81aa1d722afc0d50eba05b228fcac5070e2b1428f8acb13fa362c0b681f303ba12d42928aa689b3136454545558c7217c45b2451fa0aa2b1220acf350319028e2d985f7082a028a276c5b30329053623788f71a5e44ec0a6855e89b323f40ba44098a5a003c1c98695174e43ec7d28d25012e0ffa12ac3f504a90e8632d8f4882c3058401941a99ed63bb447b4175968e05d40949055169904a60d4812914f906a61d081a916990e8653e83a907422cc459d85e70c021cb435a82a503aa20745a343a1819e05d44b38b30825304a44db4175968e06a45a68175059b075469e4175965226dc0d48b4d0b1605d41668b490bca17fc39986a1042228644db8e4504e62c7a166c1a9169a2ca44db858b02ea181439686b514fa06a45a68b470a56313c0ea8861054a033c5988df1143106a60d48ddd163d06a61948b470c722cc41c684b7091203746dc83030c31066e663860f19ad05d65a3849d143236e459841298bfa04a45a48adb0a56161c0a3cbad189d04a65a38b4d0b062b6c2a88b4b175a3b3a08dc8ed0de637ac14d40c1843a09f2023c0471a8613b431d8d2b018206a40a3855509b2175c08d8797033503062768d2b018221f431d85f50252242474185d7074104a62768d430c7604a416685d709aa1554303851f11ea05d418f86351e6a1022303c1031a550b366958103059917d62768d2b0c76242c67f8f891f090ba624084890bbe11c417487a28afb0e1c75944fb870e13ea2b1c66b1d11156e79d816c8a9718f480444fb8b1e3cda09ac58d0269134e33181e0899f42bc78244c19096133c277865d0b323d0c26044cf8c7e17c42918515121113062788515109615042608e2302160c0c01a8d8b0a4a2d6c03e845e898317c48a780c7210112fe64180a1199911fe02f816d145e3aec5aa4421a15a1522061c29101850f6e297854c86973a6c773842086330b4c1a5431198f233d2172c311200d0b6e0128674856f0b9430c4259a0ee230a05bcdd7071a439420240a38c7a16cc18c80b70bee028a0f9ce3f004d0586296910d03b607747d583fd004504f62ac838d0962037c83b8db900e3186c0388c89221104462f3838d1d66024464e844307de3972075c1ed194d028e2958f55097e350432688651f4a2b24207400985fa002441940798602))) (q (q (ReplayFast.packedGroup 6 0x8b6097811d01961ad419485fd0542033c1e7802a83f3177c14382a1019e3474891866e825f047439b86df0d6a050c024822303f211e438d814305f20b9c08e81ef04460754152829f019e0a1c43388c91cd20c14197818b1f1a04ba0fcc1430d6a22e40f7c03303aa0a9414f80cf050e19e40acc16119b9050e0a1872d0d92056448381430e5a1a1c08e87eb05f23c2c47d8f650efa035445f41e985223cbc07e82f50c2e196c89741d18a5617e404b85bf03f217143e4858f226905160e880ca823b032c08e814503a317a40a5c5e7106d0516065814b1ab618043d885850afa0b4208ec0cb0752052c0a2811d1b7a18042f2861c823b0ea408e41cf9082374c40a416f902a184c431414b828a052c722816e834319e442a416f82de1faa0bfc1d5056505be06587e50f8214b4627872d0d6a07546e987bc82b7028c767414b829605120acc16d0c2621a20a5c14b1c8a1ef20a5c72d0d92184c3938e450f8905163e5814b0e5a1b240a288c31656223a0a8c5131f2d052e0658145075218042f38878828b1ffc3e5882f0196017c0248887028a068436588c30eba21d20a2c0cb009a013c15180d510a2054401341438196043408ec2090c09032e0658623023a1f2a065c11d0f0e050c08e80cb0fc23d9434586dd0ae9032e0a5863f023a032c3118049009a12f43c3827f04e617c402387e5098e194c3eb8461026a3cac6b787cf0c3a0e746d3414381961d6408ec14b019601440ac8639023a050c3b987770ebe1dbc70587010d9e184c7bc87628287052c08e863902b2188c0a1814511be21fc7b2818f0d121a143458e651d721b74309885f0dca20ec7eb832f019e0c1425b8c1f20be41ac7198698828b188c08e814b0c7201440a2888310f2382c38086cf1ef2230a0a2c62302b204740a581430c7201340288145119611a426587010d9e184c7bc8174828b01340288f65031e1a143458e6f0dba0e8c2644143809a0144025880b0ffe147c403818f08d21be208ec14b0c7217c40ac80cb00920134028804b095e3de426384dd028a1c0426487731016217c309888d0d9a033c3458143031604720a2c14b0c723de40ac80cb0c46013434686cf118605143098ad510961fd20a2c04d00961d8c0a181450316033c08e415982b205bc0a586391ef21fe20acc14b039e05fc026804b02b2056c35d415982b23f5a0e7c14b0c7205bc7bc8915105105fe0b7814b01961d8c31c8f7882df032c0b7875f111a033c2af814a82df052c0b780470a3e0564446416f82de01340258f6509221a1475c8613029618e448a87f482df052c0658623009a012c3b387ff0c261b340adc68b028a0566067855e82a3075437a414b8fde24640a581510d0a3ae4411886f05ce23120a8c14b0c4622540658781009a012c0a28f65019e34ac47f414b81961e043118895009a012c477814b02863d9447f818b028a033c31d811c8297013402886851cde227208ec3450962429486b8a751c42148c32d8d268197032c3f780cb118a032c06a890c8197188c0ad8e530e9217c431c80cb02960474707814f0b4a07a20a7c04d009e31aa08ec14b01961d2431c85f1009a013c0a7811d0cae05640a882cf1b350566027804d1b3a1d142d0815707c636246cc832b0f950546046874521e240d430c840d02b2121a08ec04d009e052c3a480cb029e1d1408e89031b4618b46d281871c8217c402484f702a20dbc032809904c2170c6cc415186da013402785e102a20ac46cd4151809e01346d2903d2266364c373861d02de155c6cf411d81961d240a5814f0c5a013c0268da50b52013402785330a7618740b78d9f0aae04746c9414f9c8218e42f881e90b4a195c0c384cd1005052e06586390be21d240a581e90b4a383c32b8d291005052e06581510c7217c430c814f0296134446c880882a318e40a886188197032c0e7817f219241920e7c0cb0e9218e42f8804d00a2013c6d081e904ce08b4028804d009e36843a480cb1cc2070c6c881d1039e19346cb86390be207a40f7862d104236cc0ab83e31b1a36a41028dab06d636c427e87aa86d7187431c85f1009a01441b5860f1b5e154c6da40cb8e9207bc31c85f1009a01440278657019636846d6864d03d22e042d18d970386055c1f18d911b1a36a4102832b0f31032e60f80cb20c907be31c85f100a2012c0278d4f1a4e07a40f78c1f0cae032c2d1915683df18e42f8804b00a2013c6a781e91a4e398440181cf1a52355c6b18d5306d607bc6aa827f1a6e124c6a88edb0f492366025804f059e3532463c86704460a64178832106f9230e42886130ffd22a656a87f482b723ac31f815a913b227426548238c26208a44ec46911b9223644686128c47377472287ee888f088c22386230b55145e2ed847308de11c4409817d02d6008a1a1c5170686382a387ce0d11422e14387434382260fbc6134233860208cc5cf8342824f049c47b488b9eca1d7a253c4a70a3d21f64af8b67031e2f1243bc81303c92196633873b040a2c4c73388d690c32f1c541424d9dd6093242dc2a502d9204e010853b1025213e02b88009027088440048119cbe07922b9c0590ae520062d48dfb0b591e9e14f851e825313b476181288a0332bc2808c7a8de7231c0a44663980e2f4406a8a668c930f9c58045898b123c92184c201012e0c222cac5f106d5) (ReplayFast.packedGroup 6 0x18e42f891531daa3a446b382d7068a1e340ec41b19a12183c686406b84e6266a028c83105c9010e0e7820f1c8a01ac02180511706009c17c833103ba076c670405180860be472280d500a21d54198858b00be17e418e8f2f02ff3f1406140518086227c2c58b98808739140d8805102fe227c0218b2680a306c40288b83004e075410d819b045a1af439b8d5b0c0608444f0422d9ba613a20cdc69f0e5a1ad47618b2e82ff066c2be817f223a1d542c784968337043402e86050e5a1ad40cd85cd223a0a7c0ea8ed884372b7c88e419b859a086a0bfc6010e5a1ad40f98f7f03aa0a941c380cf090901460cd81b1223234e40bf805103aa446410d8f7f04f5086e08686010e5a1ad47618b4280a318ec0f98051004e17742ea852f0e32416460d417f964e17d414585871ab609d439680cf0d6a05fc14f41098c76017c2fc890b063a0a446248fe5018638542b682b480d7073c1078e4502e601ac69c8bb911ce0552035c1731c8a06c45b88bb917aa042417c8beb11ce44f4250872d0e6a1cdc35a87030dbe08b44298b07063a2cac797829118921bcc10d806a845b2fac4b4818f0de104265f58b4117aa128408480cf12ce2ee2108c4a113b5013e189804f0619083e0cd8b9b039e083c1088bf703b607745df84b50a49084603f8bf680f301e432a882c841f066c5fd406ba0e2048c03541cf8336296c0e78a3114aa083c0ca8989147a1d5452b8ee50e66296435081f303aa0842107c3a9021a15ec7598a5707063c7a0e7c1b1033628c452a8a5b039e083c08685870af6028c4f2420f941a3c3c33281d5019e259c01341cf8e4e296c50b8451039e12645e041cfa2321a7c39686b51d86075401381f300a220f438c41b183362a6455281b11586266c0e7905d126d073e5448273039e13645e9863b1ab61cdc36f833303163c020e7c18f20621b643978ee5157a1d5455f41b18c7a390c4fd41a188a2356416581b106a2126427b419b833605cc5c1889f071a28c47a78513096e12020cdc19b20aa2af20cdc4b3205e415431c88e713c62dc452a8bb904e6387c81f861912d2033c17c8b4102aa392c3924195a076288a0c4c19b19a5060601383911122313a0b7ccb90801053e3ca827e829715241bc859c828b44446b2414397f625f45aa90e917d104be2798f190c69047628f8be70f4d032e74d8f5d062101d60f68a1280a31ac4013404f86260bfc31e813f04461474451806305e2060479a404d9d661c540b6404b9e6a18a40c44049a20e104200fc0490196007c396804b0d3e179c4674049809a050c065801f0e5a012c34f85e50c3a14cc2f180491eaa450c110804f0b1e0cdc3aa842111321edc73f404f8196007c396804b0d3e1abc0a180cb003e1cb408e804b0d3e179430e85b30bce1b5c02784e3060a3a043d2404f8196012c00f872d07521814252869f0bce232a026c0cb003e1cb4025812f0d3d012e00f872d0286032c025804d0bd218042bc857b0c3a14cc0278f910842181a027c0cb009a007c39685e90c0215ec30e804b028609dc3f2404d8f1e032c00f872d1dca1874025814304ee32cc3e0404b803e1cb4065804b105217a46ad87928097007c39686c10286032c08e804b0bd2228430081eb0af22a442bd861c8097007c39680cb0096052c300404b8fea013c02686f503aa032c7c88840803f01d40a180511656050c02581d500ea014465b8033003e032c2fe8049029e05044e18069028a204c3008603093a09dc1c28348829f01b40a140518d9204740268051029e22a43fc414f80a2012c0ea801f0d92032c30988290bd218047c8816e80a3007c36480cb0d3e179c403861310b1012e00f80cb0096050c03a86b5029e01443fa81ef039d014635a8051028601d400f80cb0bd2374c3008579102a14b40b090cd02f901460ca8051029e01d435a814300921d740e7419580a2053c0a180750d6a0a8c0e7414f80ea2cac0a14051803e032c025c04b0d921ad408e804d00a22b5430987f48097012c34f407580ea1f92097c5e70fad01d60a180cb0a5a313c0ea801f0d6a032c3de8dd3053e1b8c3e040518ff2374c414404b8d921ad4026804f0b9a0b7414f87f8803f012c028801f0df61a1c0a1811d0652032c69c84ed1116270c403834310150146025801f0d92050c08e80cb0092013402787f915aa0b743fa82870bf205bc2968c4f0d2a17840ed861480971ef400fc6c90c26007c3e2804b003e1b240a1805103aa05bc1c690fa80a31b2430986b5054a033c0d0816e8097007c364861310a9007e09787d1025e007c025838d03c1012e35a801f03aa0a94067829f0ba204bc47b87db0df6013402884ca803f050c35a801f071e43ec607807507f21bec02540758d6a0e3c60786fb082e00bc47b804b809a014426588e4803f012435a81f90286012c010801f08e241dc0ca83f70a720dec1b8833b082215ac1ec83b2809704bc116804b079e1f92025c04b0092050c11487a280970a242e780cb02860124025814f00ea1d1405e83350046313c130414f828601240268051009e36842d680bd066901d60a18049081a43ec4208075004602f40a7404b8512173c02483cf0096083c20687bb04c301d4420420f80a2013c6e4829d1ad5012e025804f1a920a74605407581960ea40a18049003a1a8c29d820f12b607ac30e85b100e9)) (q (ReplayFast.packedGroup 6 0x1b42002ce4510ae05dc2fe8349009232b4300872d0d6a00144ff8c77019e1dc2002c9ff02ee05cc2c08049011e05cc0bb80cb0c7a1dec5408a5d19fa3dbc00240cb950229743bd8177067a023c02481730242032c00289fe819718f41898dff200e041c6904005995a17fc39586bf0e5a1bec35a80cb034e31dc014829d14c2286c63e8e550cbe0dcc507892d131a295452f80d1037a07b40eb8449079a0e640024121809205dc656877b067a17fc39a87030886142c28184dd0c7a048431a850503c232344c64121811e01240bb8cad067a062c2a585ff0e5a1b2435a8173060a048450d81391259012611981f100920c5c22882cb0421012622881770ef622ec142800f04f20d9c7588049082509e613c8172850b05cc3bd817708a20ebc13cc2cb15d907c6119808f03e108ce18b82c102ee18f42fc8e511216130c2fe830f0f1a3cf45e641779c8a05dc189877b0ae229820bbc63d0bee18c42d98e4314c104865398abd1272147c53f84a5051e045458b85fe81df0234203408f9c8a023a065c14103aa0c42047c0cb055a023c26e8857008e22ec0778121019e259c0bb41a79d8632ec56e41779a2205cc3628a5c81df0ab442b80cb11760fd42fc831709863f6c2378ab301de0b2c46687a32246008c0bb853c81df11bc2fc88350b760f4487e80ef052a0b22090cd11024231dc35e87370c02180c086849d11010486688851f0d8a05b40b983810299023e42b863d050a0c6c0908081011e032c142831b06f6048445d81a701021f0c17f827900c60934119412186f61f0c31e87570efe18d42eb81211e690dee1fd8f7322890c6e065863d050a215c1bd86330636023c0a08e451d690dee72282850196175c40d82cc86232aa465d8af2850b39140658a60846b0404241412f862227da096c0650b39040e0b68cbb1421032e7ed846f0bfa18f445a8d3d1c3a215c096854511ee3dac082810301ae0a14065831b062e43ac7c2862b0da9032e2a288f71c8a11bc023863d025e0d3c8098eab046a42ec2ce8e71019504b672284950c7a34f470e837b08de3a6c7ae80cb025a35fa1bdc63d1a7a387424a88b51c8a398c023845b03aa11bc05186251c223d3477383650bf20634313819d06f61274302872d0d6a27dc6e98ec315ad0dee201835914650de63c8851e86eb43c43174337866e264a1b8cbb1156e0dc435e873717c2293446a8f4f0a2635cc24e83750af2181425b891686eb12545f04371949a2f8433c80cf054a0db60ea881c86ab121c85c83e4819b03346268c4e855f075415743518a5a3dd4696827c866f35b4534430d94da07b455b42e586fe0f6a15ec0351e9909862388e3483d3098440f41d188423b9a032c0650a5617ec14885e103a241f40d6851283a301942958c4f05ca2b7c032852b0bf60a442f088ed189e0c740e881e91dd23d9c85d85b5057a16cc438905b06e90b9629585fb05221784172831d03a23d9c0f441ad83b63862032c1ad0a560b8c39686b5189e0754032830d054a033c19b83550ab10cde171872d0d6a0cda186c1ad05c61cb435a852b189e0754761830d1efe21aa186c52b189e076c0ea81ad05c61cb435a835080cb14ac62781d5035a0b8c39686b500ca076c06a836d1efe145c186436d80ca03542958c4f035a0b8c39686b503aa0dae7618b3486a3144c186c52b0bf62b4c18685e080cb0d541a890e500c90d5656f852b189e17ec2db8e3b1859019656f81ad05c61cb435a852b189e07542fd8351071a3a6c64b8f5d061a3f2c011851903ee0e342fd8c971d36186c032852b1bae121c77d8e5d0aca3a7c2198d8108c50d460d682e30e5a1ad42958c4f066f0754188cec314290c362ef82870fe2121a0d6cadf061a14ac62785fb05c61cd438183110a3e06b47e189f703b6140c26e816d11823b1c43885131cb10c462fd82bd02d90c36872830d0c7620cc11e430d8a56313c2fd851f061a0bc64fc811105e10c36872852b189e08ec0b642f1992e27ea172c5b30a560a4418e86411f2d0b8e34f83a90c0a08242f385cd0bc60b9431d82f11b7a0854182831d057a2dac59e89dd0c323a0432a8ec8857b08541a98533008e3d5415e8f0b05c63b2a15ec5b3108e143c15e8e7e85e30ea4302869f1d1a0d5424e85e50bce29343a18d7317610b9634f83a90c0a08242f285e705ca3a341aa87fd03e6293411d8bb085cb0ea43028209093a17f46de85b31fda0b941788e71119a088401542f1915a1a7a172c3a90c0a08242d988471eaa3fb424e869f0bce1a6c27d81c3007638ec4668ad315cd0b5e0ee8697004d0b360f0814083e33bc45e0401f803e07c2002c01f00090ace00f8ea28563007c753407b803e01ea133c4ef01c909860828c36845b3ae4737811511363da210dc51312b2120a108c74f069d083e47c88f6839f17c40bc84f10a42183c72d41938326073c4258b06839f064c02183b722a617c41538e5b0b32295442e8bf48327454c31c85f100860edc25e884b1cb604d456c8717039e064c1078195042226240218e2914ad08468a9820f10962832107c84b097a083c6dc8af0841f12f41078db916c1083e31c884b097a04d438b8043041e08446dc8bba84230e740ec420f9b7227420ecc1ed04e6373a0c9c04313b62da457c8bd704e607b452488fd1ba2373c5ec8b390776064c2a28dcc839f) (ReplayFast.packedGroup 6 0x10c17187350e061124285818f12d9092602182e30e6a1c0c1158a2314a63bdc495423d80ca234a119d0630ae508ae6ee821d800a391452d42158b0a15f401d4211842201b45b14211854e01b45b5895100be17a4546821116ee128489e86ad0e5a1cd406786fb0e06259c374803b16e211bc40d84dd0d890846153806d1112014402f412f8a7600741148297025e442c66741f18a760074006906312b60c0a028c4b1119a14ec00e800d0c76194c41988931e6a014404c406d842215442fe8597042208540f8855100da08741c084b520ee1cfa10ecab50aa200ec1d9839d094637cc6fe810709622b3c6df406d8bd20a9c02f8211042a07c4300872d0d923c3c33281d5043a258c6dd8b3d00da292a10ec215042207c433280cf12ce08542fe82a7042207c433280cf1a3a154401d83b1073a0b4c6f942158282075410881f11e1e2aa2108c2110af20a9c02f878511d10846153805f0bd2180439686c904223c3c33281d5028208544ba8dbb169e01b452f4215854e017c78781d50282199406785fd0bee259c2cf879a842317a415386010e6e1b7c02f8211159a0cb41998305042a2b3a108c273133d07c62a888e8825711bc0f88291014e0dbc095862108da370a0f8c8bd1e9e076429787a283b30be414885f917be3cba0ebc59d1bad067621e8f1682e705c4246841e828f087485782488077067401d4079819e01e201dc14702e617c401d845d0bde0f548aa858d0ade2e7201dc03b028e05cc25b8a371b722e220e8c4b71b7100ee01d819da27e051a0c2c813043500ee0b981d1007606146dc8b5702e600ec0c28db905a209cc57488fd03ae05cc01d82d1030a36e40ce8ae883af051c0b986390be215440ac830517162c8c0878314830b12dc0a3403b83a2287450381d1028e154416887170f3a09fc80d81ed194e183c6e889f502b20c140c28d7500762b6424781d8830b307c07b876d030a3a1486b906a833b05cc13988fd14f206740b641d19bba051a0d5c0d5004e07740ed81a70a5e1aaa0adcf0f06c219920a3c147147205cc0a3815b03562bbc171872d0d6a2e2c33c80cf06da216a0d5c16d021a3c3c3328d7d1715051e0a3817282ef03742204147835614b40a3815b00ca16740bb41ab82b6051c2968f7f034f0b5c2fc8c4f00ca076c2ce8615219a20aa0bbcdd71459051e29681471536375c5744147828e0b440ad8cb30e6e1b7c5c285870a5a313c0ea8f0f13ea067453c41478bea056c0bb852d0b0e069c0a38a84834f00140ad419d9efe162c54a4177800a2b820adcaa102b605dc4ab40b78b3a02da0adc15b02e62eac296819d1746011c5cd803b08d208b43598ec31aee2e320cec173175614b40ad82d5026e22bc51d819d171a1a5c12a419d833a2d7451d818f02e6056c5cd90dd019e19e45c6415b965a056c51d419d9c8a28ea0bbc44502e5056e45781731756162c5c641598bda3a0473e8e74829f00142fe8b2b0055051650089f303da25fa09cc52d0bfa3b3c2ce81d0826738ec72b405780ae01642d6412f852e457208fc08f000a17f415182770b2e23a408ec2d319cd018e17d805300c601a44638123023e0df2081c06f088103fe171872d0d6a009c0ea812e81c71bec4998a7b154643a455240cb86d605b2059c3530c7625ec4858047047a113c0338f591d59029e2c58158811f001402f408d9c020b42028c22516a1012e31e8e4314c500167228005011a20740288005011a0ab40258559057a11ec0384051800a023402585fd1efe028c02884c30b76234c7df83e10bbe190c15e848680a3029c89883130096023c31e80510fc5029e002815b000a14b4051808d0272012c0ea85fd1bae16744078967019e171c7e3811d054a0bc2046c04b000a023c31e8027014e02cc522852d1a4a122c0468e3d04562e9a059c00500ca0c5c22880a7004e012c047863d01661ed4204834a8167130c18b808904da3a6c5d085df1cbe1a42053c63d009644c40538149021e0c4c7d9808f01c6391c14040a7800a009c025863d062618c47d9906f05ee023c2fe86750cc21bbc0e285df0532028c0f38f371d361ebc2ce404b800a18f42ec80a7004e012c17b83130cc202cc37f800b0289012e02585f90bae06ac065800d001e21b2065c005014e009c2ea808f01963a6c773880081673b9c81240a7809600142fb85d50bfa029c2a385c70b39029e1c68004809700142fb80cb1d9e023c08187651d362e9c2eb8d73000a17dc0658ecf0206023c3b2818d0c52175474d8ba70272029c0258f531a4a0fcc2eb80ff029e04140999115016504ce163849481ff0d3c05880a90832151467340a7800a17dc0658ecf0096023c0818765031a3d4c74d8ba70b763dfc05387532175012e00285f70196023c76781030eca06340ce80cb000a023c08185f71d9e1d940c68ef10102189c31482ad1eba04cc7bf834f009603fc07b851a827315e489483648207001406585f70bb218f417b83130cc23b3c7ae86ff0289032e2fc82090baa00146288102801318cc21f8630800b0ab400280cb0272171c18b808f17820b2c00482628273032c171872d10ae03460a081d50d6a2aa47618b3281973914166863d011e001442b80cb01a23c346568e450bfa238c4b38601019e1cb465189fe82433c3c57940d1800a171c26981408197391453040498866)))) (q (q (q (ReplayFast.packedGroup 6 0x17c2fe845b023215142a1803b1222058a045c5fd0a8a0dfc556808b02c70b4c5764161807a017c03d845b023201342a2837f0a8600ec1ac8911024e22647884127875a15ac21a884680f700f408c804d0a8a0dfc2a181610bfa00ec258800500be058c275858505a60eb403d8df4809b058408c81d5007a049c85284b1019e12047b585db08e2058c104804c82c73dfc40081c316b5058608c803d072600d4852812788b6001401e85fd0076017c1698f37186e046e76e8dec823300f40138e2b1bca153a03dc03b093a058201ec005007a2dac002803d15ca17a401d807b16ee129430187330dda084402f80dd18c200cc09388f706e6046477f8b78823314cc41a85f7023501ee002803d15ca08443948005007a2b940b18210807b001402f803b007a29cc421807b0c762bf425183470e5a1ad45078e1f1ef232440ea8051028101ee01e8a730076283c58684a500f6047c2c28add05d62bca03dcb0d04c6250a01ec005007608442f48137030a064c1838a810c0623cc6a28c2f0e5a1cac39b803d02ce1b2435f86df0ec2228419680b904a606ec10b80a10d4e1aa475e8ea90d060464074807b073609020c9c185000a084401d8a8101ba17a430187370dbe1cb435a82110326286c53f88531665064e08f812714ba292c0198585110906160028705042105866738ce30786337a0aec2e702c104f61b18f0280870dfc1c986908067010c1db813d00660574729803301ba04f425b804514a9057609e80331e860e343a48a3c827b064c09e8033030a0354013821d06020cc40ae805f00860edc0d385430809064e0ae8bf4830b29640aec13d02ba06140c989a7133609240214193827a06140ae821d032a2b8c659872d0d6a087409e803314460354151802703aa064a0cac13d0b0e06140ae8033030207540ca85e91e1e44944fd81eb03da03542878abe832b00cc50680d515e106160ae821d13c600ac583813d19661cdc36f872b0d7e1cb436485e9043a2dc40c28b41086e1c3a0c2c033023e04f20aec033043a057409e82e30e6e1b7c39686b5030a2dc44f18abd04e60cb41828ba516823b0c0ea807917710616019815d054606120c9c21d15123b0c58e418580660354552813d004e0754171872d0d6a0a7c2e6819a82bb04f417187370dbe1cb435a821d032a00ac511898920620cb41828a3d030a00cc0c589fb1efe0a7c7618287142e0bec176822911a205740ef8396830b075411e413d827a2efa0acc729029104f609e8bf680f301e4161413d8066035452d4117804208a45d3406b89620612019c06b022e23c40198bfb00a22efa08bc033022e04f40ac90e51e9e144c4b94159827a05040ed8033116612c410d413d947a00cc115813d06063c2a09ec03304560e3487285fd096204f424a88cd097641dc29682290b5e167401d80650631045e4738033177201445fa406b832600ca02ecf910d3631b41e7403380ba00cc115806b163a08ac021811716ea2dc451181d116c1045e1158a89094a16143ad8b711446033c33c8b6080d7017408b89371562010c224849f00d6139a08bc03300ba045c4a4828b008605644b784a50b0a1d6c3a580cf03aa05041e7896882b300cc02e811700ba010c224892504e625a4019894902b245544b64159924a18e42f883b70eea08ac4b588fd12820b3c4b08e51073a377c3e68dee822f063c021844904aa045c0ac84e70a1609cc38586b5136a278c4c48ec5019e19e44e841598892127424f865d0af2276c0c7857504e61b6c36e86510e06172c8288506822f2fdc5a28a5b177e1de40c7872504e6279a02ecbeb0a3e08ac019817516de0174582804314a60edc89f88e117e2069c2968bee80bb0c1c021824917e2278413981591e3a0abc5f6403380662fac4708a53176e1d745f740338456045c01986391ef2288a019c11700860edc0d6805d04f215440198599203500ce0d6805d022e0a040c7820d0d6a374c0ea8033103a2ef2019c1ad00ba045c140818f041a1ad46e981d521f600cc1c68a3c8503203455e816d154a162c4fd427984f22af455f915502d909e60c7820d0d6a374c0ea827917f22fcc019881d148509e64268bf504ee2952106c6d70e160cbc1828043183e11243e3405d835a01741158a6f15c62c144d385750dae1ad45848281160d045e0d6805d045609e408b820d14de2b8c58285750dae2c1c35a828183de2832106c117035a0a041158211050a083428f428599661cdc36f822b050a15d454442858b0e08ac0ad8210850309e408b822b035a2dd45618bf10aea1b5c52d86b503de2fda13cc22b00ba017c5fd4117835a0174115811715122dd45718211042b08540ad41178086045c5828b0b04c7063c12ac449094a119208bc0430456045c12a821117ed045e561851f0bd21614300818f0892045a12ac04313ce09262c2815a835b01741158937128206b44b78211124a08362c3815a835b01744a0892512da24dc115894f0c7225a48aa896b02b224ac18282f9041905460d6815080bb0174124913f17e1092602e8249063a09540c7826317f62e9452d4263808611242fc831d052208ac32b8c1f09ba141c38986df066606546248d7b018615542b483a084ab0c744b68ba51255092618e822b16e62e94511405d84560924595825500ba2dca12ac24916562fba02ec22b00ba) (ReplayFast.packedGroup 6 0xc257865d0c7e01cc31680a1026a11840ed81dd0a8a186411c80ad1e523dfc288845722361202056c4330b82020c292845e814301cc01684f1095e19740018d61014216642d988a508ae2f22050c073000600b46b088a708a616ec5e44073895e01cc045c63f0a4501ce257802d0866000c31f81790a2a02bc33b88491ac204d406c402d805a12bc001865d00721c44035819d1c1d01ae31f8588807318fc09a846115b100b600184af0cba40bc2f8801f007215146b0871103ca38f40e38645005a0edc000819f0b3100b6257801f007600b40018039095e19742a281e5038e022a016c4af003e000c01c865d0a8a00b201fc3d3187900b6001804710ee2f2200fc81f07ce00ea001c4af0006007c05880ad0c89007e00187dd095e40bc14140038be2126c0018247003e00a425784c68053011c2788266803f007c31f84af005204d4817884b10ba2f22014c84b0052116400f84af0cba40bc041849b008e18fc2cc8f7900d60e92014c00304ad007e001845704ad002e04c865920c1000e257863f1c3e126c02385f1109213c4277801f010640bc31f8029000600ec00581551eb5002e31f87210cba164c425802d02a6002a016c63f0e42114c6c2400b89de13c432e8723205e011c2f8863f00e6002c007914f182e1924272910080530be4501401f8c8e0264055864480070edc425849b109213bc27887230cba40bc02385f10c7e04c479187f7003e3fa453a852710ca1cec6338101035e03ec32380e5049e000c1e5802d007e0efc0148c40807f00b41df81b9197d00b62e48d06800706dc01f8579188600a40d88d131a2e317c63a835d0846112c001401f9096126c2f883b7109213bc3fb865d205e3c8c31f8047026213c439184f9103e12e427281910156039404c812d214a03dc0168c75190e33040b281bb19a602840938ceb04de0d0400f8d08805b093c0978c4b005a0eec67c8c8118de316421180a10172123c158402d989604bc127803f097e320c65e8c711a0a325462d8cf7024e06ec05c835b19da00b4159826f084e0d02097ce99199904b625c8b1311ae3a841dd8796824f05a40cb41199c1e13bc56c85671e22103c240410f96d62db45af852d10f6288411d8eca816f04b424a4091809a019405b405f802202da02bc0470065004602f84b3205e357423885df0bb6175c233903f019e15fc019905500220e0408786391d2e16547c989eb0e2e0f9c221844d00ae193c08c861901223de44a681d51baa0fbc09384dd183e0c14097851f02ea3aec08a8970825f00cc26f8371025e0a9435986bf15fe27743758afc825f00cc26f8ab4824f131437e8e65094e0a945678110823318e47028c570ea21ed202bc0870112015c3e94111a24e141a048c05f096640bc6ae85db207e415400881e106063bcc44b82030d45017e4b380cf021e41740488011025e017c0888be71f6e04642be827482230044087812f20ba259c04880cf022204660028118822304bc2f5803300be049c008857d02b60444505405f825e259c067810f20ba02442f580330022147c0b0811900be1d540ff811105a6329c186899882c30014097c127140a04bc0938a62825f0e0482e896701be049c88483ef012212d424085db08ce033c08785eb006601c47658a5103aa24bc15286b31cde08b47058174824f17ac019809120ba043c4b380cf0702433c3278d8b1c8a004408c89791d7e2b4486e8b52823308446888add161a2bf453984a10ff5043e1c083390bb6022a078c30114c5024682e802e80eb44f47368342805f17ac01980110702024403a8005011e433c0178f790b1609dc22382110f3e0fbc586868f15f900be1c0801100ea023c867802f0c2e04bc327402f802201d404784b5070212042eb85df021e00bc20b861f064218c431985a50cb60bd2017c381090211cc2ed8f7b219e00bc883895b0b663612048c381095a3c84785863b222e0be432540758bd60e0404890cf096a0ba446682f705f207c42d98a63122e00440ff82d3132201d465340918bd60e0425a8967090241dc03885df1b06298a045c4ff00ae0142008c381096a259c06b848120ee037c2eb85db0bbe004402b833b011633cc20883f301223ba42d2822103921ac46c286e71b7a00aa048c0110702022c25a8e711b09022e4b380d7070212d424085db0022015c06f85d70bbe0cec7c9845501163bcc20588188117022c008896701ae037c1c084b50902176c02b85d70bbe0cec0e18b510382113422a8f3501e20c94164408b80220e0420b845512ce035c25a84810bb6015c06f85d70bbe0cec51a86b10116089411081c90d021264078802b059e0fc2045c33b16a208c40fa8d4b03423cfc3b58247059e00aa008c381096a259c06f8f930116004465c9108802312d41c08f93011612042ef85db0bae259c06f8a35012200440fb8efb2211004683b80d70f46004454e4091896a0e046c2408b81160e0425a8f9300e2301c25a901e811712d41c090cf119a41dc51a89670902177c6c18f9300e2176c2eb80cf006617f41d482e30e5a1ad404581f71df610442218453094e02440b68ec5167d022e25a907707020e9a026c03d0bfa013424a8a9b011d01c66dc807080f70e3401d8e5d1c7607a2026c00500f6116c01e8119009a15141bf85fd0076017c0b0808b02ce049c0b14167807a)) (q (ReplayFast.packedGroup 6 0x194013806d03aa01cc171872d0d6a00142fe80290251022e04782e30e5a1ad415a80ca80f301dc047406d8bfa01b40a0402780e6023c04580790302009c7158fdb0199022e148831d1c9e078c09189c703b2056203cc1d505c61cb435a878306f101d672f8f4c80e7023c171872d0d6a17f4039807500ca01dc01381d5019600a60ed82911c9e0be400d8dd9005101d60398005001e2dec047807505c61cdc36f903103163ee45e4407592ee023c17187370dbe15d40028b7a80e700142fe802b002b023c03b8a44801f003c03c8015009a01dc4c24015801e00444c2400f80f201cc007801502ba00cc03a808b002a01cc048cb2b0099005603c807305f217f4048804d0522420c00580151bb217e418e81ab0036030a048c01113ad01e64ea8073002200f40a789ec80e701e44ea8079000a26fc04880731372003c2fe8011007600f425283a905d600aa048c00f00f2249c03989b909f200144df8211031e26ac171872d0e6a1ad43818ec303aa0504008803b150230e203cc073001e01e404880a100760134171872d0e6a1ad4381805d123e001461d89ae814302440398079001e00441c3857d004e18140ea872d0e6a1c540d486b50df61c0c0198ec3123e1ba44d94091801e1294250803b011700444e74079957201e401381d500e60134171872d0d6a3b0c4d840798bfa00440484073933e265c0088077009901b60088c9e801f01b4039800f00ef00442fe80b6801f265c007814103aa01cc03682e30e5a1ad415280cf13a61e8486b84b10e862612039c9e90f66275402889ec801f01cc1808f0b001d01ce394800f93161eb44f4806d0a3e0b8c39686b501aa009c0ea81db03ba0de415280cf001d017676181d500ba009a036c00500e601b43dc807704f6013203bc06d09da08544d4407380da260410a897e80db17f44f489ab005626fc842806c80df11bc23885db109e145a035c245099e092a031c3fb1d25016e6b08f628097135401940499f0a00ca021c043155900e65e58039121e014460340398096300401c806b1d7e004401d8049093e2f92024c011007601ac224850b0e1a298c3708c0717ca20d41fc82e7122e0d240d2820e8073018c01c806300662f94017803b12f2012c6008ad116fa243c26f849f0092434c35d871314c607e402d8223180d018e019804b18022d4c03189791d7e004401d8be5093e1c240de406396a600cc0258c0115a22df4531807903aa3b0c35d870300de04dc29480dd107e3e340c5806280d7243c035861714c6301c5e581250b7216ec06e810280d703c430c40398072301a031c49d09c22f92024c703014a300201cca63121e09dc0318b2b027e245c33f8b1505a603ac4f7402d80c632da014c1d90a8641f42fc81d9063a1014061401ba0fa04ac0ec401585f20a440ed821f18c6365433e400f8a260d52005d07d05220542001c4af001e000c005802100360dfc23b400b8c7e00e41a28015005200e486f862d000640bc80f803b0cba44e413f802d001606bc43287890a22263a01cc0150052197480f800f227200b40058723205e000c31f8433009205e407d80390da1012600a8029001e407c32e85f1011613c4024914f018e031419f80168093005404584f1001e1974001901f005244e4817802d001617c431f810b00921ca41818e22809311f4219803908be3a2403e8faf0f4500e613f838d10661664452830b02f61f62014c723205e003c80f865d07be073c1db9139000609fc016800b008e17c431f85fd09f20e248a690df00220d1441c81af020201dc014915106163fcc67040158cba000c00a85930022290200ac00f203e00e438b803b1c1e13c432b802d0016197481780030be218fc394914d002a14fc1c9827f0c320c0c16f82e11a2a08c4085851510ca0c2a00ac0150073003c31f8135002e000c32b802d0be200e423e81fb0fce14d201cce0f09e2453c817810b033e4542016c00f0cba08fc1af806b1c1d003e2f8863f005a1c8401c8c170042006c0078ce0807300b4001865d0b26007c2298a40805b19748178003007600b401c8657153e32ac0768c9b007240bc001865d005a195c54f803b1956002c4259139025a01ca01cc039005a212c31f80490e3e10bc2f88e0f116e1fdc16f8e228093012401c863f0e39012601d802d0e460d3400580491096000c31f84f10142113c4c2812d0e2e04d452040a1807600b4391834d0016000c135812d131a01ce87d898e80930064752812d061500e601685151c1e21248678048805b197400f8cab0231002e32e800303c215140058039003d002e32e800303c2151474d802d1eba3f54023884909e213bc272914f00160ffc522865d00061c8c0f08541205e011c692811710961c1c880400b808e115c30d800b082900b632e800303c21514230863f026a2b6400f80ab1e161da424440038c7e000c789802d000612bc391865d008e18fc03986571c1e3b7c050871100d602b48b086190b3208e475785aa815b01cc707800301421c440238e39179212bc0398e0f00061c8c32e80a10e2201ac023802d09ca195c76f87bf082e16647ce85370f91028601680731c1e13bc32b84af0cba000c02385f10c7e151430c8f79047206340508457219e105c19280ee814301cc0168e0f0c7e3de423084af09de195c391902f08be0b3c6e54073805a) (ReplayFast.packedGroup 6 0x32a078c007090503be2188f4681db001c0254077876e01da01dc3b9007503961e0803a81c70efc01d40e1878e00ea06dc3bd00750366224803a81ab0eec01d40d1873a00ea066c49f007500ce26b80328197136c01940c787f200ca061c3fd006502ce2c887de814f3dfc11d403983b600e2052cf7f014d01e6216816e80e318e42ca4067827a07fa032c37f04c100f657a803a807314c420e402f8bee30b200dc01b02da005429680650b6601ca00dc0c7007a0194052816d00f200542c580390a5a1a5c00d8c7f00ce02cc03887010d9e2b5401785f9018501c603280a502da01e400a858b003631fc42383ef016600cc265846900e1031e72280a48037006c052806501aa0052062cc3f0901030e05f867881730f1401d40b7810e39ac8354005800a21f2059c00510c102b60028916814b001450240a1800a381a04cc005179502460028a62811f0014515408b800a421a03cc005104901de00284aa80e3001455d406b800a2bda034c005148d01960028aae80c700145da405d800a2d9a026c00517890116002895e807b00145494039800a2a0a017c00514ed00ae0028b36805300144ec401b800a24f2005c00500162dfc7228a668017001401c802900560c7414880271af6003c2fc800b02fe009c014801b005700140b68b19051200a4007897d0056300c0c78be9002a00f401984df17a200bc2ac803b019e4044191403d800a2fa4007897d180622d401d8449093e139c13989f0805718ec01480051ef2299a014c0050652246c014803d180600ac0ea8a6717a209ec64f403d800a00a4007897d031e2d54194816d17d200f4517804509ba2f442ac8011019e00ec762900f06450116002816d001e25f45aa8029007a0c142fc8637008a011e0028bd0808b156440e849500e203e43f98105057d00f6002818f05161adc1b68bd0805700145aa816d1d861acc737800f12fa011c0198115028611fc75d84dd08d500a60028c06804f00145334015800a00e2007c0050cc5001e2378032800b00542fe8005000e003c2fc8027005614b462780771d363b9c64b8800804f001c00285fd0056003c02e803d002a01dc4a28408801f001c002805d007a00542fe804d004e003c27a84090055003e01385fd000a0b4c026800700520054015852d03e615f41c381ff03aa3a6c7738ca7028a06a44004007807a001400a83010662001c02680270ab9001e01e8301002a00141988e1f00ca01e400787a90bb614e429d8ecd1022057c1ca8006801f00f41808015008a017400780db00d205ac0a380630881011601e8065002a0014180833100f2017406e8044801f005401e800506020cc40328079005217f42ce85f91c3e003c06e806b1e2a2b042ef806f058a3e32035c30100d619f46468237000d01e62fe852d034d019601e8301002a001419880110ab9017601e801500ba2cac08f405d80ba00f400285fd157200aa02ec015007a001401485fd01220134015813901f900f602e8015007a14b47bf80790bfa069c026405d802a01e401e8f7f04f600f4032801500f200a42be808b0e5a1ad40f7805c81170b8c407860080bb022c0a081d5007a0194014800f000a1a7436c808f00ba1af439b82e3101e356a047c175163615d44a3408b802200a42fe859d002a0a3401ec00f000a00f404582e30e6e1b7c0478963021e15d45ed408f802a01e404585fd0052023c008859b05c61cb40078005007a2cac39b86df01320ea401d83b315021cd438187330dda1bec0508bfd073a3432050c011007602940de80a100662de40d2814c814b00ec1178cf10892379c83d8df8814306f486981a3006502665908b470aea252a047c08b05c61cb435a801500f22cac04780648117001410880650052003c0138b110282160c045403d80f200540238099007a009c256814119ca21da04cc079002a3c2c17c863b000a0194171872d00b61ad449d8833011f05047d68b3281170754090406580ca0b8c39686b5002a01e401485fd0bf22cac0458f7f0a5a313c43981a700e60754071827b1fea0de2045c01500ca0014546881705c61cdc36f800f20622aa40288ace80cb00a401381410852075400785fd000a0b4c653833704e62aac0328a6a80f300a400a800f0bfa161c002802b1efe14b4767807303aa3d7403c815b0d3a1b6450f8a09125217e407f8575192e045c51f870703ce429203cc5fd0052001401580150a5a27dc039c01103ad01b61398a2880cb160c0f68ed71dc900a600a802900ca00f429985f70b661e140088f0722c20f741eb8f6b0a110196032802900f201b414882e30e5a00a400a8c69052a0a4c14385df1ce2450c10980731666034436486b505ba044c55480e11d8a1a945c340798bfa22ec015406d80da00a42fe8005005501ce11c8301028101b600a802900ca14cc2fd85e105c61cb4476847100de05f40684065802200a400a85fd0b3e1a4a014c0650051019e11988468053013427d8014804f00440264015804e005403980050bfa00ac1808f0b17fd009e00a807317fe00542fe80050056082402d808f0bf20434007863b008e242c0848bc9002218642cf8027012e11d427781bf0011009e02380270166242c31d8099229209b42d88029224214346904029848603d2013c08500ce115c8904015811e009c03681d500f20194045808f002a))) (q (q (ReplayFast.packedGroup 6 0x30c06b80dd08fa1ee40448d7320ee01dc0598598804f01bc02b8c410202041402c80c5002a030c06b80dd000e009c240803500ee022605389cf124603340c78dc080ef35cc12c859913da07348b0406f80ae3104080810501ce262c4e98db913d1012e07a804a80cf0374001891c80b30164031801113a90166620806700de31740348059190901be07b805680b302b4657807700b200c421d843d01f90166657806300ae022c07080590c2e01bc64c4031876a3c2401840779a2e341c1f5848f011601dc1b886f703da19c480640698202015a033cc4100c6015c6988c99012633441058d1b0186031c045806900ae072c7e28cd1015a345c0088c410572317403380890106025c0fa90571a0e007c247803702620e143a3824680cf015c62081fd05760084033409380c6015c698806b04be12a413280e10c2e01fc090824a80a30144512402f80a200ba002c093000904fe02888048197032c00240b7816e001209ec7dd0009016e028805a80db0144036413980a207c209ac05106a20012099c189000904c60288986816702cc002407180e20012060c00500a20302097d01b000904b602891008257394c0024129800a01440cf412784ba0012092c00500a23c8a091c05104fa0012090c0511e09047e0288eda823b3814002411b82f2001208cc0511da9045e38b8004822b014483d411380a238ba088cd630009043e82f8004821b419400240ff9e86001207ece0f000903be373800481db307c00240eb80a23b4a072c65d0009038674b800481b7195c00240c980a20c0a063c60d0009031631c80048187182c00240bd8be6001205cc5f1000902b62598004814f01444de40a580a22d8a051c0511261028602881b281330144141409180a20c9a047c58d0009022e2c8800480ff014413f40758c1e0012039c4b7000901be0028f570e2235840e3810507da1864304800080d70b3c0024069861238c41cf4067982e38c2032d13f0009018e82a800480bb01440874059840e346a02bd017000901563918004809b001431c85f3195602cc31786310756047201acf27009900ae74e8368800700140288003006a12dc31c81351519000e002803500aa12dc31c8135000a000c28f899f00562ad202acdb7000900d602880050006147c01a8a8f06e226840158011155500d602880050006147c31c89150e2e12dc01a810f066e01540288011150d01160228cb480ab2b6406880cd1bb500d600280030a3e063c25b865d00ae166406c805513ee0e342e98d73091200d4233800722120fbc482811080af001400890551551015600280030a3e12dc32e8ad90b3203646dc845b154603440668df6805709cc06c802a80a7038c46b40519bba0012027c0db1a0d00ee01d80e101ca33da01dcd010076343201ec01d01e500be71780090e7a3d1a00dc00520aa116a00ac0050c2217cc05c400b8006001600a801b000a2074053800a80570334273401b80360012013c05500b1006e0158015071a006c013402b80d2009c015801521ca0142015c01500220a3408d838d0056023c2ce827f153600bc2d9803d0fda416c077404d9c7603b2024c5df1cd23d44179404788e2001c30b9109071610e41ba402b80160014722801100561a4c051859e808b12d423886150f462552021c0b90a8a007a018c471090100ae00a80050c7a01cc008838d1c86176c2ea8075183100a608680071c79003e003800e8037031c423852d0b5a09a42a68117082e3e940278030801f02f401940058116026402380690a5a003c002802b014a443413b8fab052e030c06440058036003c02b8047013214b4034808b000a001c34a8045012239140ea81db00ba03fc06289df00d617e40218ecc801f006c014802b0516003c0228069008e0264045806308d208b402486b305423b0c06781d5090a1f54768402980d2011c04c8b2b04ee156c03582d300ce02b407580288093018c234800f008a011c04c801b022a08b402486b31f5a01fa007c069008e003c180802b1e160134156806f00c6137c029811300ca062c4554065808e026429680690d2a017400d828b01160194183806b01fa42e406780ff0e49019619786b70dba0754381807f01b2141a029c06901320c047858ab9009301340508052800b013402380990a5a01a40458137000e0fa4722805d000a0464015828b00ca03f403586c7060e044c19786b700921b740ea84dd0e0601fc050850680cb001c29683e900424334061806519c2046a08cc52d014a0464886400980123d1a08ec1871e8d032e3a08c8501c6320a019c03301950466061866e822f031c20840bd817a44dc7a58f88821b007414b81c5038639a44134109983a038c610410398e2038c63940fd8bf220aa048c2e5083a01fc7688357153500ce81a803280b301640654061804608a45a885ad00bf10e41554053819a4052027c04f001e0bec785814900a639c42fb91430b66017c27d813280bf003c0484053801e005402f8068809f003c17d8f0b01fa089c8418727029208a479881230bf20a4419d9071009e1fb426884c0809f16e479a806102ed00b60298d3e801f003c0058277005a2cac47185971ac2013c08e40c58a260312007c2a3001d03fe02e827300510326215814a8097012c06580c90e99024e31c8c1f20be1ed40498f4681f302ec08540f5856e) (ReplayFast.packedGroup 6 0x418c0da804f00ca177c01580c50016036c072811b005e01c408b83df05aa0c7c69d82f9009203ac7898137004a0274014803f00a602d401d8739182a155c60e403b998a0b6c614402986e200ec2e18d231a1e123c632402599b233344228ca480130194015850506ee3dc403480f10022017c1c4848308e6175c1c3800d00b6008c0da804f0bb6031400580e5023600bc00483df00a20b5418f8d3b05f2443410f862d0052055c2e08137083600946228c2519aa0b6c6614025808200946058c41186a30ac619809f02e20942012c053016a0154339867b0cda1b4c0698025184205cc611405582e202d417782fd01d1014e6298c5505b63032028c66900ad013e07d8056809b030c02b404780ea015a01dcd171dc2341a015c057005601d40808129090500ae02b810701c9009e23180128013002c0628008801b01fc006812f0af200ec0138047005600ca023c00b001a04bc3988047103a28fa023c00d00162972015c00b00a1009e01d812f00e600ac2b080271e4e03f2013c12f007601cc015808f1c761584240848908e6037c013403b801a002c0318a5c801b011c00680631481000e0018932801b011c27c807308b6036400780cf01e212242418471007601f40408085001a3d1c1d6861500a60e4c26f8a4a8077015c03980d909f2116c00780cf007601ac02680bb0142042a026c05701b213e422d800f019e01cc035804d0236042a026c45b001e033c24184730bae012a023c03d00220364039803b09f2011c24480cf1de62f740074047807a004406c84f9009a033c0078e2d008e118a026c057002201cc1c6801700d6120c2eb812f00961664094810a807b0044039803c8097031404d403b89f2015c0398f7d000e175c06e806b018a04bc01d812b005d00ee02b80c500d606640c1812c802b015c00f807500760052004c00901d9011e21980fc807b01f400688cc805b044c04a811c803304f404c400d807a013c114800d0032007419a804701ca15e4010866f010a00b41d7804d0102012c2d685b107de02e4062800b00aa17847bc8467000e01847a38cff01e6166409685d3071a01ec0ea84430066020c098806d131603343f4406d80da034468540838112020a019cccb006604ca044c11f09be0142041c0cf00ce0a9435c86510b96262c26f8130809f03940168599007a00b404280810172002c08e90331f5d012e00e8019001a0cd411485a8808f00f403f80c51ef100f607280650102013402380c50016013c22d803d0096042a027c08100aa0074026804f008e0214010802d075e007c2a2808304020134067800f00ee01e41c6805d801602043c580dd12a601740548013011901e606780d9001d012e7a7861901ba0322023c599005b00b40fb800d004200643488127008e002c22d804b005a07dc010808500320074006825b01de011c31680bd0d22178405580850042001c20b81110715012e00c801d001a096c05e8021005a1a442f0804d08fa236a023c02d03ee003401080190d22007412d80bd009a02141d6801f0bc211f446d8126805b021401083ad005a0134040804708fa03e2023c02d017a020400f80b10156011c126861705f2001c005802e808f007c055802d0bbe039405e80850106006400680c50016116c0258fdf0c32105c36180470b4a04e2027c0f30259012e04781e100320074006825b024a048c41081d2805b006400680211d6e19bc062802d0c320434064403381aa3332016c055009a039400e808101e604b400580c5017a008400680191d6e19bc017804f010610948b08e3d1f82023c09f802d1f1e012c019848100f2103403b805d12ed01de2bc80ca80bb0174611813b18e90176084813b0205016600180a2805b02140408083005a3d02029cd191a16038c68f404d815e0154026804f003e08d423e8128809f0214879404d80aa01ac02640138026014c589404d815e021401083af003e03942cc854500aa045c080800b018a02e4042808101e2120c30c802f1e8e3fcc17080ec804f199c2d38a60802b33ec0278d1a801f015c62081011f023104026803700ee015c02c8105018a0054061802701ee01ac007808f08fa005c06e806f0c3229747bc808f0af2129c0ba80c9024a19ac35c86b500b602cc32886d704b601743e4400f9882013401b80770a3e015c02c8105018a00540618579004e03dc0358089022e166429f85450126029c23e807b06fe18642f0828701160a840ba80c9001e1ae435a81350ca21b5c02ec5b100ba05ec13885ca80bb01745c28afa814f186470f82fb00fe129c0ba817b0d6a017457d86d71709024e02c80571882041406280150b320134061806b002a14fc05f8545006e037423e807b06fe18642f0808b01920a6c0178fc101020464827408b8cde0b7c05b4089809a016474e404d80ae01646208105018a013400a407780ee016402b8c41020a031400a804d00ae030c620847d00de3264620847d00b2033402e80570186009c080806b011232146688205065632bc70b8cee8113310423e8059019a017406e80570186040407b806b04e20f2462e8c850a02063c49f89351fae0aa478d407780ae31040828d1680df1514458404d803e00d6240802b08e202ca013c05900ae3104082810101ce031400a8027006a007c026802a806b01bc02b8c410202041402c80c5002a)) (q (ReplayFast.packedGroup 4 0x3c021808d00ba00640094005825e0004031800b008e00346dc801b00f2000e0008065008e0034047800b017203140788489090600bc00283930bbe021c01c82d88003005403280b9018a001c00080e1015a0044018800d003e016c0048045003a012c08580dd000500560328097012a0244087400180ca02e4039812f0b3200ac0008081010a00f405d87f7003e158c0854001825e15e403980070032000407f8489006a009401940018032003402d8065025e166401580730a6a0494003800b017219ac00b80b3009615dc08585bd00ce0004013400780ca02e4003866b005200ac010800b00e6003400b812f024a030402d804b016614d408585770002158c06e847d0b7e00f40118099002627b2003c02100ca002c05c80c500e604bc2408035000e005482d802e805300a4097400581720314032802d001600bc0c3800480531664010c0650172031407080ad0022003402d8045003a00840258c17003e002408580cf13aa019463b80a50d6a1b5c0328e8115e60c1c599401f80ca002c05c80c50902007c0038fbb005d008e53a8037009a01bc08a824709363f04011402580b209cc0334009870e0ddc1c48069090611cc032800d00b6008c00480250432087c091402586ee004403480f10906175c006838908e60e1c02d80230012) (ReplayFast.packedGroup 1 0x40628f790019000605c800b00ca005400080630fee00140978047011e000c09280cf00d200346dc801b00ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27018 : (runProg 6 (evenMask 217) (s27018,get4 s27018 0) p27018).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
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
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h4 h28 h30 h54 h56 h64 h68 h76 h84 h90 h106 h107 h110 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u42 := (R u106 Z2136 106)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u63 := (R u127 Z3211 127)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s27018 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4266 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z968 u84 84),(R (R Z5203 u22 22) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1920,(R Z5841 u50 50),Z1920,Z1920⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7846,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4442,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5336 u53 53) u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R Z6785 u4 4) u68 68),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,Z3445⟩,⟨⟨(R u76 Z584 76),(R Z4674 u50 50),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u126 Z1546 126),(R (R Z5477 u53 53) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2472,(R (R Z6861 u4 4) u68 68),Z2472,Z2472⟩,Z3741⟩,⟨⟨(R u71 Z746 71),(R (R Z5058 u22 22) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u106 Z1749 106),(R (R Z5654 u38 38) u107 107),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2674,(R Z7253 u28 28),Z2674,Z2674⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4306 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1056,(R (R Z5238 u22 22) u107 107),Z1056,Z1056⟩,⟨(R u7 Z1987 7),(R (R Z6726 u4 4) u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u127 Z3245 127)⟩,⟨⟨(R u7 Z342 7),Z4486,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5361 u90 90),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2248,(R (R Z6805 u4 4) u68 68),Z2248,Z2248⟩,Z3512⟩,⟨⟨Z629,(R Z4909 u84 84),Z629,Z629⟩,⟨(R u127 Z1595 127),(R Z5515 u50 50),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2502 u110 110),(R (R Z6879 u4 4) u68 68),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3829⟩,⟨⟨(R u76 Z795 76),(R (R Z5083 u84 84) u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1782,(R Z5689 u53 53),Z1782,Z1782⟩,⟨Z2757,Z7337,Z2757,Z2757⟩,(R (R Z4148 u38 38) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4347 u50 50),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1116,(R (R (R Z5262 u22 22) u38 38) u50 50),Z1116,Z1116⟩,⟨Z2024,(R (R Z6743 u4 4) u68 68),Z2024,Z2024⟩,(R u126 Z3303 126)⟩,⟨⟨(R u65 Z422 65),(R (R Z4540 u38 38) u53 53),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1389,(R (R Z5393 u53 53) u90 90),Z1389,Z1389⟩,⟨Z2295,(R (R Z6825 u4 4) u68 68),Z2295,Z2295⟩,Z3574⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4958,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1641,(R Z5560 u50 50),Z1641,Z1641⟩,⟨Z2590,Z6928,Z2590,Z2590⟩,(R Z3903 u84 84)⟩,⟨⟨(R u65 Z840 65),(R (R Z5127 u38 38) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1824,(R (R Z5732 u38 38) u50 50),Z1824,Z1824⟩,⟨(R Z2874 u120 120),Z7479,(R Z2874 u120 120),(R Z2874 u120 120)⟩,(R Z4195 u22 22)⟩⟩,⟨⟨⟨Z284,Z4396,Z284,Z284⟩,⟨(R u71 Z1163 71),(R (R (R Z5299 u22 22) u50 50) u53 53),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2080 u120 120),(R (R Z6761 u4 4) u68 68),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3382⟩,⟨⟨(R u106 Z484 106),Z4624,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1475,Z5431,Z1475,Z1475⟩,⟨Z2406,(R (R (R Z6843 u4 4) u28 28) u68 68),Z2406,Z2406⟩,Z3620⟩,⟨⟨(R Z703 u110 110),(R Z5021 u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1692 65),(R Z5600 u38 38),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2645,Z7059,Z2645,Z2645⟩,Z4062⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5165 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1858,(R (R Z5802 u50 50) u107 107),Z1858,Z1858⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7693 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4227 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4282 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z977,(R (R Z5211 u22 22) u38 38),Z977,Z977⟩,⟨Z1951,(R Z5864 u53 53),Z1951,Z1951⟩,Z3104⟩,⟨⟨(R u71 Z325 71),(R Z4448 u50 50),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1239 57),(R Z5344 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R Z6790 u4 4) u68 68),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3454⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R (R Z4680 u50 50) u53 53),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1558,(R Z5484 u53 53),Z1558,Z1558⟩,⟨(R Z2479 u64 64),(R (R Z6865 u4 4) u68 68),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3758⟩,⟨⟨Z754,(R (R Z5065 u22 22) u84 84),Z754,Z754⟩,⟨(R u106 Z1753 106),(R Z5658 u38 38),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u56 Z2685 56),Z7295,(R u56 Z2685 56),(R u56 Z2685 56)⟩,(R (R Z4124 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4315,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1067,(R Z5242 u22 22),Z1067,Z1067⟩,⟨(R u7 Z1995 7),(R (R Z6730 u4 4) u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u71 Z363 71),Z4495,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1358,(R (R (R Z5367 u38 38) u50 50) u90 90),Z1358,Z1358⟩,⟨(R (R Z2265 u12 12) u42 42),(R (R Z6810 u4 4) u68 68),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,Z3522⟩,⟨⟨Z641,(R (R Z4926 u22 22) u38 38),Z641,Z641⟩,⟨Z1606,Z5525,Z1606,Z1606⟩,⟨Z2507,(R (R Z6883 u4 4) u68 68),Z2507,Z2507⟩,Z3854⟩,⟨⟨Z799,(R Z5095 u84 84),Z799,Z799⟩,⟨Z1794,(R Z5696 u50 50),Z1794,Z1794⟩,⟨(R (R Z2767 u118 118) u125 125),Z7347,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨Z194,(R Z4354 u53 53),Z194,Z194⟩,⟨(R Z1126 u118 118),(R (R Z5277 u22 22) u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u56 Z2047 56),(R (R Z6747 u4 4) u68 68),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3321⟩,⟨⟨(R u65 Z430 65),(R Z4594 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,(R (R Z5399 u53 53) u90 90),Z1393,Z1393⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6830 u4 4) u68 68),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3591⟩,⟨⟨Z680,Z4971,Z680,Z680⟩,⟨Z1649,Z5567,Z1649,Z1649⟩,⟨(R (R Z2608 u118 118) u122 122),Z6947,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3919⟩,⟨⟨(R u65 Z849 65),(R Z5133 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1832,(R (R (R Z5739 u38 38) u50 50) u53 53),Z1832,Z1832⟩,⟨(R u56 (R u54 Z2894 54) 56),Z7506,(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩,(R Z4202 u22 22)⟩⟩,⟨⟨⟨Z290,(R Z4407 u53 53),Z290,Z290⟩,⟨(R u71 Z1171 71),(R Z5314 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2095 57),(R (R Z6766 u4 4) u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3388⟩,⟨⟨(R Z515 u12 12),Z4630,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1487,(R Z5443 u38 38),Z1487,Z1487⟩,⟨(R Z2426 u63 63),(R (R (R Z6847 u4 4) u28 28) u68 68),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3651⟩,⟨⟨(R u7 Z713 7),(R Z5030 u50 50),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),(R Z5617 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2652,Z7078,Z2652,Z2652⟩,Z4074⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5172 u50 50) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1868 u68 68),(R (R Z5812 u53 53) u107 107),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u57 Z3022 57),Z7732,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4235 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4288 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z996 u4 4) u28 28),(R (R Z5218 u22 22) u53 53),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z6716 u4 4) u68 68),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R Z3118 u122 122)⟩,⟨⟨(R u71 Z329 71),(R Z4456 u53 53),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1274 121),(R (R Z5348 u53 53) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2204,(R (R (R Z6796 u4 4) u28 28) u68 68),Z2204,Z2204⟩,Z3469⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z4695 u53 53),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1582,(R Z5494 u50 50),Z1582,Z1582⟩,⟨Z2487,(R (R Z6869 u4 4) u68 68),Z2487,Z2487⟩,Z3763⟩,⟨⟨Z778,(R (R Z5071 u22 22) u84 84),Z778,Z778⟩,⟨Z1757,(R Z5675 u107 107),Z1757,Z1757⟩,⟨Z2700,Z7314,Z2700,Z2700⟩,(R Z4134 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4322,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1074,(R Z5250 u22 22),Z1074,Z1074⟩,⟨(R u71 Z2012 71),(R (R Z6735 u4 4) u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u71 Z370 71),(R (R Z4518 u38 38) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1368,(R (R Z5382 u90 90) u107 107),Z1368,Z1368⟩,⟨(R u106 (R u76 Z2281 76) 106),(R (R Z6814 u4 4) u68 68),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,Z3550⟩,⟨⟨Z649,(R Z4939 u90 90),Z649,Z649⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5535 u38 38),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z6897,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3861⟩,⟨⟨(R u76 Z803 76),(R (R Z5104 u38 38) u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1815 u107 107),(R (R Z5720 u38 38) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2825,Z7384,Z2825,Z2825⟩,(R (R Z4167 u50 50) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4371,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5283 u22 22) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2061,(R (R Z6751 u4 4) u68 68),Z2061,Z2061⟩,Z3335⟩,⟨⟨Z446,(R Z4602 u107 107),Z446,Z446⟩,⟨(R u76 Z1439 76),(R (R Z5406 u50 50) u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2336,(R (R Z6834 u4 4) u68 68),Z2336,Z2336⟩,Z3611⟩,⟨⟨Z686,(R Z4985 u50 50),Z686,Z686⟩,⟨Z1654,(R (R Z5573 u50 50) u53 53),Z1654,Z1654⟩,⟨Z2613,Z6986,Z2613,Z2613⟩,Z3947⟩,⟨⟨(R u65 Z856 65),(R (R Z5140 u38 38) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1843 u4 4),(R (R Z5748 u38 38) u53 53),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u57 Z2947 57),Z7584,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4211 u22 22) u38 38)⟩⟩,⟨⟨⟨Z294,Z4422,Z294,Z294⟩,⟨Z1182,(R Z5320 u90 90),Z1182,Z1182⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z6772 u4 4) u68 68),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3422⟩,⟨⟨(R u76 Z525 76),Z4644,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1497 u125 125),(R Z5456 u38 38),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u127 Z2437 127),(R (R Z6852 u4 4) u68 68),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3663⟩,⟨⟨(R u7 Z723 7),(R Z5036 u50 50),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1706,(R Z5626 u50 50),Z1706,Z1706⟩,⟨Z2660,(R Z7192 u28 28),Z2660,Z2660⟩,Z4090⟩,⟨⟨Z940,(R (R Z5188 u53 53) u84 84),Z940,Z940⟩,⟨(R Z1897 u53 53),Z5821,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7751 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩,(R Z4248 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4294 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1050,(R Z5228 u22 22),Z1050,Z1050⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R (R Z6721 u4 4) u28 28) u68 68),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z333 71),(R Z4478 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1280 121),(R Z5355 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2210,(R (R Z6801 u4 4) u68 68),Z2210,Z2210⟩,Z3491⟩,⟨⟨Z621,(R Z4715 u53 53),Z621,Z621⟩,⟨(R u127 Z1588 127),(R Z5504 u53 53),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2497,(R (R Z6875 u4 4) u68 68),Z2497,Z2497⟩,Z3792⟩,⟨⟨(R u76 Z785 76),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1768,(R Z5683 u53 53),Z1768,Z1768⟩,⟨(R (R Z2715 u84 84) u120 120),Z7332,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4338,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1107,(R (R Z5254 u22 22) u53 53),Z1107,Z1107⟩,⟨(R u71 Z2019 71),(R (R Z6739 u4 4) u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u1 Z398 1),(R (R Z4531 u38 38) u50 50),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1375,(R (R (R Z5386 u53 53) u90 90) u107 107),Z1375,Z1375⟩,⟨Z2285,(R (R Z6818 u4 4) u68 68),Z2285,Z2285⟩,Z3568⟩,⟨⟨Z653,(R (R Z4946 u50 50) u90 90),Z653,Z653⟩,⟨Z1637,(R Z5551 u107 107),Z1637,Z1637⟩,⟨(R u121 Z2550 121),Z6919,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3866⟩,⟨⟨(R u1 Z817 1),(R (R Z5109 u50 50) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1819,(R (R Z5726 u38 38) u50 50),Z1819,Z1819⟩,⟨(R u127 Z2865 127),(R Z7445 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩,(R (R Z4176 u53 53) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4387 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5288 u22 22) u53 53),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2074,(R (R Z6756 u4 4) u68 68),Z2074,Z2074⟩,Z3373⟩,⟨⟨(R u106 Z473 106),(R (R Z4608 u53 53) u107 107),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5423,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z6838 u4 4) u68 68),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3616⟩,⟨⟨Z695,(R Z5005 u38 38),Z695,Z695⟩,⟨(R u1 Z1663 1),(R Z5589 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,Z7037,Z2634,Z2634⟩,(R Z4055 u22 22)⟩,⟨⟨(R (R Z887 u22 22) u50 50),(R (R Z5146 u38 38) u84 84),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨Z1849,(R (R Z5792 u53 53) u107 107),Z1849,Z1849⟩,⟨(R u121 Z2957 121),(R Z7593 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4220 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4435 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1210,(R Z5328 u90 90),Z1210,Z1210⟩,⟨(R u106 Z2164 106),(R (R Z6779 u4 4) u68 68),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3428⟩,⟨⟨(R u76 Z576 76),(R Z4658 u53 53),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u126 Z1535 126),(R Z5473 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2454,(R (R Z6857 u4 4) u68 68),Z2454,Z2454⟩,Z3733⟩,⟨⟨(R u71 Z739 71),(R Z5045 u50 50),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1741,(R Z5638 u50 50),Z1741,Z1741⟩,⟨Z2666,Z7243,Z2666,Z2666⟩,Z4103⟩,⟨⟨Z961,(R (R (R Z5199 u22 22) u90 90) u107 107),Z961,Z961⟩,⟨Z1905,(R Z5828 u53 53),Z1905,Z1905⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7825,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩,(R Z4259 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4270 u38 38) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z969,(R (R (R Z5204 u22 22) u53 53) u90 90),Z969,Z969⟩,⟨Z1921,(R Z5848 u53 53),Z1921,Z1921⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7849,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4443,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5338 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R Z6786 u4 4) u68 68),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,Z3446⟩,⟨⟨(R u76 Z585 76),(R Z4675 u50 50),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1547 u90 90),(R Z5479 u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z6862 u4 4) u68 68),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3754⟩,⟨⟨(R u71 Z748 71),(R (R Z5061 u22 22) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1750,(R Z5655 u38 38),Z1750,Z1750⟩,⟨Z2675,(R Z7254 u28 28),Z2675,Z2675⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4307 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1058,(R Z5239 u22 22),Z1058,Z1058⟩,⟨(R u7 Z1990 7),(R (R Z6727 u4 4) u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u127 Z3246 127)⟩,⟨⟨(R u7 Z343 7),(R Z4490 u50 50),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5364 u38 38) u90 90) u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2250,(R (R Z6806 u4 4) u68 68),Z2250,Z2250⟩,Z3515⟩,⟨⟨Z631,(R (R Z4910 u38 38) u84 84),Z631,Z631⟩,⟨(R u127 Z1597 127),(R Z5521 u38 38),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2503 u110 110),(R (R Z6880 u4 4) u68 68),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3830⟩,⟨⟨(R u76 Z796 76),(R (R (R Z5084 u53 53) u84 84) u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1787,Z5691,Z1787,Z1787⟩,⟨Z2758,Z7338,Z2758,Z2758⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4348 u50 50),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1119,(R (R Z5263 u22 22) u38 38),Z1119,Z1119⟩,⟨Z2030,(R (R Z6744 u4 4) u68 68),Z2030,Z2030⟩,(R u126 Z3306 126)⟩,⟨⟨(R u65 Z424 65),(R Z4546 u38 38),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1390,(R Z5395 u90 90),Z1390,Z1390⟩,⟨Z2310,(R (R Z6826 u4 4) u68 68),Z2310,Z2310⟩,Z3575⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4960 u50 50),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1643,(R Z5562 u53 53),Z1643,Z1643⟩,⟨Z2596,Z6934,Z2596,Z2596⟩,(R Z3907 u22 22)⟩,⟨⟨(R u65 Z843 65),(R (R Z5129 u84 84) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1826,(R (R Z5734 u38 38) u53 53),Z1826,Z1826⟩,⟨(R u56 Z2888 56),Z7481,(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z4196 u22 22)⟩⟩,⟨⟨⟨Z287,(R Z4399 u50 50),Z287,Z287⟩,⟨(R u71 Z1165 71),(R (R Z5301 u22 22) u50 50),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2081 u120 120),(R (R Z6762 u4 4) u68 68),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3384⟩,⟨⟨Z493,(R Z4626 u50 50),Z493,Z493⟩,⟨Z1476,Z5435,Z1476,Z1476⟩,⟨Z2408,(R (R (R Z6844 u4 4) u28 28) u68 68),Z2408,Z2408⟩,Z3633⟩,⟨⟨(R Z704 u110 110),(R (R Z5023 u50 50) u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1694 65),(R (R Z5602 u38 38) u50 50),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2646,Z7064,Z2646,Z2646⟩,Z4067⟩,⟨⟨(R Z913 u84 84),(R (R Z5166 u50 50) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1861,(R (R (R Z5803 u50 50) u53 53) u107 107),Z1861,Z1861⟩,⟨Z3018,(R Z7695 u28 28),Z3018,Z3018⟩,(R Z4228 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4283 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z983,(R (R Z5213 u22 22) u107 107),Z983,Z983⟩,⟨Z1954,(R (R Z6713 u4 4) u68 68),Z1954,Z1954⟩,Z3106⟩,⟨⟨(R u71 Z326 71),Z4450,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1242 57),(R Z5345 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,(R (R Z6791 u4 4) u68 68),Z2194,Z2194⟩,Z3456⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z4686 u50 50),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1559,Z5486,Z1559,Z1559⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6866 u4 4) u68 68),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3759⟩,⟨⟨Z758,(R (R Z5066 u22 22) u84 84),Z758,Z758⟩,⟨Z1754,(R (R Z5659 u38 38) u53 53),Z1754,Z1754⟩,⟨Z2686,Z7298,Z2686,Z2686⟩,(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4316,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1070,(R Z5245 u22 22),Z1070,Z1070⟩,⟨(R u7 Z1996 7),(R (R Z6731 u4 4) u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u71 Z364 71),(R Z4498 u53 53),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1363 u28 28),(R (R Z5368 u38 38) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2266 u12 12) u42 42),(R (R Z6811 u4 4) u68 68),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,Z3524⟩,⟨⟨Z644,(R Z4929 u22 22),Z644,Z644⟩,⟨Z1614,(R Z5526 u50 50),Z1614,Z1614⟩,⟨(R u121 Z2535 121),Z6884,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3858⟩,⟨⟨Z800,(R (R Z5096 u50 50) u84 84),Z800,Z800⟩,⟨Z1803,(R Z5703 u53 53),Z1803,Z1803⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7356 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4163 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4356 u53 53),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1127 u118 118),(R (R (R Z5279 u22 22) u50 50) u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u56 Z2049 56),(R (R Z6748 u4 4) u68 68),(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z3323⟩,⟨⟨(R u65 Z431 65),(R Z4595 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u76 Z1426 76),(R Z5401 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6831 u4 4) u68 68),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3593⟩,⟨⟨Z681,(R Z4973 u50 50),Z681,Z681⟩,⟨Z1650,(R Z5568 u53 53),Z1650,Z1650⟩,⟨(R Z2610 u122 122),Z6959,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3923⟩,⟨⟨(R u65 Z851 65),(R (R Z5134 u53 53) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1835,(R (R Z5741 u38 38) u50 50),Z1835,Z1835⟩,⟨(R (R u56 Z2903 56) u64 64),Z7515,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩,(R Z4203 u22 22)⟩⟩,⟨⟨⟨Z291,(R Z4408 u53 53),Z291,Z291⟩,⟨(R u71 Z1172 71),(R (R Z5316 u38 38) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2097 57),(R (R Z6767 u4 4) u68 68),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3412⟩,⟨⟨(R Z518 u12 12),Z4631,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1490,(R Z5445 u107 107),Z1490,Z1490⟩,⟨Z2429,(R (R Z6848 u4 4) u68 68),Z2429,Z2429⟩,Z3654⟩,⟨⟨(R u7 Z716 7),Z5031,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),(R (R Z5619 u50 50) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2656,Z7112,Z2656,Z2656⟩,(R Z4078 u38 38)⟩,⟨⟨Z917,(R (R Z5178 u50 50) u84 84),Z917,Z917⟩,⟨(R Z1869 u68 68),(R Z5817 u50 50),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u57 Z3032 57),(R Z7734 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4239 u22 22) u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4290 u50 50) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R Z5220 u22 22),Z1023,Z1023⟩,⟨(R Z1972 u110 110),(R (R Z6717 u4 4) u68 68),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R Z3119 u122 122)⟩,⟨⟨(R u71 Z330 71),Z4462,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1276 121),(R Z5350 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,(R (R Z6798 u4 4) u68 68),Z2207,Z2207⟩,Z3470⟩,⟨⟨Z599,Z4702,Z599,Z599⟩,⟨(R u127 Z1583 127),(R (R Z5495 u50 50) u53 53),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2488,(R (R Z6870 u4 4) u68 68),Z2488,Z2488⟩,Z3764⟩,⟨⟨(R Z779 u12 12),(R (R Z5075 u84 84) u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u106 Z1758 106),(R (R Z5676 u53 53) u107 107),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2706,Z7320,Z2706,Z2706⟩,(R Z4135 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4326 u38 38),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1075,(R Z5251 u22 22),Z1075,Z1075⟩,⟨(R u71 Z2013 71),(R (R Z6736 u4 4) u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R Z386 u68 68),(R Z4524 u38 38),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1369,(R (R Z5383 u90 90) u107 107),Z1369,Z1369⟩,⟨(R u106 Z2282 106),(R (R Z6815 u4 4) u68 68),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3563⟩,⟨⟨Z650,(R (R Z4941 u38 38) u90 90),Z650,Z650⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5536 u38 38) u50 50),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2544 121),Z6901,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3862⟩,⟨⟨Z808,(R (R Z5106 u84 84) u107 107),Z808,Z808⟩,⟨(R Z1816 u107 107),(R (R (R Z5721 u38 38) u53 53) u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u127 Z2862 127),Z7385,(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R (R Z4168 u50 50) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4374,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5285 u22 22),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2067,(R (R Z6752 u4 4) u68 68),Z2067,Z2067⟩,Z3339⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z4603 u107 107),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5408 u53 53) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2339,(R (R Z6835 u4 4) u68 68),Z2339,Z2339⟩,Z3613⟩,⟨⟨Z689,Z4995,Z689,Z689⟩,⟨Z1655,(R Z5575 u50 50),Z1655,Z1655⟩,⟨Z2623,(R Z6995 u28 28),Z2623,Z2623⟩,Z3955⟩,⟨⟨Z859,(R (R Z5141 u38 38) u84 84),Z859,Z859⟩,⟨(R Z1844 u4 4),(R Z5789 u107 107),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7585,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4212 u22 22) u38 38)⟩⟩,⟨⟨⟨Z295,(R Z4426 u38 38),Z295,Z295⟩,⟨(R u56 Z1200 56),(R (R Z5321 u50 50) u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z6774 u4 4) u68 68),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3424⟩,⟨⟨(R Z545 u107 107),(R Z4650 u50 50),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1498 u125 125),(R (R Z5458 u38 38) u50 50),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u127 Z2441 127),(R (R Z6853 u4 4) u68 68),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3716⟩,⟨⟨Z728,Z5040,Z728,Z728⟩,⟨Z1712,(R Z5628 u53 53),Z1712,Z1712⟩,⟨Z2661,Z7198,Z2661,Z2661⟩,Z4091⟩,⟨⟨Z943,(R (R Z5193 u22 22) u90 90),Z943,Z943⟩,⟨Z1900,(R Z5823 u50 50),Z1900,Z1900⟩,⟨(R u121 Z3046 121),(R Z7752 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4254 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4295 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1051,(R (R Z5229 u22 22) u50 50),Z1051,Z1051⟩,⟨Z1977,(R (R Z6723 u4 4) u68 68),Z1977,Z1977⟩,(R u127 Z3242 127)⟩,⟨⟨(R u7 Z336 7),(R Z4480 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1282 u90 90),(R Z5356 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2212,(R (R Z6802 u4 4) u68 68),Z2212,Z2212⟩,Z3500⟩,⟨⟨Z625,(R Z4716 u53 53),Z625,Z625⟩,⟨(R u127 Z1589 127),(R Z5510 u38 38),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2498,(R (R Z6876 u4 4) u68 68),Z2498,Z2498⟩,Z3823⟩,⟨⟨Z788,(R (R Z5080 u84 84) u90 90),Z788,Z788⟩,⟨Z1770,Z5685,Z1770,Z1770⟩,⟨(R Z2716 u84 84),(R Z7333 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨Z88,Z4339,Z88,Z88⟩,⟨Z1108,(R Z5256 u22 22),Z1108,Z1108⟩,⟨(R u71 Z2021 71),(R (R Z6740 u4 4) u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u65 Z415 65),(R (R Z4532 u38 38) u50 50),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1376,(R (R Z5388 u90 90) u107 107),Z1376,Z1376⟩,⟨(R u76 Z2286 76),(R (R Z6821 u4 4) u68 68),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3569⟩,⟨⟨Z654,(R (R Z4948 u53 53) u90 90),Z654,Z654⟩,⟨Z1638,(R Z5552 u107 107),Z1638,Z1638⟩,⟨(R u121 Z2551 121),Z6920,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3868⟩,⟨⟨(R u1 Z823 1),(R Z5115 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1820,(R Z5727 u38 38),Z1820,Z1820⟩,⟨(R u127 Z2866 127),(R Z7446 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨Z247,(R Z4388 u107 107),Z247,Z247⟩,⟨(R u7 Z1148 7),(R Z5290 u22 22),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2077 u120 120),(R (R Z6757 u4 4) u68 68),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3375⟩,⟨⟨(R u76 Z477 76),(R Z4614 u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5424,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R (R Z6839 u4 4) u28 28) u68 68),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3617⟩,⟨⟨(R Z700 u110 110),(R (R Z5006 u38 38) u50 50),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1666 1),(R Z5592 u50 50),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2635,Z7038,Z2635,Z2635⟩,(R Z4056 u22 22)⟩,⟨⟨Z897,(R (R Z5157 u84 84) u107 107),Z897,Z897⟩,⟨Z1850,(R (R Z5796 u50 50) u107 107),Z1850,Z1850⟩,⟨(R u121 Z2961 121),Z7614,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4223 u22 22)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4436 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1222,(R (R Z5329 u38 38) u90 90),Z1222,Z1222⟩,⟨(R u106 Z2166 106),(R (R Z6780 u4 4) u68 68),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3430⟩,⟨⟨(R u76 Z578 76),(R Z4659 u53 53),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u126 Z1536 126),(R Z5474 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2459,(R (R Z6858 u4 4) u68 68),Z2459,Z2459⟩,Z3735⟩,⟨⟨(R u71 Z740 71),Z5049,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u106 Z1743 106),(R (R Z5639 u50 50) u53 53),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u56 Z2671 56),Z7244,(R u56 Z2671 56),(R u56 Z2671 56)⟩,(R Z4106 u53 53)⟩,⟨⟨(R Z964 u84 84),(R (R Z5200 u22 22) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1911,(R Z5833 u53 53),Z1911,Z1911⟩,⟨(R u121 Z3059 121),Z7827,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4260 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4278 u90 90) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z971,(R (R Z5206 u22 22) u90 90),Z971,Z971⟩,⟨Z1922,(R Z5855 u50 50),Z1922,Z1922⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z322 71),(R Z4446 u50 50),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5340 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R u106 Z2186 106) u122 122),(R (R Z6788 u4 4) u68 68),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3451⟩,⟨⟨(R u76 Z588 76),(R (R Z4678 u50 50) u53 53),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1553,Z5481,Z1553,Z1553⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6863 u4 4) u68 68),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3756⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5062 u22 22) u38 38) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1751,(R Z5656 u38 38),Z1751,Z1751⟩,⟨(R u56 Z2683 56),Z7258,(R u56 Z2683 56),(R u56 Z2683 56)⟩,(R (R Z4122 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4308 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1062,(R Z5240 u22 22),Z1062,Z1062⟩,⟨(R u7 Z1992 7),(R (R Z6728 u4 4) u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u127 Z3247 127)⟩,⟨⟨(R u7 Z344 7),(R Z4492 u50 50),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5365 u38 38) u90 90),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2259,(R (R Z6807 u4 4) u68 68),Z2259,Z2259⟩,Z3519⟩,⟨⟨Z632,(R Z4913 u84 84),Z632,Z632⟩,⟨(R u127 Z1598 127),(R Z5523 u107 107),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2504 u110 110),(R (R Z6881 u4 4) u68 68),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3833⟩,⟨⟨(R u76 Z797 76),(R Z5090 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1790,(R Z5693 u50 50),Z1790,Z1790⟩,⟨Z2761,Z7342,Z2761,Z2761⟩,(R (R Z4155 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4350,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1124 u118 118),(R (R (R Z5264 u22 22) u38 38) u53 53),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2035,(R (R Z6745 u4 4) u68 68),Z2035,Z2035⟩,Z3317⟩,⟨⟨(R u65 Z427 65),(R Z4547 u38 38),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,(R (R Z5397 u50 50) u90 90),Z1391,Z1391⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6828 u4 4) u68 68),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3579⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4962 u53 53),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1644,Z5564,Z1644,Z1644⟩,⟨Z2602,Z6937,Z2602,Z2602⟩,(R Z3911 u90 90)⟩,⟨⟨(R u65 Z845 65),(R Z5131 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1829,(R Z5736 u38 38),Z1829,Z1829⟩,⟨(R u56 (R u54 Z2890 54) 56),Z7484,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩,(R Z4199 u22 22)⟩⟩,⟨⟨⟨Z288,Z4402,Z288,Z288⟩,⟨(R u71 Z1167 71),(R Z5305 u22 22),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2082 u120 120),(R (R Z6763 u4 4) u68 68),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3385⟩,⟨⟨Z512,(R Z4627 u50 50),Z512,Z512⟩,⟨Z1479,(R Z5437 u50 50),Z1479,Z1479⟩,⟨Z2412,(R (R (R Z6845 u4 4) u28 28) u68 68),Z2412,Z2412⟩,Z3642⟩,⟨⟨(R u7 Z707 7),(R (R Z5025 u53 53) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),(R (R Z5604 u38 38) u53 53),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2647,Z7070,Z2647,Z2647⟩,Z4068⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5167 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1865,(R (R Z5805 u50 50) u107 107),Z1865,Z1865⟩,⟨(R u57 Z3020 57),Z7714,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4231 u22 22) u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4284 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z992 u28 28),(R Z5214 u22 22),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1957,(R (R Z6714 u4 4) u68 68),Z1957,Z1957⟩,Z3115⟩,⟨⟨(R u71 Z327 71),Z4451,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1245 57),(R (R Z5346 u50 50) u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2196,(R (R Z6793 u4 4) u68 68),Z2196,Z2196⟩,Z3458⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z4687 u50 50),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1574,(R Z5488 u50 50),Z1574,Z1574⟩,⟨Z2485,(R (R Z6867 u4 4) u68 68),Z2485,Z2485⟩,Z3760⟩,⟨⟨Z768,(R (R (R Z5067 u22 22) u50 50) u84 84),Z768,Z768⟩,⟨(R u106 Z1755 106),(R Z5661 u38 38),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2694,Z7301,Z2694,Z2694⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4318,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1072,(R (R Z5247 u22 22) u38 38),Z1072,Z1072⟩,⟨(R u71 Z2007 71),(R (R Z6732 u4 4) u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u71 Z368 71),Z4506,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1364 u28 28),(R (R (R Z5369 u38 38) u53 53) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u106 Z2279 106),(R (R Z6812 u4 4) u68 68),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3545⟩,⟨⟨Z646,(R (R Z4931 u22 22) u50 50),Z646,Z646⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5530,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2538 121),Z6889,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3859⟩,⟨⟨(R u76 Z801 76),(R (R Z5098 u53 53) u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1813 u107 107),(R (R Z5718 u38 38) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7364,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R Z4164 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4362,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1128 u118 118),(R (R Z5280 u22 22) u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2057,(R (R Z6749 u4 4) u68 68),Z2057,Z2057⟩,Z3326⟩,⟨⟨Z436,(R (R Z4598 u50 50) u107 107),Z436,Z436⟩,⟨Z1427,(R (R Z5403 u50 50) u90 90),Z1427,Z1427⟩,⟨Z2332,(R (R Z6832 u4 4) u68 68),Z2332,Z2332⟩,Z3595⟩,⟨⟨Z683,Z4977,Z683,Z683⟩,⟨Z1652,Z5570,Z1652,Z1652⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6972 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3927⟩,⟨⟨(R u65 Z853 65),(R Z5136 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1839,(R (R Z5743 u38 38) u53 53),Z1839,Z1839⟩,⟨(R u57 Z2941 57),Z7580,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4206 u22 22)⟩⟩,⟨⟨⟨Z292,Z4414,Z292,Z292⟩,⟨(R u71 Z1174 71),(R (R Z5318 u90 90) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2099 57),(R (R Z6768 u4 4) u68 68),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3413⟩,⟨⟨Z519,Z4642,Z519,Z519⟩,⟨(R Z1495 u125 125),(R Z5448 u50 50),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u127 Z2430 127),(R (R Z6849 u4 4) u68 68),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3656⟩,⟨⟨(R u7 Z719 7),(R Z5032 u53 53),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),(R (R Z5621 u53 53) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2657,Z7173,Z2657,Z2657⟩,(R Z4086 u107 107)⟩,⟨⟨Z926,(R (R (R Z5179 u50 50) u53 53) u84 84),Z926,Z926⟩,⟨(R Z1870 u68 68),Z5818,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u57 Z3033 57),(R Z7737 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4246 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4291 u50 50) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1044 u22 22),(R (R Z5224 u22 22) u38 38),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z6718 u4 4) u68 68),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R Z3120 u122 122)⟩,⟨⟨(R u71 Z331 71),Z4463,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1277 121),(R (R Z5352 u38 38) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2208,(R (R Z6799 u4 4) u68 68),Z2208,Z2208⟩,Z3471⟩,⟨⟨Z609,Z4703,Z609,Z609⟩,⟨Z1585,(R Z5497 u50 50),Z1585,Z1585⟩,⟨Z2489,(R (R Z6872 u4 4) u68 68),Z2489,Z2489⟩,Z3784⟩,⟨⟨(R Z780 u12 12),(R (R Z5076 u84 84) u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1761,(R Z5678 u107 107),Z1761,Z1761⟩,⟨(R Z2713 u120 120),(R Z7322 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4334 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,(R (R Z5252 u22 22) u50 50),Z1103,Z1103⟩,⟨(R u71 Z2016 71),(R (R Z6737 u4 4) u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u1 Z389 1),(R Z4526 u38 38),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,(R (R (R Z5384 u50 50) u90 90) u107 107),Z1372,Z1372⟩,⟨(R u106 (R u76 Z2283 76) 106),(R (R Z6816 u4 4) u68 68),(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,Z3564⟩,⟨⟨Z651,(R (R Z4943 u90 90) u107 107),Z651,Z651⟩,⟨Z1633,(R (R Z5538 u38 38) u53 53),Z1633,Z1633⟩,⟨(R u121 Z2547 121),Z6902,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3863⟩,⟨⟨Z811,(R Z5107 u84 84),Z811,Z811⟩,⟨(R Z1817 u107 107),(R (R Z5723 u38 38) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2863,Z7386,Z2863,Z2863⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4379 u38 38),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5286 u22 22) u50 50),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2069,(R (R Z6753 u4 4) u68 68),Z2069,Z2069⟩,Z3341⟩,⟨⟨(R u76 Z467 76),(R Z4604 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1447,(R (R Z5413 u53 53) u90 90),Z1447,Z1447⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z6836 u4 4) u68 68),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3614⟩,⟨⟨Z690,(R Z4996 u50 50),Z690,Z690⟩,⟨Z1656,(R Z5582 u53 53),Z1656,Z1656⟩,⟨Z2629,Z7016,Z2629,Z2629⟩,Z3967⟩,⟨⟨Z864,(R (R (R Z5142 u38 38) u50 50) u84 84),Z864,Z864⟩,⟨Z1846,(R (R Z5790 u50 50) u107 107),Z1846,Z1846⟩,⟨(R u121 Z2955 121),Z7586,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4218 u22 22) u107 107)⟩⟩,⟨⟨⟨Z296,(R Z4427 u38 38),Z296,Z296⟩,⟨(R u56 Z1202 56),(R (R Z5323 u53 53) u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u121 Z2126 121),(R (R Z6775 u4 4) u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3425⟩,⟨⟨(R u76 Z573 76),Z4654,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1499 u125 125),(R (R Z5460 u38 38) u53 53),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u127 Z2443 127),(R (R Z6854 u4 4) u68 68),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3722⟩,⟨⟨(R u71 Z733 71),(R Z5042 u50 50),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5630,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2663,Z7216,Z2663,Z2663⟩,Z4092⟩,⟨⟨Z954,(R (R Z5196 u22 22) u90 90),Z954,Z954⟩,⟨Z1902,(R (R Z5824 u50 50) u53 53),Z1902,Z1902⟩,⟨(R u121 Z3048 121),(R Z7764 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4255 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4298 u53 53) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1053,(R Z5235 u22 22),Z1053,Z1053⟩,⟨(R u7 Z1984 7),(R (R Z6724 u4 4) u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u127 Z3243 127)⟩,⟨⟨(R u7 Z337 7),Z4482,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1296,(R (R Z5357 u50 50) u90 90),Z1296,Z1296⟩,⟨Z2242,(R (R Z6803 u4 4) u68 68),Z2242,Z2242⟩,Z3503⟩,⟨⟨Z626,(R (R Z4905 u84 84) u90 90),Z626,Z626⟩,⟨(R u127 Z1592 127),Z5513,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2500,(R (R Z6877 u4 4) u68 68),Z2500,Z2500⟩,Z3827⟩,⟨⟨(R u76 Z790 76),(R (R Z5081 u84 84) u90 90),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1773,(R Z5687 u50 50),Z1773,Z1773⟩,⟨(R (R Z2717 u84 84) u120 120),Z7334,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4342,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1110,(R (R Z5260 u22 22) u38 38),Z1110,Z1110⟩,⟨(R u71 Z2022 71),(R (R Z6741 u4 4) u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u65 Z418 65),(R Z4535 u38 38),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1378,(R (R Z5391 u50 50) u90 90),Z1378,Z1378⟩,⟨(R u76 Z2287 76),(R (R Z6822 u4 4) u68 68),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3570⟩,⟨⟨Z657,(R Z4950 u90 90),Z657,Z657⟩,⟨Z1639,(R (R Z5553 u50 50) u107 107),Z1639,Z1639⟩,⟨Z2556,Z6923,Z2556,Z2556⟩,Z3875⟩,⟨⟨(R u1 Z825 1),(R (R Z5116 u38 38) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1821,(R (R Z5728 u38 38) u53 53),Z1821,Z1821⟩,⟨(R u127 Z2868 127),Z7470,(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R (R Z4191 u22 22) u90 90)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4390,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u71 Z1158 71),(R (R Z5292 u22 22) u50 50),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2078,(R (R Z6759 u4 4) u68 68),Z2078,Z2078⟩,Z3376⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z4615 u107 107),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5425 u50 50),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2401,(R (R (R Z6840 u4 4) u28 28) u68 68),Z2401,Z2401⟩,Z3618⟩,⟨⟨(R Z701 u110 110),(R (R Z5008 u38 38) u53 53),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u1 Z1672 1),Z5596,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2637,Z7055,Z2637,Z2637⟩,(R Z4058 u90 90)⟩,⟨⟨Z909,(R (R (R Z5159 u50 50) u84 84) u107 107),Z909,Z909⟩,⟨Z1852,(R Z5797 u107 107),Z1852,Z1852⟩,⟨(R u121 Z2962 121),Z7624,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4224 u22 22)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z4438,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1229 u84 84),(R Z5333 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u106 Z2171 106),(R (R Z6782 u4 4) u68 68),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3441⟩,⟨⟨(R u76 Z579 76),Z4666,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u126 Z1541 126),(R (R Z5475 u50 50) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2461,(R (R Z6859 u4 4) u68 68),Z2461,Z2461⟩,Z3737⟩,⟨⟨(R u71 Z742 71),(R Z5052 u53 53),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1744,(R Z5641 u50 50),Z1744,Z1744⟩,⟨(R u56 Z2672 56),(R Z7248 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,(R Z4107 u53 53)⟩,⟨⟨(R Z966 u84 84),(R (R Z5201 u22 22) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1914,(R Z5838 u50 50),Z1914,Z1914⟩,⟨Z3071,Z7828,Z3071,Z3071⟩,(R Z4262 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4279 u90 90) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z974,(R Z5210 u22 22),Z974,Z974⟩,⟨Z1923,(R (R Z5858 u50 50) u53 53),Z1923,Z1923⟩,Z3102⟩,⟨⟨(R u71 Z324 71),(R Z4447 u50 50),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1235,(R (R Z5341 u38 38) u90 90),Z1235,Z1235⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z6789 u4 4) u68 68),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3452⟩,⟨⟨(R u76 Z591 76),(R (R Z4679 u50 50) u53 53),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1554,(R Z5482 u50 50),Z1554,Z1554⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6864 u4 4) u68 68),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3757⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5064 u22 22) u84 84) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u106 Z1752 106),(R (R Z5657 u38 38) u50 50),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u56 Z2684 56),Z7294,(R u56 Z2684 56),(R u56 Z2684 56)⟩,(R (R Z4123 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4314,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1064,(R (R Z5241 u22 22) u50 50),Z1064,Z1064⟩,⟨(R u7 Z1993 7),(R (R Z6729 u4 4) u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u71 Z362 71),Z4494,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1341,(R (R Z5366 u38 38) u90 90),Z1341,Z1341⟩,⟨(R Z2263 u42 42),(R (R (R Z6808 u4 4) u28 28) u68 68),(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3521⟩,⟨⟨Z635,(R (R Z4915 u50 50) u84 84),Z635,Z635⟩,⟨Z1600,Z5524,Z1600,Z1600⟩,⟨(R Z2506 u110 110),(R (R Z6882 u4 4) u68 68),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3835⟩,⟨⟨Z798,(R Z5094 u84 84),Z798,Z798⟩,⟨Z1791,(R (R Z5694 u50 50) u53 53),Z1791,Z1791⟩,⟨(R (R Z2766 u118 118) u125 125),Z7346,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z4158 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4351,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1125 u118 118),(R (R Z5266 u22 22) u38 38),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u56 Z2036 56),(R (R Z6746 u4 4) u68 68),(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3319⟩,⟨⟨(R u65 Z428 65),(R Z4590 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1392,(R Z5398 u90 90),Z1392,Z1392⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R (R Z6829 u4 4) u28 28) u68 68),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3589⟩,⟨⟨Z679,(R Z4968 u38 38),Z679,Z679⟩,⟨Z1646,(R Z5566 u50 50),Z1646,Z1646⟩,⟨(R (R Z2607 u118 118) u122 122),Z6942,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3915⟩,⟨⟨(R u65 Z847 65),(R (R Z5132 u50 50) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1830,(R (R Z5738 u38 38) u50 50),Z1830,Z1830⟩,⟨(R u56 (R u54 Z2891 54) 56),Z7486,(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩,(R Z4200 u22 22)⟩⟩,⟨⟨⟨Z289,Z4403,Z289,Z289⟩,⟨(R u71 Z1169 71),(R (R Z5308 u22 22) u53 53),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,(R (R Z6764 u4 4) u68 68),Z2083,Z2083⟩,Z3386⟩,⟨⟨(R Z514 u12 12),(R Z4628 u50 50),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1485,(R Z5439 u53 53),Z1485,Z1485⟩,⟨Z2423,(R (R (R Z6846 u4 4) u28 28) u68 68),Z2423,Z2423⟩,Z3647⟩,⟨⟨(R u7 Z710 7),(R Z5027 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),(R Z5606 u38 38),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,Z7073,Z2649,Z2649⟩,Z4071⟩,⟨⟨(R Z915 u90 90),(R Z5170 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1866 u68 68),(R Z5809 u107 107),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u57 Z3021 57),Z7716,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4232 u22 22) u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4286 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z995 u4 4) u28 28),(R (R Z5216 u22 22) u50 50),(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨Z1963,(R (R Z6715 u4 4) u68 68),Z1963,Z1963⟩,Z3117⟩,⟨⟨(R u71 Z328 71),(R Z4455 u53 53),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1248 57),(R Z5347 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,(R (R Z6795 u4 4) u68 68),Z2198,Z2198⟩,Z3465⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R Z4688 u50 50),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1580,(R Z5490 u53 53),Z1580,Z1580⟩,⟨Z2486,(R (R Z6868 u4 4) u68 68),Z2486,Z2486⟩,Z3762⟩,⟨⟨Z774,(R (R (R Z5069 u22 22) u53 53) u84 84),Z774,Z774⟩,⟨(R u106 Z1756 106),(R (R Z5674 u50 50) u107 107),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2695,Z7303,Z2695,Z2695⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4319,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1073,(R (R Z5249 u22 22) u107 107),Z1073,Z1073⟩,⟨(R u71 Z2010 71),(R (R Z6733 u4 4) u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u71 Z369 71),Z4508,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1365 u28 28),(R (R Z5371 u38 38) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u106 Z2280 106),(R (R Z6813 u4 4) u68 68),(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3548⟩,⟨⟨Z647,(R Z4935 u22 22),Z647,Z647⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5534 u38 38),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),Z6892,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3860⟩,⟨⟨(R u76 Z802 76),(R Z5102 u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1814,(R (R (R Z5719 u38 38) u50 50) u107 107),Z1814,Z1814⟩,⟨(R Z2771 u125 125),Z7377,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R (R Z4166 u50 50) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4370,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R (R (R Z5281 u22 22) u53 53) u107 107),Z1129,Z1129⟩,⟨Z2058,(R (R Z6750 u4 4) u68 68),Z2058,Z2058⟩,Z3333⟩,⟨⟨Z440,(R (R Z4599 u50 50) u107 107),Z440,Z440⟩,⟨(R u76 Z1430 76),(R (R (R Z5404 u50 50) u53 53) u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2334,(R (R Z6833 u4 4) u68 68),Z2334,Z2334⟩,Z3596⟩,⟨⟨Z684,Z4983,Z684,Z684⟩,⟨Z1653,(R Z5572 u50 50),Z1653,Z1653⟩,⟨(R (R Z2612 u118 118) u122 122),Z6976,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,(R Z3939 u107 107)⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5139 u38 38) u84 84) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1842 u4 4),(R Z5745 u38 38),(R Z1842 u4 4),(R Z1842 u4 4)⟩,⟨(R u57 Z2946 57),Z7581,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4207 u22 22)⟩⟩,⟨⟨⟨Z293,Z4415,Z293,Z293⟩,⟨(R u71 Z1175 71),(R Z5319 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z6771 u4 4) u68 68),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3415⟩,⟨⟨(R u76 Z522 76),Z4643,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1496 u125 125),(R Z5450 u53 53),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u127 Z2435 127),(R (R Z6851 u4 4) u68 68),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3658⟩,⟨⟨(R u7 Z722 7),Z5034,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),Z5625,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2658,(R Z7178 u28 28),Z2658,Z2658⟩,(R Z4087 u107 107)⟩,⟨⟨Z928,(R (R Z5181 u50 50) u84 84),Z928,Z928⟩,⟨Z1871,(R Z5819 u53 53),Z1871,Z1871⟩,⟨(R u57 Z3034 57),(R Z7749 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4247 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4292 u50 50) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z5227 u22 22),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z6720 u4 4) u68 68),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 Z332 71),(R Z4470 u38 38),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1279 121),(R (R Z5354 u90 90) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2209,(R (R Z6800 u4 4) u68 68),Z2209,Z2209⟩,Z3472⟩,⟨⟨Z620,Z4704,Z620,Z620⟩,⟨(R u127 Z1586 127),(R Z5499 u53 53),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2490,(R (R Z6874 u4 4) u68 68),Z2490,Z2490⟩,Z3787⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5077 u38 38) u84 84) u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1767,(R Z5681 u50 50),Z1767,Z1767⟩,⟨(R (R Z2714 u84 84) u120 120),Z7326,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4335 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,(R Z5253 u22 22),Z1105,Z1105⟩,⟨(R u71 Z2018 71),(R (R (R Z6738 u4 4) u28 28) u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u1 Z392 1),(R (R Z4530 u38 38) u50 50),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,(R (R Z5385 u90 90) u107 107),Z1373,Z1373⟩,⟨(R u106 (R u76 Z2284 76) 106),(R (R Z6817 u4 4) u68 68),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,Z3566⟩,⟨⟨Z652,(R Z4944 u90 90),Z652,Z652⟩,⟨Z1634,(R Z5540 u38 38),Z1634,Z1634⟩,⟨(R u121 Z2548 121),Z6911,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3864⟩,⟨⟨(R u1 Z814 1),(R Z5108 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,(R Z5725 u38 38),Z1818,Z1818⟩,⟨Z2864,Z7419,Z2864,Z2864⟩,(R (R Z4174 u53 53) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4386 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5287 u22 22),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2071,(R (R (R Z6754 u4 4) u28 28) u68 68),Z2071,Z2071⟩,Z3372⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R (R Z4606 u53 53) u107 107),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z1461,(R Z5420 u38 38),Z1461,Z1461⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z6837 u4 4) u68 68),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3615⟩,⟨⟨Z692,Z5000,Z692,Z692⟩,⟨Z1657,(R Z5587 u38 38),Z1657,Z1657⟩,⟨Z2632,Z7024,Z2632,Z2632⟩,(R Z4050 u84 84)⟩,⟨⟨Z866,(R (R (R Z5144 u38 38) u53 53) u84 84),Z866,Z866⟩,⟨Z1847,(R Z5791 u107 107),Z1847,Z1847⟩,⟨(R u121 Z2956 121),(R Z7590 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4219 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4434 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1203 u22 22),(R Z5325 u90 90),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u121 Z2128 121),(R (R Z6777 u4 4) u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3427⟩,⟨⟨(R u76 Z575 76),Z4655,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u126 Z1530 126),(R Z5462 u38 38),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2449 u107 107),(R (R Z6856 u4 4) u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3725⟩,⟨⟨(R u71 Z736 71),(R (R Z5043 u50 50) u53 53),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u106 Z1740 106),(R Z5632 u50 50),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2665,(R Z7217 u28 28),Z2665,Z2665⟩,Z4095⟩,⟨⟨Z958,(R (R (R Z5197 u22 22) u38 38) u90 90),Z958,Z958⟩,⟨Z1903,(R Z5826 u50 50),Z1903,Z1903⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7823,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩,(R Z4258 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4300 u53 53) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1054,(R (R Z5236 u22 22) u38 38),Z1054,Z1054⟩,⟨(R u7 Z1986 7),(R (R Z6725 u4 4) u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u127 Z3244 127)⟩,⟨⟨(R u7 Z338 7),Z4484,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5359 u53 53) u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2247,(R (R Z6804 u4 4) u68 68),Z2247,Z2247⟩,Z3505⟩,⟨⟨Z628,(R Z4907 u84 84),Z628,Z628⟩,⟨(R u127 Z1594 127),Z5514,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2501 u110 110),(R (R Z6878 u4 4) u68 68),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3828⟩,⟨⟨(R u76 Z791 76),(R (R (R Z5082 u50 50) u84 84) u90 90),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1779,Z5688,Z1779,Z1779⟩,⟨(R (R Z2718 u84 84) u120 120),Z7336,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R (R Z4146 u38 38) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4346 u50 50),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,(R (R Z5261 u22 22) u38 38),Z1114,Z1114⟩,⟨(R u71 Z2023 71),(R (R Z6742 u4 4) u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u65 Z421 65),(R (R Z4539 u38 38) u53 53),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1388,(R Z5392 u90 90),Z1388,Z1388⟩,⟨(R u76 Z2288 76),(R (R Z6824 u4 4) u68 68),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3572⟩,⟨⟨Z663,(R Z4957 u107 107),Z663,Z663⟩,⟨Z1640,(R (R Z5555 u53 53) u107 107),Z1640,Z1640⟩,⟨Z2589,Z6926,Z2589,Z2589⟩,Z3881⟩,⟨⟨(R u1 Z827 1),(R (R Z5121 u50 50) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1823,(R Z5730 u38 38),Z1823,Z1823⟩,⟨(R u127 Z2869 127),Z7472,(R u127 Z2869 127),(R u127 Z2869 127)⟩,(R (R Z4192 u22 22) u90 90)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z4391,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u71 Z1161 71),(R (R Z5298 u22 22) u50 50),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2079 u120 120),(R (R Z6760 u4 4) u68 68),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3378⟩,⟨⟨(R u106 (R u76 Z481 76) 106),Z4623,(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨Z1474,(R Z5427 u53 53),Z1474,Z1474⟩,⟨Z2402,(R (R (R Z6841 u4 4) u28 28) u68 68),Z2402,Z2402⟩,Z3619⟩,⟨⟨(R Z702 u110 110),(R Z5010 u38 38),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1689 65),(R (R Z5599 u38 38) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2638,Z7056,Z2638,Z2638⟩,(R Z4059 u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5163 u84 84) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1856,(R (R Z5798 u53 53) u107 107),Z1856,Z1856⟩,⟨(R u121 Z2963 121),(R Z7690 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4226 u22 22)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4439,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5334 u50 50) u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u106 Z2177 106),(R (R (R Z6783 u4 4) u28 28) u68 68),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3443⟩,⟨⟨(R u76 Z582 76),Z4667,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u126 Z1542 126),(R Z5476 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2463,(R (R Z6860 u4 4) u68 68),Z2463,Z2463⟩,Z3739⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5057 u22 22) u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u106 Z1746 106),(R Z5648 u53 53),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u56 Z2673 56),(R Z7250 u28 28),(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z4114⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5202 u22 22) u50 50) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1919,(R (R Z5839 u50 50) u53 53),Z1919,Z1919⟩,⟨(R (R Z3092 u58 58) u64 64),Z7844,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R Z4263 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27018 ok27018)
