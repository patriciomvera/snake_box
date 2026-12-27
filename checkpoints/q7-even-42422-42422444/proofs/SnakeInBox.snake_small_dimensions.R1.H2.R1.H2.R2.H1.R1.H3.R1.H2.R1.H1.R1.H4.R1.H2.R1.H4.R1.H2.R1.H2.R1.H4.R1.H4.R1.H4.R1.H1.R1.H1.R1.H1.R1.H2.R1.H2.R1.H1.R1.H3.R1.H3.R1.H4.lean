import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s39384 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178789) (lf 972888582535184458) (lf 57349)) (node (lf 11208532131) (lf 136347495333928) (lf 11208532131) (lf 11208532131)) (node (lf 14295867525) (lf 9150611986836148224064) (lf 14295867525) (lf 14295867525)) (node (lf 9445746397715736690848) (lf 7969660047360073564168) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 81000833945388945089052676) (lf 3473755) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 128655344107682) (lf 15435874344) (lf 128655344107682) (lf 128655344107682)) (node (lf 1053962173398212802) (lf 128657491050586) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 61030211084363) (lf 7969930263337716285448) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 14161240211) (lf 12214255627) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 1117002666804314164) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 1130534357749841932) (lf 1728595) (lf 1728595)) (node (lf 1007699) (lf 891813891221798932) (lf 1007699) (lf 1007699))) (node (node (lf 1279039888305635348) (lf 100066027552796) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 96111964126363120197550110) (lf 136351656640566) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12765696388194831515674) (lf 1130512369261789222) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1941725) (lf 7969786161343779700768) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1204359) (lf 3424565) (lf 8191291226307494019142) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 1035930175722176552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893181639) (lf 8634103157169387765832) (lf 13893181639) (lf 13893181639)) (node (lf 8634112179769926238370) (lf 7453178234893030866952) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 253963) (lf 3178857) (lf 253963) (lf 253963)) (node (lf 12684992653) (lf 8486403088396713525292) (lf 12684992653) (lf 12684992653)) (node (lf 14027432077) (lf 16845283350) (lf 14027432077) (lf 14027432077)) (node (lf 7315742821) (lf 8191020978444014092300) (lf 7315742821) (lf 7315742821))) (node (node (lf 10256632915856606773254) (lf 1117015861950873696) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 65425170161703) (lf 1117015860944044084) (lf 65425170161703) (lf 65425170161703)) (node (lf 1531287650886656020) (lf 138001997414422) (lf 1531287650886656020) (lf 1531287650886656020)) (node (lf 2056403) (lf 909815090625380374) (lf 2056403) (lf 2056403))) (node (node (lf 8117414157133615890572) (lf 9150449837458353291292) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1581121) (lf 8265060181606887161914) (lf 1581121) (lf 1581121)) (node (lf 15101305045) (lf 138001461477438) (lf 15101305045) (lf 15101305045)) (node (lf 3416479) (lf 8781397866791225835556) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074084997) (lf 3408193) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120685952419553286) (lf 1053952271081603112) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5973286921) (lf 8486529206778466173004) (lf 5973286921) (lf 5973286921)) (node (lf 131407143526599) (lf 7969732104954111623176) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695919) (lf 3449251) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 9150611975841031946284) (lf 11879702695) (lf 11879702695)) (node (lf 14027448523) (lf 1130507969201946632) (lf 14027448523) (lf 14027448523)) (node (lf 1957999) (lf 7969741114352389636108) (lf 1957999) (lf 1957999))) (node (node (lf 118757994430600) (lf 837755296490520604) (lf 118757994430600) (lf 118757994430600)) (node (lf 1107989974287311014) (lf 102266795671606) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1777753) (lf 1130534358689366042) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 972886377069330454) (lf 7986798647) (lf 7986798647))) (node (node (lf 14966579355) (lf 119857237147676) (lf 14966579355) (lf 14966579355)) (node (lf 106115288670369) (lf 8486529196882861523002) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101321423) (lf 1130517868967493702) (lf 15101321423) (lf 15101321423)) (node (lf 3326221) (lf 972878685722574886) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1122313) (lf 3211601) (lf 1122313) (lf 1122313)) (node (lf 3288670245) (lf 1008926169741606952) (lf 3288670245) (lf 3288670245)) (node (lf 58829979639883) (lf 123159530176596) (lf 58829979639883) (lf 58829979639883)) (node (lf 6913040425) (lf 8781442887394336833544) (lf 6913040425) (lf 6913040425))) (node (node (lf 14026940557) (lf 85770966990876) (lf 14026940557) (lf 14026940557)) (node (lf 3288703017) (lf 1008908577555300404) (lf 3288703017) (lf 3288703017)) (node (lf 6510223437) (lf 1130493675819008012) (lf 6510223437) (lf 6510223437)) (node (lf 7449976913) (lf 693635708220522516) (lf 7449976913) (lf 7449976913))) (node (node (lf 120407060603027) (lf 1026906483658752028) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325083) (lf 9150503894947532996662) (lf 12819325083) (lf 12819325083)) (node (lf 1777865) (lf 1130494776941264932) (lf 1777865) (lf 1777865)) (node (lf 1007707) (lf 972878684917268506) (lf 1007707) (lf 1007707))) (node (node (lf 12953329823) (lf 954857684640038952) (lf 12953329823) (lf 12953329823)) (node (lf 14161600707) (lf 8486421113790339317824) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212065) (lf 828739306377019400) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162395) (lf 7969849220534656024624) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548869) (lf 3260711) (lf 1071971072872398928) (lf 548869)) (node (lf 1368227) (lf 900819985864507432) (lf 1368227) (lf 1368227)) (node (lf 954875284611940484) (lf 128655746220096) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 7181475939) (lf 747672307484508168) (lf 7181475939) (lf 7181475939))) (node (node (lf 112710479126669) (lf 3277151) (lf 112710479126669) (lf 112710479126669)) (node (lf 59926672416805) (lf 864785690750517292) (lf 59926672416805) (lf 59926672416805)) (node (lf 1495254455284244554) (lf 125359358771296) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 13355992209000642732106) (lf 666609712141336588) (lf 13355992209000642732106) (lf 13355992209000642732106))) (node (node (lf 46732801187861) (lf 954868683179196480) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824099) (lf 1053954470104891444) (lf 12550824099) (lf 12550824099)) (node (lf 14295916739) (lf 1130494775867523092) (lf 14295916739) (lf 14295916739)) (node (lf 679987) (lf 7969849205141493235732) (lf 679987) (lf 679987))) (node (node (lf 88521223397525) (lf 8264979100320919928860) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691405495) (lf 8043645209526441345082) (lf 106115691405495) (lf 106115691405495)) (node (lf 122610245066955) (lf 1130522264866586662) (lf 122610245066955) (lf 122610245066955)) (node (lf 17249018081) (lf 936849888300892192) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597587) (lf 3359031) (lf 8191327260602071187536) (lf 1597587)) (node (lf 125355869642914) (lf 900825483422728232) (lf 125355869642914) (lf 125355869642914)) (node (lf 15503843527) (lf 126457259802696) (lf 15503843527) (lf 15503843527)) (node (lf 15906676963) (lf 6125039683181291503624) (lf 15906676963) (lf 15906676963))) (node (node (lf 647199) (lf 3457387) (lf 647199) (lf 647199)) (node (lf 103915728511117) (lf 8265060173910305767468) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898132620) (lf 138002266234954) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 893005) (lf 6051225687487578062860) (lf 893005) (lf 893005))) (node (node (lf 10256632915856606773254) (lf 15301640199) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11437512780695877238806) (lf 15435874356) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9003002018649834406036) (lf 138004682096662) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1728691) (lf 972867685371379734) (lf 1728691) (lf 1728691))) (node (node (lf 4228128799) (lf 8486403079600620503068) (lf 4228128799) (lf 4228128799)) (node (lf 1441187619047604256) (lf 8043735281518988918842) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14832803997) (lf 138003608961118) (lf 14832803997) (lf 14832803997)) (node (lf 3383707) (lf 7969786163542802956324) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1155205) (lf 3547567) (lf 1155205) (lf 1155205)) (node (lf 819750800901554310) (lf 1008918473160097832) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119311039013063) (lf 8634112166567665778764) (lf 119311039013063) (lf 119311039013063)) (node (lf 135805726941351) (lf 828753600028393480) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 2214731789) (lf 3219847) (lf 2214731789) (lf 2214731789)) (node (lf 1564847) (lf 128654404042796) (lf 1564847) (lf 1564847)) (node (lf 13893198023) (lf 1130517864806744072) (lf 13893198023) (lf 13893198023)) (node (lf 7449927759) (lf 891813890684928012) (lf 7449927759) (lf 7449927759))) (node (node (lf 1269787) (lf 954848888546983964) (lf 1269787) (lf 1269787)) (node (lf 16711622839) (lf 8412580088802280210486) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769417) (lf 101165808181280) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023655) (lf 1071975465952673814) (lf 2023655) (lf 2023655))) (node (node (lf 53330676293663) (lf 9150593952646429409308) (lf 53330676293663) (lf 53330676293663)) (node (lf 9445602264933595545776) (lf 126456320278586) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1008928926708908190) (lf 1130517869235929162) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260687) (lf 7453376409769309945894) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9740205152082650513412) (lf 3391829) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12550791341) (lf 14630469672) (lf 12550791341) (lf 12550791341)) (node (lf 113813212455107) (lf 8634112170965712289876) (lf 113813212455107) (lf 113813212455107)) (node (lf 8121016361) (lf 936849886690279432) (lf 8121016361) (lf 8121016361))) (node (node (lf 11879587985) (lf 1116978478555529244) (lf 11879587985) (lf 11879587985)) (node (lf 4362477609) (lf 900825483422728244) (lf 4362477609) (lf 4362477609)) (node (lf 101553310987325458780586000) (lf 101164466003980) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7449747505) (lf 7010456383720266088468) (lf 7449747505) (lf 7449747505))) (node (node (lf 120409073868947) (lf 10469408796) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107373) (lf 116560447045686) (lf 12685107373) (lf 12685107373)) (node (lf 14564368585) (lf 1130507971080994852) (lf 14564368585) (lf 14564368585)) (node (lf 2056379) (lf 7674737332057157451802) (lf 2056379) (lf 2056379))) (node (node (lf 12953329821) (lf 1116987273641295912) (lf 12953329821) (lf 12953329821)) (node (lf 13758963907) (lf 8265096213702441074752) (lf 13758963907) (lf 13758963907)) (node (lf 141302345490641) (lf 7674476113383164837896) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326235) (lf 7969903263730184568880) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 286739) (lf 3457325) (lf 7969903271426765963326) (lf 286739)) (node (lf 1859747) (lf 1026920777309929512) (lf 1859747) (lf 1859747)) (node (lf 1026937276964864132) (lf 112163608428616) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 15772459235) (lf 891787497707847688) (lf 15772459235) (lf 15772459235))) (node (node (lf 112711552966797) (lf 3440993) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351139265060642828) (lf 11543150636) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 14027432139) (lf 9150621013826612281444) (lf 14027432139) (lf 14027432139)) (node (lf 15906726091) (lf 6124985642184786214924) (lf 15906726091) (lf 15906726091))) (node (node (lf 10537312403) (lf 13422878792) (lf 10537312403) (lf 10537312403)) (node (lf 1387172460461703204) (lf 1117009263874179124) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1728659) (lf 936830094608564244) (lf 1728659) (lf 1728659)) (node (lf 2007267) (lf 8191246162823429537812) (lf 2007267) (lf 2007267))) (node (node (lf 103914386186389) (lf 102265050841116) (lf 103914386186389) (lf 103914386186389)) (node (lf 105015911309487) (lf 9150449853951027707962) (lf 105015911309487) (lf 105015911309487)) (node (lf 9224371956933029675162) (lf 138001058758704) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3187075) (lf 7674737335355692335136) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 3391803) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 1026926274868150312) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 8412670172889455689804) (lf 5436416071) (lf 5436416071)) (node (lf 1892455) (lf 7674566185375712411656) (lf 1892455) (lf 1892455))) (node (node (lf 1302673) (lf 3457393) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 112161729380396) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 137997836271624) (lf 6376005711) (lf 6376005711)) (node (lf 7315497005) (lf 828750301761896460) (lf 7315497005) (lf 7315497005))) (node (node (lf 12416360585) (lf 15436144742) (lf 12416360585) (lf 12416360585)) (node (lf 135802505339063) (lf 7084387493895012302902) (lf 135802505339063) (lf 135802505339063)) (node (lf 14967005383) (lf 1130500273828397082) (lf 14967005383) (lf 14967005383)) (node (lf 958549) (lf 972874282441244694) (lf 958549) (lf 958549))) (node (node (lf 6375596059) (lf 8412634117704157593628) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421857) (lf 9150539925943575281722) (lf 106115691421857) (lf 106115691421857)) (node (lf 53332690034719) (lf 1130514569895690302) (lf 53332690034719) (lf 53332690034719)) (node (lf 3260681) (lf 828759099599880230) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1105927) (lf 3260743) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 13690830888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027399305) (lf 128656551526476) (lf 14027399305) (lf 14027399305)) (node (lf 1108016365720846502) (lf 7969741112153366380552) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 3288473609) (lf 3441021) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 954863182198259764) (lf 16040583343) (lf 16040583343)) (node (lf 16040714439) (lf 666609718516678668) (lf 16040714439) (lf 16040714439)) (node (lf 131407411994831) (lf 7969849200743446724620) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 50031738740763) (lf 1116978477548240924) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576115739) (lf 8265042165009354391606) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101272277) (lf 891800695001890848) (lf 15101272277) (lf 15101272277)) (node (lf 1693419988264583256) (lf 6493992588950267789338) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10625612834976808796176) (lf 125354795368476) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 9445602263833815416992) (lf 7527172407557188288576) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 53332689952801) (lf 972891876976427088) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195157) (lf 7969903258232626429990) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13490069641) (lf 3539285) (lf 13490069641) (lf 13490069641)) (node (lf 15772115117) (lf 1117015860944044072) (lf 15772115117) (lf 15772115117)) (node (lf 129207314784459) (lf 8634085152666482901082) (lf 129207314784459) (lf 129207314784459)) (node (lf 8121000009) (lf 7969849198544423469064) (lf 8121000009) (lf 8121000009))) (node (node (lf 1204243) (lf 126450682626059) (lf 1204243) (lf 1204243)) (node (lf 105564995961004) (lf 1026926274868150324) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709085556881) (lf 891789700288266252) (lf 123709085556881) (lf 123709085556881)) (node (lf 1657385143260282928) (lf 8781343814799604269076) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 981886983818403986) (lf 7527091322972686172188) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12684992669) (lf 9150566945342316298294) (lf 12684992669) (lf 12684992669)) (node (lf 16711885001) (lf 1130525563267301412) (lf 16711885001) (lf 16711885001)) (node (lf 2056429) (lf 6125057710773940551712) (lf 2056429) (lf 2056429))) (node (node (lf 123708011454621) (lf 105557411659816) (lf 123708011454621) (lf 123708011454621)) (node (lf 15369609411) (lf 116561118134336) (lf 15369609411) (lf 15369609411)) (node (lf 123709890896033) (lf 5903624711100845686792) (lf 123709890896033) (lf 123709890896033)) (node (lf 3490077) (lf 891817192172601406) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3260721) (lf 8781623061066245931070) (lf 1106053)) (node (lf 55528357437477) (lf 12214255656) (lf 55528357437477) (lf 55528357437477)) (node (lf 12027736542807803314182) (lf 119860189937736) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15504007363) (lf 6493947543058389352456) (lf 15504007363) (lf 15504007363))) (node (node (lf 918828892453707908) (lf 3424613) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12685025453) (lf 8265006130714777223212) (lf 12685025453) (lf 12685025453)) (node (lf 15906480331) (lf 136354743648356) (lf 15906480331) (lf 15906480331)) (node (lf 15772442827) (lf 7305577262904345001996) (lf 15772442827) (lf 15772442827))) (node (node (lf 14295474325) (lf 1117009264881107028) (lf 14295474325) (lf 14295474325)) (node (lf 1499191) (lf 1117012562409111604) (lf 1499191) (lf 1499191)) (node (lf 48933972369429) (lf 137999849668630) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023651) (lf 855768595756695574) (lf 2023651) (lf 2023651))) (node (node (lf 103914386137229) (lf 8043645193033766928412) (lf 103914386137229) (lf 103914386137229)) (node (lf 864796144299327646) (lf 8412616119798322495546) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15101305051) (lf 1130517867491098672) (lf 15101305051) (lf 15101305051)) (node (lf 3260675) (lf 7305658340891777351716) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483134469) (lf 3277119) (lf 2483134469) (lf 2483134469)) (node (lf 56628540153895) (lf 954873077803057192) (lf 56628540153895) (lf 56628540153895)) (node (lf 4899528713) (lf 119860458373196) (lf 4899528713) (lf 4899528713)) (node (lf 6912794663) (lf 828752500516749320) (lf 6912794663) (lf 6912794663))) (node (node (lf 1433735) (lf 3424627) (lf 1433735) (lf 1433735)) (node (lf 4228243495) (lf 119858310889516) (lf 4228243495) (lf 4228243495)) (node (lf 7449731147) (lf 1130494775062216712) (lf 7449731147) (lf 7449731147)) (node (lf 15906676941) (lf 828752500785184780) (lf 15906676941) (lf 15906676941))) (node (node (lf 14563942537) (lf 16644104312) (lf 14563942537) (lf 14563942537)) (node (lf 855785096552530086) (lf 8412553067204515938358) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 135254830153938) (lf 1130514567479771162) (lf 135254830153938) (lf 135254830153938)) (node (lf 2007253) (lf 122058139484182) (lf 2007253) (lf 2007253))) (node (node (lf 10805829787) (lf 8486457122796149047324) (lf 10805829787) (lf 10805829787)) (node (lf 106115691323553) (lf 119859250413626) (lf 106115691323553) (lf 106115691323553)) (node (lf 1576312102422429726) (lf 1130522266477199422) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3195149) (lf 855785095410728998) (lf 3195149) (lf 3195149)))) (node (node (node (lf 581639) (lf 3342667) (lf 581639) (lf 581639)) (node (lf 26940786663433) (lf 1035944469373550632) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663051) (lf 119860995244116) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 7010555456314998652936) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436219409) (lf 3383707) (lf 5436219409) (lf 5436219409)) (node (lf 35737416622121) (lf 12214255668) (lf 35737416622121) (lf 35737416622121)) (node (lf 5436465225) (lf 137998104707084) (lf 5436465225) (lf 5436465225)) (node (lf 1076488969238724782) (lf 8781541968785162420236) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 87421711769747) (lf 9150359765465805717532) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819341499) (lf 109963377180726) (lf 12819341499) (lf 12819341499)) (node (lf 15101272265) (lf 1130514567882424352) (lf 15101272265) (lf 15101272265)) (node (lf 9445854497302812229816) (lf 7969741122048971030554) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10625756967207516209168) (lf 128653330300956) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1663171) (lf 9150485886046581620800) (lf 1663171) (lf 1663171)) (node (lf 1585320401457250336) (lf 1130534363252768862) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227927) (lf 8781623047872106397734) (lf 3227927) (lf 3227927)))) (node (node (node (lf 614411) (lf 3342681) (lf 614411) (lf 614411)) (node (lf 15772115107) (lf 1117018059967332392) (lf 15772115107) (lf 15772115107)) (node (lf 981897982156300482) (lf 125358956118106) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 598057) (lf 7969885227341442498568) (lf 598057) (lf 598057))) (node (node (lf 10403094675) (lf 123151745187851) (lf 10403094675) (lf 10403094675)) (node (lf 105564995944592) (lf 954873077803057204) (lf 105564995944592) (lf 105564995944592)) (node (lf 941365585509941392) (lf 936825696562053132) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 974947) (lf 828753600833699860) (lf 974947) (lf 974947))) (node (node (lf 18143888236557) (lf 8412535038512355262492) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356244527) (lf 125356540198966) (lf 35738356244527) (lf 35738356244527)) (node (lf 50033349713947) (lf 134702523793446) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105581) (lf 828753601639006240) (lf 2105581) (lf 2105581))) (node (node (lf 1335331) (lf 119852807651368) (lf 1335331) (lf 1335331)) (node (lf 15369674953) (lf 119859653066816) (lf 15369674953) (lf 15369674953)) (node (lf 9445746397716005191888) (lf 7010429355525432049672) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3244321) (lf 936857586492899398) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 90117) (lf 3195173) (lf 999910180299456586) (lf 90117)) (node (lf 1351843) (lf 426024) (lf 1351843) (lf 1351843)) (node (lf 15369609349) (lf 125357211287616) (lf 15369609349) (lf 15369609349)) (node (lf 9445746396616225063072) (lf 8191020976244990836744) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 81000834017446539126980612) (lf 3490139) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 128655344124066) (lf 1117021358502264872) (lf 128655344124066) (lf 128655344124066)) (node (lf 1679437) (lf 136354072559706) (lf 1679437) (lf 1679437)) (node (lf 61030076801099) (lf 8781587002582412951560) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 945853788618653843) (lf 864793392096739386) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 12550856883) (lf 13422362676) (lf 12550856883) (lf 12550856883)) (node (lf 6107603027) (lf 137998641578004) (lf 6107603027) (lf 6107603027)) (node (lf 1007667) (lf 936849887495585812) (lf 1007667) (lf 1007667))) (node (node (lf 1279039888305635340) (lf 7084387479601361141788) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11732417495893935505438) (lf 7379562422871689527354) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122610379350219) (lf 1130514568285077542) (lf 122610379350219) (lf 122610379350219)) (node (lf 1941693) (lf 855785095008075808) (lf 1941693) (lf 1941693)))) (node (node (node (lf 1335431) (lf 3473717) (lf 8781587036667273412678) (lf 1335431)) (node (lf 125905692565667) (lf 1053944574500093992) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007486189767) (lf 9150611991234194735176) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876069) (lf 7969687068957837836296) (lf 1876069) (lf 1876069))) (node (node (lf 385035) (lf 3228009) (lf 385035) (lf 385035)) (node (lf 103915728511141) (lf 8633977040986658373676) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323533) (lf 137999850315814) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315742797) (lf 8781316788803793485836) (lf 7315742797) (lf 7315742797))) (node (node (lf 1252017190627065862) (lf 1117015860944044043) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 65425170161687) (lf 15033172020) (lf 65425170161687) (lf 65425170161687)) (node (lf 14295916693) (lf 138002265882646) (lf 14295916693) (lf 14295916693)) (node (lf 2056371) (lf 972865486348091414) (lf 2056371) (lf 2056371))) (node (node (lf 1302559) (lf 105563585773596) (lf 1302559) (lf 1302559)) (node (lf 35738356162593) (lf 8412634134196832010298) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101305037) (lf 138001998348358) (lf 15101305037) (lf 15101305037)) (node (lf 3449251) (lf 828759099465662500) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1122437) (lf 3440961) (lf 1122437) (lf 1122437)) (node (lf 88859811120685952352403462) (lf 1117002666804314152) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027399367) (lf 8634103159368411021388) (lf 14027399367) (lf 14027399367)) (node (lf 131407143526567) (lf 8191093033839028895752) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 927837191354318982) (lf 3506553) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12819243183) (lf 125355869110316) (lf 12819243183) (lf 12819243183)) (node (lf 14027448519) (lf 1103490769484300296) (lf 14027448519) (lf 14027448519)) (node (lf 7449960551) (lf 8781397853597086302220) (lf 7449960551) (lf 7449960551))) (node (node (lf 118759605141652) (lf 864776894657396764) (lf 118759605141652) (lf 118759605141652)) (node (lf 1107989974220161190) (lf 7379562420672666271798) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332287332425) (lf 1130493677161185312) (lf 53332287332425) (lf 53332287332425)) (node (lf 16712130791) (lf 972888576092618774) (lf 16712130791) (lf 16712130791))) (node (node (lf 14966841503) (lf 8412724189696705167388) (lf 14966841503) (lf 14966841503)) (node (lf 141300197695665) (lf 9150611983537613340730) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101321375) (lf 1103500669249847366) (lf 15101321375) (lf 15101321375)) (node (lf 3162383) (lf 999900283486847014) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740061023700435124228) (lf 3244369) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 2751766537) (lf 1026940568519524392) (lf 2751766537) (lf 2751766537)) (node (lf 99739700883462732043010058) (lf 8634103163766457532500) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 991335) (lf 855785093397463048) (lf 991335) (lf 991335))) (node (node (lf 10805715081) (lf 864776894657298439) (lf 10805715081) (lf 10805715081)) (node (lf 35737416605713) (lf 1026922976333217844) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510223433) (lf 1130494775330652172) (lf 6510223433) (lf 6510223433)) (node (lf 7449976881) (lf 720657306387398676) (lf 7449976881) (lf 7449976881))) (node (node (lf 120409073885339) (lf 1035913683047710748) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550824091) (lf 112162400469046) (lf 12550824091) (lf 12550824091)) (node (lf 2040025) (lf 792723702625468452) (lf 2040025) (lf 2040025)) (node (lf 1007675) (lf 999900282681540634) (lf 1007675) (lf 1007675))) (node (node (lf 15100813471) (lf 1008900880973791272) (lf 15100813471) (lf 15100813471)) (node (lf 15235342531) (lf 8633995066380284166208) (lf 15235342531) (lf 15235342531)) (node (lf 123710025179345) (lf 7010393326728413020168) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195163) (lf 7674737344151785357360) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 155659) (lf 3309863) (lf 999917876880851032) (lf 155659)) (node (lf 12013854883) (lf 918834384642424872) (lf 12013854883) (lf 12013854883)) (node (lf 1026932878649868420) (lf 136352327729216) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 7181492323) (lf 792708304429301768) (lf 7181492323) (lf 7181492323))) (node (node (lf 112711552868493) (lf 3318163) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926672416781) (lf 918828887084269612) (lf 59926672416781) (lf 59926672416781)) (node (lf 12249124497688531386380) (lf 9150621011627589025888) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13355992207901063921738) (lf 5682263784414951669772) (lf 13355992207901063921738) (lf 13355992207901063921738))) (node (node (lf 46732801122309) (lf 12885426187) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550824083) (lf 1117004865827602484) (lf 12550824083) (lf 12550824083)) (node (lf 14295916691) (lf 792714906532446228) (lf 14295916691) (lf 14295916691)) (node (lf 111830139851395718072385586) (lf 7453376399873705295892) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88521223397517) (lf 8412553052910864777244) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691405487) (lf 8412580091001303466042) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610245066907) (lf 1130525563401519142) (lf 122610245066907) (lf 122610245066907)) (node (lf 17249018049) (lf 972878685319921696) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1597603) (lf 3408183) (lf 1597603) (lf 1597603)) (node (lf 125355399856260) (lf 918839882200645672) (lf 125355399856260) (lf 125355399856260)) (node (lf 8486430125394151096454) (lf 9150639012831959007304) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369789605) (lf 6493974564656153624584) (lf 15369789605) (lf 15369789605))) (node (node (lf 647215) (lf 3506539) (lf 647215) (lf 647215)) (node (lf 130304007577741) (lf 8412634126500250615852) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 138003608412254) (lf 1695823) (lf 1695823)) (node (lf 892973) (lf 7010456379322219577356) (lf 892973) (lf 892973))) (node (node (lf 10805747849) (lf 15301927012) (lf 10805747849) (lf 10805747849)) (node (lf 105015777091763) (lf 1117021358502264884) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564352199) (lf 1130491477735243802) (lf 14564352199) (lf 14564352199)) (node (lf 9224480056518695862450) (lf 101166210138134) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6375612447) (lf 8633977032190565351452) (lf 6375612447) (lf 6375612447)) (node (lf 175926222913568) (lf 8265096210403906191418) (lf 175926222913568) (lf 175926222913568)) (node (lf 14832738461) (lf 138004682702958) (lf 14832738461) (lf 14832738461)) (node (lf 3178761) (lf 8781442902787499622436) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074183301) (lf 3162439) (lf 11074183301) (lf 11074183301)) (node (lf 1035923583015338118) (lf 1026932871938015272) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912455614601) (lf 9150621000632472748108) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407143297191) (lf 7010510420318724866056) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288473613) (lf 3375485) (lf 3288473613) (lf 3288473613)) (node (lf 1958063) (lf 136350985551916) (lf 1958063) (lf 1958063)) (node (lf 14966972619) (lf 1130522262853320712) (lf 14966972619) (lf 14966972619)) (node (lf 7449927727) (lf 936849886958714892) (lf 7449927727) (lf 7449927727))) (node (node (lf 50029859676187) (lf 1008892084880736284) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711688377) (lf 105565330604086) (lf 16711688377) (lf 16711688377)) (node (lf 1549291054346960968) (lf 138001058627616) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 16577781943) (lf 7010483408616565243930) (lf 16577781943) (lf 16577781943))) (node (node (lf 35736342732817) (lf 123155772080156) (lf 35736342732817) (lf 35736342732817)) (node (lf 9445602264933595545760) (lf 9150639005135377612858) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1843297) (lf 1130522267282505802) (lf 1843297) (lf 1843297)) (node (lf 3293455) (lf 7674737338654227218470) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9740205152083120300038) (lf 3424597) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 15772016813) (lf 1026943867054456872) (lf 15772016813) (lf 15772016813)) (node (lf 120410416455883) (lf 126458065109076) (lf 120410416455883) (lf 120410416455883)) (node (lf 991333) (lf 972878683709308936) (lf 991333) (lf 991333))) (node (node (lf 14027071633) (lf 10470088732) (lf 14027071633) (lf 14027071633)) (node (lf 91880723694654925561987088) (lf 918839882200645684) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123709085573325) (lf 138001058463756) (lf 123709085573325) (lf 123709085573325)) (node (lf 892977) (lf 7305604288900155785236) (lf 892977) (lf 892977))) (node (node (lf 837756402579759250) (lf 6863008536317934354460) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12685107357) (lf 8265123229802647207990) (lf 12685107357) (lf 12685107357)) (node (lf 16711885013) (lf 1130512369127571492) (lf 16711885013) (lf 16711885013)) (node (lf 1007725) (lf 7969903251635556663322) (lf 1007725) (lf 1007725))) (node (node (lf 15100813469) (lf 11543085096) (lf 15100813469) (lf 15100813469)) (node (lf 14295834819) (lf 8412670166292385923136) (lf 14295834819) (lf 14295834819)) (node (lf 123710025113761) (lf 7969624018563054534664) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375389) (lf 7969930285327948841008) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548883) (lf 3522861) (lf 7969930293024530235454) (lf 548883)) (node (lf 1351717) (lf 1035927976698888232) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 9150539933640156676168) (lf 1630279) (lf 1630279)) (node (lf 15369789635) (lf 936823494652641288) (lf 15369789635) (lf 15369789635))) (node (node (lf 774704907479523460) (lf 3490145) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1351139264859242508) (lf 100067101294636) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 121510062301387) (lf 126459138850916) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407411962059) (lf 6493920523659648335884) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14295408787) (lf 13422362635) (lf 14295408787) (lf 14295408787)) (node (lf 1387172460461703188) (lf 14227767348) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14698569923) (lf 137999044263958) (lf 14698569923) (lf 14698569923)) (node (lf 2007251) (lf 7969930269934786052116) (lf 2007251) (lf 2007251))) (node (node (lf 88521223348365) (lf 7379562406379015110684) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911309471) (lf 105565599039546) (lf 105015911309471) (lf 105015911309471)) (node (lf 9224371956933029609626) (lf 1130507971886301232) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195139) (lf 7969885240535582031904) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 1409359877) (lf 1409359877)) (node (lf 30239321546787) (lf 1035933474257109032) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535120453641) (lf 8634031101774372962380) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927779) (lf 7969714090555602108424) (lf 7449927779) (lf 7449927779))) (node (node (lf 1433745) (lf 3482023) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 8634031084182186917932) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 1130488177992351752) (lf 7449747535) (lf 7449747535)) (node (lf 15906726117) (lf 7010483400919983849484) (lf 15906726117) (lf 15906726117))) (node (node (lf 14563844233) (lf 15435874315) (lf 14563844233) (lf 14563844233)) (node (lf 135802102669479) (lf 7379535399074901999670) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577716423) (lf 138001058578458) (lf 16577716423) (lf 16577716423)) (node (lf 958517) (lf 108863999754262) (lf 958517) (lf 958517))) (node (node (lf 4228112407) (lf 9150503880653881835548) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389105) (lf 116560715481146) (lf 106115691389105) (lf 106115691389105)) (node (lf 12913153249393756454942) (lf 936853183950094398) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293449) (lf 7010555472807673069606) (lf 3293449) (lf 3293449)))) (node (node (node (lf 73735) (lf 3293511) (lf 73735) (lf 73735)) (node (lf 26940786663461) (lf 981901273039798312) (lf 26940786663461) (lf 26940786663461)) (node (lf 14564270217) (lf 136353133035596) (lf 14564270217) (lf 14564270217)) (node (lf 1071983720075411622) (lf 8191102041038283653128) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5435957257) (lf 3473789) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 981884780365135924) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 1103463281961631756) (lf 16040845519) (lf 16040845519)) (node (lf 131407411994799) (lf 7453376395475658784780) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 85231410240267290920763402) (lf 10469310492) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414197357364863026) (lf 8486403093894271664182) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 14564368585) (lf 1103490771094913056) (lf 14564368585) (lf 14564368585)) (node (lf 141303956299993) (lf 7305649328194964455450) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10625756950164884652048) (lf 9150620974244193681436) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1597507) (lf 7822320312737077985344) (lf 1597507) (lf 1597507)) (node (lf 53332287299617) (lf 1130525566220091472) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326229) (lf 8781559997477323096102) (lf 3326229) (lf 3326229)))) (node (node (node (lf 900799099506311300) (lf 3178841) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12550791331) (lf 15033172008) (lf 12550791331) (lf 12550791331)) (node (lf 129207314800843) (lf 9150593986731289870426) (lf 129207314800843) (lf 129207314800843)) (node (lf 8120999977) (lf 8781505937789120135176) (lf 8120999977) (lf 8120999977))) (node (node (lf 1543675923) (lf 1105960) (lf 1543675923) (lf 1543675923)) (node (lf 97318457409680) (lf 1053947873035026484) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709085524113) (lf 1130512367516958732) (lf 123709085524113) (lf 123709085524113)) (node (lf 958563) (lf 7010483405318030360596) (lf 958563) (lf 958563))) (node (node (lf 981886983952621714) (lf 7822239228152575868956) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 864795044787617948) (lf 119858981978166) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1794139) (lf 1130534359360454692) (lf 1794139) (lf 1794139)) (node (lf 2056413) (lf 6493992592248802672672) (lf 2056413) (lf 2056413))) (node (node (lf 15100813457) (lf 109955995041832) (lf 15100813457) (lf 15100813457)) (node (lf 15369674947) (lf 8265123235300205346880) (lf 15369674947) (lf 15369674947)) (node (lf 141302345441489) (lf 6124985639985762959368) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522845) (lf 909831590682116158) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204357) (lf 3309873) (lf 7969903275824812474438) (lf 1204357)) (node (lf 55528894308389) (lf 864793387331960872) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736546106405347334) (lf 9150593976835685220424) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15504007331) (lf 828747002958528520) (lf 15504007331) (lf 15504007331))) (node (node (lf 253969) (lf 3457381) (lf 253969) (lf 253969)) (node (lf 11879686285) (lf 8412580083304722071596) (lf 11879686285) (lf 11879686285)) (node (lf 13758980237) (lf 128658296356966) (lf 13758980237) (lf 13758980237)) (node (lf 9224444023324234498250) (lf 7453151215494289850380) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 14295408773) (lf 14227767303) (lf 14295408773) (lf 14295408773)) (node (lf 34638307680295) (lf 14630469684) (lf 34638307680295) (lf 34638307680295)) (node (lf 1531287650886656082) (lf 138000520839190) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 2023635) (lf 891797393312530454) (lf 2023635) (lf 2023635))) (node (node (lf 8117414157133615939732) (lf 8265006121918684200988) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 864796144299262110) (lf 8486403096093294919738) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14832853205) (lf 1130525564072607792) (lf 14832853205) (lf 14832853205)) (node (lf 3285391) (lf 7674593222366639472676) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 3309887) (lf 2483200005) (lf 2483200005)) (node (lf 56628540203047) (lf 1008916274136809512) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973352521) (lf 8634085144969901506636) (lf 5973352521) (lf 5973352521)) (node (lf 61029808365607) (lf 7010501413119470108680) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1695879) (lf 3252619) (lf 1695879) (lf 1695879)) (node (lf 7449468967) (lf 8634085127377715462188) (lf 7449468967) (lf 7449468967)) (node (lf 6375989319) (lf 1130500272620437512) (lf 6375989319) (lf 6375989319)) (node (lf 15906676909) (lf 7969732107153134878732) (lf 15906676909) (lf 15906676909))) (node (node (lf 14564139169) (lf 774704900767809564) (lf 14564139169) (lf 14564139169)) (node (lf 9076653869361651925158) (lf 8486340043499488362550) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135254427451590) (lf 1130517866014703642) (lf 135254427451590) (lf 135254427451590)) (node (lf 2023543) (lf 891817184522125334) (lf 2023543) (lf 2023543))) (node (node (lf 12819112095) (lf 9150539909450900865052) (lf 12819112095) (lf 12819112095)) (node (lf 141300197744801) (lf 8412724206189379584058) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101321435) (lf 1130525565012131902) (lf 15101321435) (lf 15101321435)) (node (lf 3244301) (lf 891813892429758502) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122439) (lf 3457357) (lf 1122439) (lf 1122439)) (node (lf 3288670247) (lf 1053958868151468072) (lf 3288670247) (lf 3288670247)) (node (lf 50032947060803) (lf 8412724220483030745172) (lf 50032947060803) (lf 50032947060803)) (node (lf 843877) (lf 7305703361494888349704) (lf 843877) (lf 843877))) (node (node (lf 9731940489) (lf 9060024331) (lf 9731940489) (lf 9731940489)) (node (lf 3288719401) (lf 864793387331960884) (lf 3288719401) (lf 3288719401)) (node (lf 6510223439) (lf 693631316683603980) (lf 6510223439) (lf 6510223439)) (node (lf 131407344681134) (lf 7969903243938975268876) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 102815008792731) (lf 819740897712701468) (lf 102815008792731) (lf 102815008792731)) (node (lf 105016045559963) (lf 8043699250522946633782) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711950553) (lf 1130517866417356832) (lf 16711950553) (lf 16711950553)) (node (lf 1121531563521802424) (lf 7305703371390492999706) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10805829789) (lf 136349911810076) (lf 10805829789) (lf 10805829789)) (node (lf 1728707) (lf 109964048269376) (lf 1728707) (lf 1728707)) (node (lf 1585320401054597152) (lf 5460866824533992112136) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3277079) (lf 936849889374634032) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1155085) (lf 3359067) (lf 1155085) (lf 1155085)) (node (lf 102266259734690) (lf 15301640232) (lf 102266259734690) (lf 102266259734690)) (node (lf 1053955576194228418) (lf 9150621008329054142554) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 8120770601) (lf 8191246156226359771144) (lf 8120770601) (lf 8120770601))) (node (node (lf 12013707411) (lf 1105972) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 981894675969933364) (lf 1466419) (lf 1466419)) (node (lf 1008921229322190992) (lf 1130517865075179532) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974931) (lf 7305658332095684329492) (lf 974931) (lf 974931))) (node (node (lf 15944730714125) (lf 8486322014807327686684) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244511) (lf 8634112154473037873206) (lf 35738356244511) (lf 35738356244511)) (node (lf 12765696389844703002698) (lf 101166210834470) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2105565) (lf 7305658338692754096160) (lf 2105565) (lf 2105565))) (node (node (lf 2617548835) (lf 123151745187880) (lf 2617548835) (lf 2617548835)) (node (lf 14295834757) (lf 9150593972437638709312) (lf 14295834757) (lf 14295834757)) (node (lf 8302034753247350751392) (lf 7305577260705321746440) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3277089) (lf 972886383511928902) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 155653) (lf 3162407) (lf 972891881070067792) (lf 155653)) (node (lf 12013838499) (lf 837769590141796392) (lf 12013838499) (lf 12013838499)) (node (lf 15369674885) (lf 9150620994035402981440) (lf 15369674885) (lf 15369674885)) (node (lf 1859683) (lf 693629111150755848) (lf 1859683) (lf 1859683))) (node (node (lf 81000834017453136196747268) (lf 3162463) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1417261) (lf 15704342568) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 8634103170363527299168) (lf 44535388921869) (lf 44535388921869)) (node (lf 109412288176133265261609034) (lf 8191327221019652587528) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1220629) (lf 954865384644313146) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 1008918473160097844) (lf 12282388643) (lf 12282388643)) (node (lf 1745107) (lf 1130488178797658132) (lf 1745107) (lf 1745107)) (node (lf 811091) (lf 972878684514615316) (lf 811091) (lf 811091))) (node (node (lf 1279038238836817932) (lf 7527109337371195686940) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11732417495893667069982) (lf 7527136375461634375738) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610379350171) (lf 936839990213214246) (lf 122610379350171) (lf 122610379350171)) (node (lf 1810621) (lf 891813892027105312) (lf 1810621) (lf 1810621)))) (node (node (node (lf 1597575) (lf 3506485) (lf 8191327255104513048646) (lf 1597575)) (node (lf 125905692565637) (lf 1116994970222805032) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503794375) (lf 125357748158536) (lf 15503794375) (lf 15503794375)) (node (lf 7315693605) (lf 8781343808202534502408) (lf 7315693605) (lf 7315693605))) (node (node (lf 385031) (lf 3359083) (lf 385031) (lf 385031)) (node (lf 97318390243469) (lf 109962706092076) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832738445) (lf 138000521404464) (lf 14832738445) (lf 14832738445)) (node (lf 7315742765) (lf 855760899175268364) (lf 7315742765) (lf 7315742765))) (node (node (lf 1252030384766599174) (lf 15033171975) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 11437512784544503578662) (lf 1117018059967332404) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564368533) (lf 138002668584982) (lf 14564368533) (lf 14564368533)) (node (lf 1859795) (lf 792723697592205334) (lf 1859795) (lf 1859795))) (node (node (lf 2214846491) (lf 7822320292945868685340) (lf 2214846491) (lf 2214846491)) (node (lf 175926223028272) (lf 9150503897146556252218) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101304989) (lf 138002266783818) (lf 15101304989) (lf 15101304989)) (node (lf 3482023) (lf 7010555471708161441828) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 10000375941) (lf 10000375941)) (node (lf 127005875298467) (lf 13422362664) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564270279) (lf 9150611993433217990732) (lf 14564270279) (lf 14564270279)) (node (lf 127008828350631) (lf 8781388844198808289288) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187857) (lf 3539321) (lf 1187857) (lf 1187857)) (node (lf 16040468655) (lf 126455380754476) (lf 16040468655) (lf 16040468655)) (node (lf 14966989007) (lf 1130512367248523272) (lf 14966989007) (lf 14966989007)) (node (lf 7449960527) (lf 7969786150348663422988) (lf 7449960527) (lf 7449960527))) (node (node (lf 118759605043336) (lf 900805692213231644) (lf 118759605043336) (lf 118759605043336)) (node (lf 12953526455) (lf 7527136373262611120182) (lf 12953526455) (lf 12953526455)) (node (lf 66526963769429) (lf 1130494776672829472) (lf 66526963769429) (lf 66526963769429)) (node (lf 2040055) (lf 972891874627551254) (lf 2040055) (lf 2040055))) (node (node (lf 999903581619609754) (lf 8486511165991677591580) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 141300197695649) (lf 125356808634426) (lf 141300197695649) (lf 141300197695649)) (node (lf 14967070927) (lf 1130525565549002822) (lf 14967070927) (lf 14967070927)) (node (lf 3211535) (lf 1071957877524906022) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9740205138888510980100) (lf 3342673) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288670217) (lf 1035947767908483112) (lf 3288670217) (lf 3288670217)) (node (lf 99740291179273090748661770) (lf 9150611997831264501844) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 843849) (lf 891813890416492552) (lf 843849) (lf 843849))) (node (node (lf 11879456905) (lf 900805696441352220) (lf 11879456905) (lf 11879456905)) (node (lf 4362477613) (lf 1116994970222805044) (lf 4362477613) (lf 4362477613)) (node (lf 53331750363153) (lf 792710508485935116) (lf 53331750363153) (lf 53331750363153)) (node (lf 909393) (lf 891794094777614356) (lf 909393) (lf 909393))) (node (node (lf 120407194820755) (lf 1053928081825628188) (lf 120407194820755) (lf 120407194820755)) (node (lf 9224227824150620029082) (lf 8265096208204882935862) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136904298930389) (lf 1130500274499485732) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056427) (lf 7305766421785276301338) (lf 2056427) (lf 2056427))) (node (node (lf 123708011454623) (lf 1026915279751708712) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161633475) (lf 9150503900445091135552) (lf 14161633475) (lf 14161633475)) (node (lf 141302345490649) (lf 7305541231908302716936) (lf 141302345490649) (lf 141302345490649)) (node (lf 3244315) (lf 7969885249331675054128) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 286731) (lf 3391789) (lf 7674737351848366751806) (lf 286731)) (node (lf 15235080355) (lf 954863182198259752) (lf 15235080355) (lf 15235080355)) (node (lf 1026937276696379524) (lf 8486421118188385828936) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 7181459523) (lf 101164196741128) (lf 7181459523) (lf 7181459523))) (node (node (lf 95118293049477) (lf 3342687) (lf 95118293049477) (lf 95118293049477)) (node (lf 59926403915789) (lf 1053936877918650412) (lf 59926403915789) (lf 59926403915789)) (node (lf 1495254455082893324) (lf 128657893703776) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 131407546245347) (lf 5903624713299868942348) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 10182836931262867980292) (lf 954873081225707592) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 837769598262853778) (lf 13690830900) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1794259) (lf 1130507970007253012) (lf 1794259) (lf 1794259)) (node (lf 2023669) (lf 7674737328758622568468) (lf 2023669) (lf 2023669))) (node (node (lf 103914654638235) (lf 8633913981795782049820) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691405471) (lf 8486367067296275890234) (lf 106115691405471) (lf 106115691405471)) (node (lf 122610245001371) (lf 1130534359494672422) (lf 122610245001371) (lf 122610245001371)) (node (lf 17248821441) (lf 999900283084193824) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 873787397950718084) (lf 3522871) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1026915284114751620) (lf 954868679756480552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 128656283091016) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 828750301493461000) (lf 15906676901) (lf 15906676901))) (node (node (lf 81605370723245044590002182) (lf 3285391) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130303739076749) (lf 8633995055385167888428) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465227) (lf 1130480481410842632) (lf 5436465227) (lf 5436465227)) (node (lf 7315693645) (lf 7305604284502109274124) (lf 7315693645) (lf 7315693645))) (node (node (lf 12416458901) (lf 15301640203) (lf 12416458901) (lf 12416458901)) (node (lf 101717107957927) (lf 15704342580) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967054535) (lf 1130493676758532122) (lf 14967054535) (lf 14967054535)) (node (lf 991349) (lf 855775192826560534) (lf 991349) (lf 991349))) (node (node (lf 2080595991) (lf 9150485866255372320796) (lf 2080595991) (lf 2080595991)) (node (lf 106115691421881) (lf 8412670162993851039802) (lf 106115691421881) (lf 106115691421881)) (node (lf 1826911) (lf 891817187676307518) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 7969849213937586257956) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1220741) (lf 3211591) (lf 1220741) (lf 1220741)) (node (lf 1035927981061849222) (lf 1053954470104891432) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502125705) (lf 126457528238156) (lf 119310502125705) (lf 119310502125705)) (node (lf 135805189808295) (lf 7305658325498614562824) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5435957261) (lf 3391869) (lf 5435957261) (lf 5435957261)) (node (lf 12819226791) (lf 900819985864507444) (lf 12819226791) (lf 12819226791)) (node (lf 16040714443) (lf 1130525561388253192) (lf 16040714443) (lf 16040714443)) (node (lf 61030076833871) (lf 972878683977744396) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 50029725442067) (lf 1026906483658653724) (lf 50029725442067) (lf 50029725442067)) (node (lf 136352328261814) (lf 7527172402059630149686) (lf 136352328261814) (lf 136352328261814)) (node (lf 1549304248956297288) (lf 855771898385514528) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 2023607) (lf 7305631313796454940698) (lf 2023607) (lf 2023607))) (node (node (lf 53330676293661) (lf 8634103132980131954716) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602264933595480224) (lf 128655343566906) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 53332690018385) (lf 1130525565817438282) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326223) (lf 7969885243834116915238) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9731907717) (lf 3473749) (lf 9731907717) (lf 9731907717)) (node (lf 12550774947) (lf 1035951066443415592) (lf 12550774947) (lf 12550774947)) (node (lf 129206509478091) (lf 128657088397396) (lf 129206509478091) (lf 129206509478091)) (node (lf 827465) (lf 999900281473581064) (lf 827465) (lf 827465))) (node (node (lf 14027202705) (lf 112159246352424) (lf 14027202705) (lf 14027202705)) (node (lf 106114751766673) (lf 981890277923356724) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085573321) (lf 855760903269236748) (lf 123709085573321) (lf 123709085573321)) (node (lf 7315529777) (lf 7674539170375017906196) (lf 7315529777) (lf 7315529777))) (node (node (lf 981871590655615122) (lf 7084369465202851627036) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953559213) (lf 8486484158687564480566) (lf 12953559213) (lf 12953559213)) (node (lf 15101272265) (lf 1130514568150859812) (lf 15101272265) (lf 15101272265)) (node (lf 208915397509228) (lf 8191327230915257237530) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 106113677893777) (lf 100059182432296) (lf 106113677893777) (lf 106113677893777)) (node (lf 15369576643) (lf 8634031095177303195712) (lf 15369576643) (lf 15369576643)) (node (lf 141302345490593) (lf 666607513118081032) (lf 141302345490593) (lf 141302345490593)) (node (lf 3440925) (lf 8191327243009885143088) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548899) (lf 3178801) (lf 8781587032269226901566) (lf 548899)) (node (lf 29140078338083) (lf 1053942375476805672) (lf 29140078338083) (lf 29140078338083)) (node (lf 12027628456416746422278) (lf 116561655005256) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15369789603) (lf 972852292208476168) (lf 15369789603) (lf 15369789603))) (node (node (lf 918820095555379332) (lf 3514795) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11068532859376786243596) (lf 9150422824656682041388) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114912724082829) (lf 9150639028225121796196) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943843) (lf 828743704692031500) (lf 16040943843) (lf 16040943843))) (node (node (lf 117108525670547) (lf 981901276059746388) (lf 117108525670547) (lf 117108525670547)) (node (lf 11363716796102272647188) (lf 1008926169741606964) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14698569875) (lf 137999446966294) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 8781623037976501747732) (lf 2007219) (lf 2007219))) (node (node (lf 103914654638221) (lf 7527136358968959959068) (lf 103914654638221) (lf 103914654638221)) (node (lf 7084410014100092207262) (lf 7822320309438543102010) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 9224362949183415074970) (lf 1130512369932877872) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227907) (lf 6494001601647080685604) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483101701) (lf 3522875) (lf 2483101701) (lf 2483101701)) (node (lf 30239724216359) (lf 1116998268757737512) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973286983) (lf 9150539935839179931724) (lf 5973286983) (lf 5973286983)) (node (lf 7449927751) (lf 6125057697579801018376) (lf 7449927751) (lf 7449927751))) (node (node (lf 1695889) (lf 3359091) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 9150539918246993887276) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 1130491476527284232) (lf 5302214727) (lf 5302214727)) (node (lf 15906726093) (lf 7305631306099873546252) (lf 15906726093) (lf 15906726093))) (node (node (lf 14564139157) (lf 15704342535) (lf 14564139157) (lf 14564139157)) (node (lf 105015642841255) (lf 7822257256844736544822) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108007568621060294) (lf 1130507970409906202) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2040053) (lf 114361557975062) (lf 2040053) (lf 2040053))) (node (node (lf 6375596055) (lf 112160655638556) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389089) (lf 8265123232001670463546) (lf 106115691389089) (lf 106115691389089)) (node (lf 12913153249393756454942) (lf 1130517868430622782) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326217) (lf 7305703377987562766374) (lf 3326217) (lf 3326217)))) (node (node (node (lf 188423) (lf 3342663) (lf 188423) (lf 188423)) (node (lf 22542605918217) (lf 1008922871206674472) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311039013001) (lf 8412697198885266473044) (lf 119311039013001) (lf 119311039013001)) (node (lf 1108012517094375590) (lf 8781397851398063046664) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 3288604689) (lf 3506557) (lf 3288604689) (lf 3288604689)) (node (lf 26941189365801) (lf 1008906378532012084) (lf 26941189365801) (lf 26941189365801)) (node (lf 8781650092566125297862) (lf 666609718919331852) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131407344877774) (lf 7674737324360576057356) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 85232590831888008332066826) (lf 774704901304713244) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11585104751532957909018) (lf 8633977046484216512566) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16711885013) (lf 891800695404544032) (lf 16711885013) (lf 16711885013)) (node (lf 1153058410315284696) (lf 828753601236353050) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 87046201075363972919820304) (lf 126454307012636) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5033746499) (lf 8265042170506912530496) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457315920) (lf 1130534362313244752) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162391) (lf 8781587019075087368230) (lf 3162391) (lf 3162391)))) (node (node (node (lf 106507) (lf 3227993) (lf 106507) (lf 106507)) (node (lf 15772016803) (lf 1035953265466703912) (lf 15772016803) (lf 15772016803)) (node (lf 129207314768067) (lf 123159932829786) (lf 129207314768067) (lf 129207314768067)) (node (lf 991305) (lf 7453376393276635529224) (lf 991305) (lf 991305))) (node (node (lf 1812111379) (lf 954857688062918700) (lf 1812111379) (lf 1812111379)) (node (lf 864788446912544912) (lf 1116998268757737524) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229322191048) (lf 1130514566540247052) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 958547) (lf 7305631310497920057364) (lf 958547) (lf 958547))) (node (node (lf 1286173) (lf 8043600157037493141532) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 9150593966940080570422) (lf 1564735) (lf 1564735)) (node (lf 52232909905947) (lf 1130500274633703462) (lf 52232909905947) (lf 52232909905947)) (node (lf 2056381) (lf 7305649331493499338784) (lf 2056381) (lf 2056381))) (node (node (lf 15101075617) (lf 112155286732840) (lf 15101075617) (lf 15101075617)) (node (lf 14295867593) (lf 8412697187890150195264) (lf 14295867593) (lf 14295867593)) (node (lf 123709622460577) (lf 6493920521460625080328) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178785) (lf 936853188446388286) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 8781560015069509140550) (lf 1335429)) (node (lf 55528894341157) (lf 918836583665713192) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736546106338197510) (lf 123158724870216) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772442819) (lf 7010456377123196321800) (lf 15772442819) (lf 15772442819))) (node (node (lf 385041) (lf 3506533) (lf 385041) (lf 385041)) (node (lf 12684992677) (lf 9150449846254446313516) (lf 12684992677) (lf 12684992677)) (node (lf 14832771277) (lf 136354877866086) (lf 14832771277) (lf 14832771277)) (node (lf 1941613) (lf 7674512144379207122956) (lf 1941613) (lf 1941613))) (node (node (lf 117108525670533) (lf 14228185172) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638307680279) (lf 1026943867054456884) (lf 34638307680279) (lf 34638307680279)) (node (lf 12544308436063486623764) (lf 16845832214) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023603) (lf 972862187813158934) (lf 2023603) (lf 2023603))) (node (node (lf 8117414157133615939724) (lf 8412580074508629049372) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 864796144030826654) (lf 9150485882748046737466) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832853197) (lf 1130534360165761072) (lf 14832853197) (lf 14832853197)) (node (lf 3318163) (lf 7969741127546529169444) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 9463472261) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 1026930672914726952) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933703852041) (lf 9150593979034708475980) (lf 48933703852041) (lf 48933703852041)) (node (lf 65428391780391) (lf 7305649318299359805448) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 1433759) (lf 3408249) (lf 1433759) (lf 1433759)) (node (lf 7449600047) (lf 123156845821996) (lf 7449600047) (lf 7449600047)) (node (lf 7449731143) (lf 134702523547656) (lf 7449731143) (lf 7449731143)) (node (lf 15906480301) (lf 6494001588452941152268) (lf 15906480301) (lf 15906480301))) (node (node (lf 14564139145) (lf 85765396955164) (lf 14564139145) (lf 14564139145)) (node (lf 1107989974287311026) (lf 8633913996089433210934) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 135254830153926) (lf 1130522264061280282) (lf 135254830153926) (lf 135254830153926)) (node (lf 8121147495) (lf 972881979022753814) (lf 8121147495) (lf 8121147495))) (node (node (lf 14966595743) (lf 116558702215196) (lf 14966595743) (lf 14966595743)) (node (lf 106115557171377) (lf 9150593969139103825978) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025195727) (lf 1130534361105285182) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260685) (lf 909828290939273254) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1368199) (lf 3490125) (lf 1368199) (lf 1368199)) (node (lf 2751782921) (lf 1117009263874179112) (lf 2751782921) (lf 2751782921)) (node (lf 58829040083011) (lf 8486511196778003169364) (lf 58829040083011) (lf 58829040083011)) (node (lf 8121016421) (lf 7674638242969750470664) (lf 8121016421) (lf 8121016421))) (node (node (lf 10805715085) (lf 112159246352395) (lf 10805715085) (lf 10805715085)) (node (lf 4362477615) (lf 900822184887795764) (lf 4362477615) (lf 4362477615)) (node (lf 53331750395977) (lf 1130488178260787212) (lf 53331750395977) (lf 53331750395977)) (node (lf 131407076245678) (lf 8191327223218675843084) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 120407194837147) (lf 837755296490618908) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325107) (lf 8265060179407863906358) (lf 12819325107) (lf 12819325107)) (node (lf 1843417) (lf 1130525562998865952) (lf 1843417) (lf 1843417)) (node (lf 2056315) (lf 7969786158045244817434) (lf 2056315) (lf 2056315))) (node (node (lf 106113677910173) (lf 94561490010152) (lf 106113677910173) (lf 106113677910173)) (node (lf 1859779) (lf 7822338327135587500096) (lf 1859779) (lf 1859779)) (node (lf 123710025212121) (lf 6124949611188743929864) (lf 123710025212121) (lf 123710025212121)) (node (lf 3293463) (lf 999900284157935664) (lf 3293463) (lf 3293463)))) (node (node (node (lf 42334217805837) (lf 3391835) (lf 42334217805837) (lf 42334217805837)) (node (lf 128654538801314) (lf 1053968763756265512) (lf 128654538801314) (lf 128654538801314)) (node (lf 1053962173398221003) (lf 126458467762266) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 13282196221107966115880) (lf 7674755336560062316552) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 14161191059) (lf 864791188308672523) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 1008916274136809524) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322158224) (lf 1130525561656688652) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 974899) (lf 7305703368091958116372) (lf 974899) (lf 974899))) (node (node (lf 18143888187405) (lf 8633895967397272535068) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356211759) (lf 126456051843126) (lf 35738356211759) (lf 35738356211759)) (node (lf 12765696389844703002650) (lf 138001058676774) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2105533) (lf 828759099197227040) (lf 2105533) (lf 2105533))) (node (node (lf 3422871587) (lf 125351036878888) (lf 3422871587) (lf 3422871587)) (node (lf 15369576581) (lf 123158187999296) (lf 15369576581) (lf 15369576581)) (node (lf 9445746397716005191840) (lf 7453151213295266594824) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3293473) (lf 999907981276201030) (lf 3293473) (lf 3293473)))))) (node (node (node (node (node (lf 286725) (lf 3227943) (lf 999913478834339920) (lf 286725)) (node (lf 15235063971) (lf 864791188308672552) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276964864194) (lf 126456722931776) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 6913040483) (lf 738665108095549448) (lf 6913040483) (lf 6913040483))) (node (node (lf 95118293082253) (lf 3244383) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055082509) (lf 16643981352) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551710733) (lf 9150612004428334268512) (lf 59928551710733) (lf 59928551710733)) (node (lf 13355992209000642732130) (lf 8781623031379431981064) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 29139004465157) (lf 900825487650652224) (lf 29139004465157) (lf 29139004465157)) (node (lf 12282388627) (lf 1026932871938015284) (lf 12282388627) (lf 12282388627)) (node (lf 14698586323) (lf 1130491477332590612) (lf 14698586323) (lf 14698586323)) (node (lf 811059) (lf 7305766418486741418004) (lf 811059) (lf 811059))) (node (node (lf 1279039888305586188) (lf 7822257242551085383708) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 11732412989545260630046) (lf 7822284280641524072506) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 121510733373595) (lf 1130517866820010022) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445858999802391134396) (lf 909828290536620064) (lf 9445858999802391134396) (lf 9445858999802391134396)))) (node (node (node (lf 1335443) (lf 3522869) (lf 8781623065464292442182) (lf 1335443)) (node (lf 94569074278532) (lf 12482723880) (lf 94569074278532) (lf 94569074278532)) (node (lf 15503777987) (lf 9150620998433449492552) (lf 15503777987) (lf 15503777987)) (node (lf 13134604257418382426148) (lf 6051252706886319079432) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 385055) (lf 3441003) (lf 385055) (lf 385055)) (node (lf 130304007577765) (lf 7822338316140471222316) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906480269) (lf 138001997799494) (lf 15906480269) (lf 15906480269)) (node (lf 893029) (lf 972854491231731724) (lf 893029) (lf 893029))) (node (node (lf 1252030385236402182) (lf 15033491552) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 11437512784544503578646) (lf 15301640244) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832803989) (lf 138003608223766) (lf 14832803989) (lf 14832803989)) (node (lf 1859763) (lf 891802890870751254) (lf 1859763) (lf 1859763))) (node (node (lf 2214846487) (lf 8265042150715703230492) (lf 2214846487) (lf 2214846487)) (node (lf 175926223028256) (lf 112162668904506) (lf 175926223028256) (lf 175926223028256)) (node (lf 14832804045) (lf 138002669437008) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 7305703376888051138596) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 3522881) (lf 11074117765) (lf 11074117765)) (node (lf 127005875364007) (lf 954875276826345512) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490512009) (lf 125358016593996) (lf 13490512009) (lf 13490512009)) (node (lf 135805726941383) (lf 6494001586253917896712) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1140957193) (lf 3187075) (lf 1140957193) (lf 1140957193)) (node (lf 1433767) (lf 9150638997438796218412) (lf 1433767) (lf 1433767)) (node (lf 16040730831) (lf 1130514566271811592) (lf 16040730831) (lf 16040730831)) (node (lf 7449960495) (lf 855785093665898508) (lf 7449960495) (lf 7449960495))) (node (node (lf 118759605141640) (lf 918820090991149084) (lf 118759605141640) (lf 118759605141640)) (node (lf 136902151184567) (lf 7822284278442500816950) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426865737) (lf 1130500274231050272) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712130743) (lf 999917870841004054) (lf 16712130743) (lf 16712130743))) (node (node (lf 1318945) (lf 8634085118581622439964) (lf 1318945) (lf 1318945)) (node (lf 7121298999747529801888) (lf 8634112156672061128762) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 14967070879) (lf 1130534361642156102) (lf 14967070879) (lf 14967070879)) (node (lf 3244303) (lf 7969849215037097885734) (lf 3244303) (lf 3244303)))) (node (node (node (lf 79791760605864921497911300) (lf 3375445) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745468579) (lf 1117012562409111592) (lf 11745468579) (lf 11745468579)) (node (lf 99740291233317385788735498) (lf 125358553464916) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 843817) (lf 909828288926007304) (lf 843817) (lf 843817))) (node (node (lf 14026940553) (lf 954848891969896476) (lf 14026940553) (lf 14026940553)) (node (lf 35737416572945) (lf 12482723892) (lf 35737416572945) (lf 35737416572945)) (node (lf 5436416017) (lf 1130500272888872972) (lf 5436416017) (lf 5436416017)) (node (lf 909361) (lf 972858889278242836) (lf 909361) (lf 909361))) (node (node (lf 120409073901723) (lf 1116978477548339228) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953559227) (lf 9150539923744552026166) (lf 12953559227) (lf 12953559227)) (node (lf 15101272277) (lf 138001058660388) (lf 15101272277) (lf 15101272277)) (node (lf 2056411) (lf 7969849208440028119066) (lf 2056411) (lf 2056411))) (node (node (lf 10805813393) (lf 1053936877918584872) (lf 10805813393) (lf 10805813393)) (node (lf 15235375299) (lf 112163071557696) (lf 15235375299) (lf 15235375299)) (node (lf 123710025179297) (lf 7453115184498247565320) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277083) (lf 8191246178216592326704) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548875) (lf 3440941) (lf 7969885257028256448574) (lf 548875)) (node (lf 1466531) (lf 1008906378532012072) (lf 1466531) (lf 1466531)) (node (lf 1026937276964814980) (lf 9150503904843137646664) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 15504023779) (lf 855758700152012808) (lf 15504023779) (lf 15504023779))) (node (node (lf 112710479093893) (lf 3408225) (lf 112710479093893) (lf 112710479093893)) (node (lf 1351139265060642852) (lf 1116987273641361452) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 1495254455284244492) (lf 136354475212896) (lf 1495254455284244492) (lf 1495254455284244492)) (node (lf 16040960235) (lf 6051198665889813790732) (lf 16040960235) (lf 16040960235))) (node (node (lf 10182981046450943836164) (lf 13422362631) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 29140480991253) (lf 1008922871206674484) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728707) (lf 1130514567077117972) (lf 1728707) (lf 1728707)) (node (lf 2056437) (lf 7969885233938512265236) (lf 2056437) (lf 2056437))) (node (node (lf 86322065875085) (lf 9150422815860589019164) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691372719) (lf 8633941019886220738618) (lf 106115691372719) (lf 106115691372719)) (node (lf 9224371956933029675210) (lf 101166881923120) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303889002688) (lf 7305766425083811184672) (lf 141303889002688) (lf 141303889002688)))) (node (node (node (lf 1089541) (lf 3359035) (lf 1089541) (lf 1089541)) (node (lf 125355869642884) (lf 981890277923356712) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933703852103) (lf 136352864600136) (lf 48933703852103) (lf 48933703852103)) (node (lf 1099008066820260004) (lf 7305631303900850290696) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1187975) (lf 3408241) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488437388) (lf 9150503889449974857772) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465223) (lf 1130484879457419272) (lf 5436465223) (lf 5436465223)) (node (lf 7315693613) (lf 7969687071156861091852) (lf 7315693613) (lf 7315693613))) (node (node (lf 14563942549) (lf 1117019160485757030) (lf 14563942549) (lf 14563942549)) (node (lf 105015777091751) (lf 16643981364) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577667271) (lf 1130494776270176282) (lf 16577667271) (lf 16577667271)) (node (lf 958565) (lf 891809487940616214) (lf 958565) (lf 958565))) (node (node (lf 4228112411) (lf 109961632350236) (lf 4228112411) (lf 4228112411)) (node (lf 106115691421873) (lf 8486457139288823463994) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332690034767) (lf 1130512370872401982) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227913) (lf 7969930278730879074340) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1351813) (lf 3227975) (lf 1351813) (lf 1351813)) (node (lf 1035927981531652230) (lf 1117004865827602472) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14564335817) (lf 9150639015030982262860) (lf 14564335817) (lf 14564335817)) (node (lf 1108016365720846534) (lf 7674593206973476683784) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 2214731785) (lf 3416479) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 918834384642424884) (lf 16040452263) (lf 16040452263)) (node (lf 14966972615) (lf 1130534357481406472) (lf 14966972615) (lf 14966972615)) (node (lf 61030076833839) (lf 999900281742016524) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 50031738724379) (lf 1035913683047612444) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 7822320307239519846454) (lf 1531963) (lf 1531963)) (node (lf 12691900407449987481672) (lf 1130507970812559392) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 2039929) (lf 7969714100451206758426) (lf 2039929) (lf 2039929))) (node (node (lf 53330676293649) (lf 9150611967044938924060) (lf 53330676293649) (lf 53330676293649)) (node (lf 9445602264933327044768) (lf 136351925076026) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 53332690018337) (lf 1130534361910591562) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178773) (lf 8191246172719034187814) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13490004101) (lf 3490133) (lf 13490004101) (lf 13490004101)) (node (lf 15772000419) (lf 1053965465221333032) (lf 15772000419) (lf 15772000419)) (node (lf 120410282221763) (lf 136353669906516) (lf 120410282221763) (lf 120410282221763)) (node (lf 827433) (lf 7305766411889671651336) (lf 827433) (lf 827433))) (node (node (lf 7674638256168252833928) (lf 123154362794024) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 864788446912544912) (lf 1008911876090232884) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085556937) (lf 1130507969470382092) (lf 123709085556937) (lf 123709085556937)) (node (lf 663601) (lf 7969687075554907602964) (lf 663601) (lf 663601))) (node (node (lf 981886983952629915) (lf 7379517370382741323804) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953559197) (lf 8634058111277509328950) (lf 12953559197) (lf 12953559197)) (node (lf 16711950553) (lf 1130517866685792292) (lf 16711950553) (lf 16711950553)) (node (lf 2105595) (lf 8781623041275036631066) (lf 2105595) (lf 2105595))) (node (node (lf 123705863938193) (lf 102258474123304) (lf 123705863938193) (lf 123705863938193)) (node (lf 14295867587) (lf 9150539929242110165056) (lf 14295867587) (lf 14295867587)) (node (lf 123709890961617) (lf 5682263782215928414216) (lf 123709890961617) (lf 123709890961617)) (node (lf 3473693) (lf 8781623053369664536624) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 8191327250706466537534) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 1116992771199516712) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217785703672605851654) (lf 8265123239698251857992) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772475619) (lf 6051225685288554807304) (lf 15772475619) (lf 15772475619))) (node (node (lf 918828891648401540) (lf 3539297) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879686309) (lf 102266124582956) (lf 11879686309) (lf 11879686309)) (node (lf 14832738507) (lf 128658162139236) (lf 14832738507) (lf 14832738507)) (node (lf 16040943819) (lf 7010429357724455305228) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537312389) (lf 1008922873824018516) (lf 10537312389) (lf 10537312389)) (node (lf 1387172460461588500) (lf 1053962166686400564) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1744981) (lf 137999715434518) (lf 1744981) (lf 1744981)) (node (lf 2056439) (lf 101165404733462) (lf 2056439) (lf 2056439))) (node (node (lf 121506840682637) (lf 7822284264148849655836) (lf 121506840682637) (lf 121506840682637)) (node (lf 864796144299327662) (lf 8265042167208377647162) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 9224371956382669815962) (lf 1130514568956166192) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3252619) (lf 828753601907441700) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409392645) (lf 3244351) (lf 1409392645) (lf 1409392645)) (node (lf 56628003282983) (lf 12885426216) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933166964745) (lf 116561923440716) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927719) (lf 6493992579054663139336) (lf 7449927719) (lf 7449927719))) (node (node (lf 1302663) (lf 3391859) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 116559775957036) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 1130493675550572552) (lf 6375989323) (lf 6375989323)) (node (lf 15906726061) (lf 7969714092754625363980) (lf 15906726061) (lf 15906726061))) (node (node (lf 12416458889) (lf 15704580202) (lf 12416458889) (lf 12416458889)) (node (lf 135802505322663) (lf 8264979114614571089974) (lf 135802505322663) (lf 135802505322663)) (node (lf 122060287918278) (lf 1130512368456482842) (lf 122060287918278) (lf 122060287918278)) (node (lf 2007269) (lf 118759604551702) (lf 2007269) (lf 2007269))) (node (node (lf 6375858207) (lf 8412670146501176623132) (lf 6375858207) (lf 6375858207)) (node (lf 141300197744825) (lf 9150566947541339553850) (lf 141300197744825) (lf 141300197744825)) (node (lf 1576312652513787934) (lf 972881980969123902) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3178765) (lf 7969786164642314584102) (lf 3178765) (lf 3178765)))) (node (node (node (lf 319495) (lf 3195211) (lf 319495) (lf 319495)) (node (lf 2751782949) (lf 1026937269984591912) (lf 2751782949) (lf 2751782949)) (node (lf 972891882211819656) (lf 8634058127770183745620) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1108016365720617126) (lf 828759097586614280) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 5436088337) (lf 3539325) (lf 5436088337) (lf 5436088337)) (node (lf 35737416622125) (lf 1053942375476805684) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 1130484879725854732) (lf 1712209) (lf 1712209)) (node (lf 131407344877742) (lf 7969885229540465754124) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 85232590957989897410068490) (lf 8412490002516081475612) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414197357163462682) (lf 9150485880549023481910) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1777877) (lf 1130512368859136032) (lf 1777877) (lf 1777877)) (node (lf 1153058410315284664) (lf 7305658335394219212826) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10625756967207516225552) (lf 9150638988642703196188) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1630403) (lf 8412616123096857378880) (lf 1630403) (lf 1630403)) (node (lf 1585320401457315872) (lf 1130534362850115672) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211543) (lf 8191327237512327004198) (lf 3211543) (lf 3211543)))) (node (node (node (lf 221195) (lf 3277145) (lf 221195) (lf 221195)) (node (lf 15772115119) (lf 1053967664244621352) (lf 15772115119) (lf 15772115119)) (node (lf 8634058124478226456770) (lf 9150612001129799385178) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 991273) (lf 7674737322161552801800) (lf 991273) (lf 991273))) (node (node (lf 1812127763) (lf 116557292929076) (lf 1812127763) (lf 1812127763)) (node (lf 105564995960976) (lf 12885426228) (lf 105564995960976) (lf 105564995960976)) (node (lf 8265082710607389065360) (lf 936825696159399948) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1007735) (lf 7969714097152671875092) (lf 1007735) (lf 1007735))) (node (node (lf 18143888236565) (lf 8264961085922410414108) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356244535) (lf 123157516910646) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232909840411) (lf 101166210785318) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105589) (lf 6494001599448057430048) (lf 2105589) (lf 2105589))) (node (node (lf 8265006124671624773776) (lf 116553870114856) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15369609417) (lf 9150566950839874437184) (lf 15369609417) (lf 15369609417)) (node (lf 141302345375905) (lf 828743704423596040) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211553) (lf 972881985465417790) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 7969930297422576746566) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 954865381221548072) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490512067) (lf 8486529204579442917448) (lf 13490512067) (lf 13490512067)) (node (lf 15772442787) (lf 7305604282303086018568) (lf 15772442787) (lf 15772442787))) (node (node (lf 647185) (lf 3539301) (lf 647185) (lf 647185)) (node (lf 11611185293) (lf 105564659515436) (lf 11611185293) (lf 11611185293)) (node (lf 15906513101) (lf 136355146301546) (lf 15906513101) (lf 15906513101)) (node (lf 893035) (lf 7969660049559096819724) (lf 893035) (lf 893035))) (node (node (lf 954848892909928580) (lf 14630838362) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638307581975) (lf 1035951066443415604) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531287650685304852) (lf 138001460477974) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2056419) (lf 891800691847462934) (lf 2056419) (lf 2056419))) (node (node (lf 8117414155484147122316) (lf 8633941003393546321948) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 860289795624386718) (lf 109963645616186) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14832853149) (lf 104465953677374) (lf 14832853149) (lf 14832853149)) (node (lf 3350935) (lf 8191102056431446442020) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3375425) (lf 10000343173) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 1035937872303685672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416009) (lf 123158993305676) (lf 5436416009) (lf 5436416009)) (node (lf 61029808136231) (lf 7674584199774221926408) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695903) (lf 3424633) (lf 1695903) (lf 1695903)) (node (lf 1450159) (lf 8634103141776224976940) (lf 1450159) (lf 1450159)) (node (lf 7449862223) (lf 138001058430984) (lf 7449862223) (lf 7449862223)) (node (lf 1067481769849749676) (lf 828753600296828940) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 101165808386184) (lf 819740897712603164) (lf 101165808386184) (lf 101165808386184)) (node (lf 1107986675685277862) (lf 9150422830154240180278) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 135254830104774) (lf 1130525562596212762) (lf 135254830104774) (lf 135254830104774)) (node (lf 8121147447) (lf 936857579513495574) (lf 8121147447) (lf 8121147447))) (node (node (lf 12819095707) (lf 9150566931048665137180) (lf 12819095707) (lf 12819095707)) (node (lf 106115557171361) (lf 123157785346106) (lf 106115557171361) (lf 106115557171361)) (node (lf 123710025195679) (lf 1130514570432561222) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293453) (lf 936849888703545382) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1630343) (lf 3178833) (lf 1630343) (lf 1630343)) (node (lf 26940786647049) (lf 14227767336) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829979623499) (lf 9150593983432754987092) (lf 58829979623499) (lf 58829979623499)) (node (lf 6913040457) (lf 7969786148149640167432) (lf 6913040457) (lf 6913040457))) (node (node (lf 11879456909) (lf 123154362793995) (lf 11879456909) (lf 11879456909)) (node (lf 35737416605737) (lf 954865381221548084) (lf 35737416605737) (lf 35737416605737)) (node (lf 5436448841) (lf 1130491476795719692) (lf 5436448841) (lf 5436448841)) (node (lf 1076488969238724782) (lf 8781623033578455236620) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 102814874558611) (lf 900805692213329948) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911276699) (lf 8486421108292781178934) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711885001) (lf 1130534359092019232) (lf 16711885001) (lf 16711885001)) (node (lf 1007723) (lf 855785094605422618) (lf 1007723) (lf 1007723))) (node (node (lf 123705863954589) (lf 864785690750451752) (lf 123705863954589) (lf 123705863954589)) (node (lf 13624729795) (lf 8412634137495366893632) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212113) (lf 6493884492663606050824) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326231) (lf 7305766433879904206896) (lf 3326231) (lf 3326231)))) (node (node (node (lf 80999653353768227677749252) (lf 3440987) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 128655344124076) (lf 1117019159478976552) (lf 128655344124076) (lf 128655344124076)) (node (lf 1053962173263995074) (lf 9150639022727563657306) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1925227) (lf 7969903241739952013320) (lf 1925227) (lf 1925227))) (node (node (lf 12013756563) (lf 954863185621057590) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 1035937872303685684) (lf 3959857203) (lf 3959857203)) (node (lf 1008921229187940496) (lf 1071933685383413772) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1007715) (lf 7969786154746709934100) (lf 1007715) (lf 1007715))) (node (node (lf 10477894764999764770828) (lf 9150404801462079504412) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 34638576148527) (lf 128655075131446) (lf 34638576148527) (lf 34638576148527)) (node (lf 12765696389844702937114) (lf 1130507971215212582) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2007229) (lf 7305703374689027883040) (lf 2007229) (lf 2007229))) (node (node (lf 6644097059) (lf 126450682724392) (lf 6644097059) (lf 6644097059)) (node (lf 15369674957) (lf 8634103152771341254720) (lf 15369674957) (lf 15369674957)) (node (lf 9445746397716005126304) (lf 7674512142180183867400) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3326241) (lf 1071965575314260038) (lf 3326241) (lf 3326241)))))))
set_option maxRecDepth 524288 in
private def p39384 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f0c3e387910f2e1eac427914da29a019a8c1c8bb109d460602b80591b0145fe0fc8282a2fb18fc8bc517b8eea1dbc3b487230e2e0cfc1e88396a2f30f5420e5177a1aa45d61649173804e0a0a8b8c0570ed21d9411e81f922df0b24141516b8ed20c648b58396a2db44bc6a3516b876a36428b4c7670eca12e425e91679b2e312c6ca5165989637128b1d129045d458603180050241457e3748da6a2bb13040615159a2b202b28adc8bb0fb145663ec915791761f1a8aac0ad0f8e1e5c3ec8128a2a71ba4664481b8f3a206a8a8c6e91a49453e3748d3aa29b002420b514b81b203446645149859a44e28a3cd31035a346a8a2c8c70fa9450e10d8a90a21f0154887514180c643be05690ef0f5544fe166805d065e09223f3c8ad0fcd44f63b28a84a2731da43b29138a2771da43b290f3059a44e61048282a26b0e840e850fd865e0e5a879d1351ae6363412b91351ae636340fd8057045e0a143b490fd0136029c0d190f31abe446c6ce82c9073e0e6c891c3190742426287ed0fd045e448c14d8d9c8f3720243cd87db0241448e89a8d731b1a07ec11782850ed21d941648283004e44246a08077224644dc06a8d5f222236aa891c76905921d941418023224612ac87480c30386376289bc2b300ae1da405690f10f8e0e843cb8397100e0c6411e5135a1fa0a7c11750ffa1fe2012899c1ad024144c6166833ea25f062c88a512d8f221f54091509985d6426411e512b918e20123f1c8c90fc543f6680822f2252446c6af80c921e60b0c03a82850ed21d9c3b28297050635cc013802b007244246a0817900fe1edc3c887e121fa0e6c05f81c3090237646948dcf01ee15dc0aa50fd845e43f4894c7750ee21da43b282af05924492891c22f0eea1dc43b48765016202cc1cd82ed2246449e157912584060a0a891c22f0ed202c4059839b05da36741d090e3016a0a143ba876f0ece1d9404580e101ba036c23e8dd51abe0f446678dcf21e60cbc02980791b1a0acc12c90eca243231c425511f815a1f1c3cb884f0829447605687e311921f1288dc1bb0ed20b0c1dcc3b9073544663c891178fea074a86ec7750ede1da486e51158ed21d9c0b750e58e461c5c02e833f21c9444e3c887ab00c544463b481bb076a0e6a887c0f7221b02b43e3910b8f2e1f640915109837e4352883c121047a44163ed88ad1011440e090806322031f5487fc8c70f551f4646487d0a1fb0ecc6d5422f8ed21d9411750fb8f3a202a87ccc4b0a7d43de09b8ccea1eb202c056879d0f9508be164827e845308a400e822ea1e7069c69450f185d602b440a90ef918e1f0a876c7670eca036417588150f221f0c05684ad095e439a875c045012543a63b38765097612dc873cdc71896373a872c769016e02e41cf50e38ed2438605880b3073d437e02e82cd1163080412447a58f4a22c286ec0b301ca0f441cd50db803e00ac11350d98086416a86bc0db00e5232e465876ca1ab1da43b38172905b1c8438b842b099e14e23d4c4cf0bf10e6639087170a750e5e1cc80bd072d1e9e3d3882c8f430d5441788310f521e8440e882b0622095c19250bfa17e20ba869c7390aaa1d62105c20b041a1caa868c14f0301207e467881ea1871db42ec90c31199433e103802ca19b1ea441f50cb8f5220fc1d350c9874e0c9c863c83f1053236441450c590d2430e467888ea18307341d348218e7214142ab85a9023214a23d1c821074e1e8c42150bf91b2207285ec313210b1db484288208ea31cb43a848b991721c2a435c8c110d542ee07f872aa173220c44a883290f7236443d50b783e2180a85ac76906ca0c2413e50b38fda42c64608820a15f009c0148620a15b16ac04481ef033942ae1b78786a1530b2413d50a7858e09f2852c5d509ff22fc460889089eb13d405a84fea147006c0148408a1430d94101909f859209f284ec203053a09ea832c3df20c9312e26483df09013106620865b0cd6312a620cc450cc6310284dd09b1d0210c473c509b887610d473b5099900a231c40a5097816202d42e450958e8a1d6a849c36d0f0d424602f8749085500060048005000212bc21784150246423e428908d915a1f6a845c1bd0b91422605d802ca10f1db444c908591822342103c205040e1caa29bc7490a6e017c264842aa1071d9466690818996120283fc7450ea941f626980c2a0f7168c25450798e321c9429c50778e861d6a442c8c7110941d605780b703ed41ce54e8369172141c617b906f817a07da836c7650ed22f32835c05b01ca01ca834c3c105ed419e274884b118e217a832c4c908f114f629e871b0a6d17de3b787730c0517c62fb85f10f0d418e2f485df0f0d418666385771999417e29c85370e92417282ac3d920a94176261805f08860f5c215505b80b6039c2288072a0b306f42f584c50b91415e02d84c3089610aa82ac491098211e2829c76d074a23344678840a0a316ac1b88786a09f16ac3c3504d8ec2117c351857b20971db443d904991b2232a823c20904f51a263b086a308be1a22822c7610d62410e14790418eda204445988d2a07f168c3c3503d8ec2117c2c0503b8c9640c281cc4ed09e6030a81bc10102d9142e396873f0ea11426284850b005940d636286c7015940ce3b1830106ee0d4a818c209058e0942817c6a9091140b617286ab051d40ae26f84e31879) (ReplayFast.packedGroup 6 0x37c15282ee8f43056489e8d33068a259409b8cb30f4247c41328d3101d22bce16082f68f430cbc88d87a092cb25946988af317db487c0ac8d33068a47c2579c9651a621dd43b98105033634cc0ac834515e6341c06f82c305360bba579c76513b125963ba8773020a066c69581591a660d1489e875d0eca1da45798965133e26341d191a11a6a094c1978d2e95e71dcc08281591a660d1489e870f0eca1c84909852905d22fb457952139a5605646998345227a1d9409e8cb304b234bc1978d35074630225f6c10917d9463e06f82a5231d483688d8d30a41307a40cd520183ea180a89cc8bf108524de10482c705051e8669782591a6105663ba9201038e1dcc909815903361d944ec8d050e1e1c845968109241a31b20acd13d0f42484c900876516fe485449b80bd02b244e468c4159a42a24dc05880bd0ede1dd48f691f906ea071c1e687730ece1da40ac81710342489c3b7877523da47e41ba81c7079a435615282f282b302c468187650036056491389d902fa33641528092926f48543b7877523da47e41ba81c7079a24dc86a802724523464904922784ae345a90ac76f0eea47b48fc8375038e0f3449b831f242a4354013922724530b041245227838e1d94387871f0ee22cb49048d61043618bc64b52218eda22f446788cca42b0c7c0e389370eea1dcc3b387650ed202f490a81a113b205c401382491a1205f46715215838202c405e831f0ede1dd48f691f906ea071c1e689370ece1d943b4921513b205c4013801b0492024c04a8d09054a3584596821b0212325c1ff8c6ca42b0c7c3b289350eea47b48fc876f06ea071c1e581a902ea4884684921501e604f465c80cf244b0744911d10b0ff148863b7877523da47e41ba81c7079a24dc4588765244219bc64b52218e1e1c7c3b8862ea4031e848f691f906ea1dd43b7919924020f3468a831f1a8a487e1609138a403484c3d08937240234140dc90d51a06009c18f8d09058e0922900c7a123da47e43b3876924021e8490991ed23f234cc3b9870f0eca1c840f489d902762cb4294810918d9487638b8721027614e290dc7170e4214fa90bc01b007a06840b852138f421d9c3b4921301f205c486a81890382485a90cc8ad0f91485e3ba91ed23f21dbc1ba83cb0e2e1c8409a8538a42b1c5c3908538a4271e848f691f906ea1dd43b79213079204b41e652138f420dd48f691f9242232cc6899213126f1d9449b52138eca2dfc3d0913d063e34bc45882631a5948463ba876f025604c41e5520f8db634a2458c2c1116113fe27f85d68f431e84836520d8aae14a2902c7750ee602f405881b9240a0bba905c76907660e5a3d0c7650f422dfa904c7670ed205cc0b787750ee6009c00d80f9044e481615281a090fb1e5c6ba483f919e21f23d0c301227a1d743b2883f193e1cb439f87a1165920fe1808765165a1ccc3b2883f181244f43ae876906aa20bc46c881d0696368469981bf073e0b341618b2d1afa36441298310907f44f43ae9205060220fa903c73f064a096c1d252058eca44f43ae8ad705fe20fe1aa882f11b220fc901c2e90749432e865882ea40306e40f4816e917f230445f51ff8f9602b2434c8cf10d147f639982ff062547b61d091ed20d947e63b2876923f147ee82c914ea3f347b45c751f780ae47d63b2876923e745fc11e51f19a5e34d439187170eca1da46898343063e47b459e51ef876634ca8f6c76523320ddc60450cd874a433441751eb85fe0c428f4cdb1097236f28f2c7650ed247928f3c1bf073d4796140827f004e02f486a51e3837244ba8efc7670ed2477a8f0c7670ed200c40198cef1a1a477e07c818f02e147763b282d123b7131c36d50dd8162038c86e5061a0c232ca8ecc4c70185475e26985c8a35f12ec25b91aea3ab097c6b051d385a247463b286daa39f080411351cd816243aa683cd07239a335c0bb8cdca39b05f40bc8d049a0f341c695817b19bd471e3b491c6a3431ccc8d051cb8eca1b5a8e4c0bf0db5471e1cf8345073546a66ac81a71a45468617f91a8a337466c68981a51a29435e25e84b9096612ac02d91a1229a33d46e4844b007a435a8e2d1a10062018a89bc2c90ed21d9413f8283050a07e489b51c38ece1d9423e91a1090647060188080a37f22ec40351bd81a2032c65651bb84a6096465b51b98dd2356a8dbc7f9235b22ec3d751978ece1d946638c4b198945de02b8259232d1e5e8a49177235a44ec3b38d190f2e069c0da8d451b1641648dac6e91b0d45de3b4876500ee34bc0df9176a35b03548d68d448f2f452468c8055227646c415b80ad0f8e1e5c3ec91a52367015409151b18ece1d9425c84bd235f360c6258d80a2ab01548aa51ad81a204dc65c51a581e203dc8d251ab81b202b28d4c311217e0d528d3c8d9105d46968848d2ea34702fc1cf51a18ece1d94625847d19e612546e0519f81aa034465a519d8eca30228cdc1a7035a34aa8ccc76516fd465e0198062a2231da439187170376444419f839ea32b360c31f8dbea32723243dc50498e161db482488b4a3231b0c640518f808e024a8abd157100d46360d28179015a02048c5c7c3118e1eda8c4c76917911e46018879d00ce08fc3d580150f22212c20b514d897212f46df479f90aa02b43cf87cc8f3b201440587910f3a1eac429914ca30f1f1c0565185815a)) (q (ReplayFast.packedGroup 6 0x34bc6bf807701ee0ddc6be925502ea442e0a9910b0fc949561188d2f038e02c43b9876f0ed226440bb8179039a34246718bbf008a04d404a84a10c0511f61d080cf0462068c05880bd00a611f48fa8d2f00ee48f43ea87db118e22b43db87ab0f924954056927f1ac200d4031825f1aea0bbc92d828524ee338a93fc0cf0162014c93f8063005e00c4671829f012549fe1188d2f00ee0e8406780b1017a0b646ba918f05de338c142927d806249da92ad1af1b16070c6bf83a324aa35d28fac231034602c405e927b23ea0bdc69851f5834649ec8fa80cf00a648f43ea88c70f56242c673921300620954031527b819e09641599102a4ef05e403f5263a48a35ca909c0bd1ac911f61d0847d0eea1dcc0e38231033a47d602981a323ea48f43ea88c70f56484c12a8259017a3594924c0bd24ad484e06781a3017a014c8818063056600d492b8d64a3eb033c11881a3017a478c88182b324ae34c28f1c231017a096412a92131a6111f63ba8773038e08c40ce8175019e068c05f80530ece1d94697807701ee48f43ed87d9115a22ec3e487e502a605548f18d83093611f28f1c07703461c8c38b85771b16070c1a18d7f23da0de423080ac8463068c05f80bd0ece1d943b481bf037208c48fa9277227a478c6bf8d4524da47941418285004e00ac0b8848102ea360c03c9249074635d49319257115a338c3de807ea49349b48f181d1245a1fec92488ad1a121ef48ef807f19c549de11881c124ee44f46c55277846206e40df81a3017e02f402987670eca1da489e91e31afe35148d7926d23ca0a0c14280270056080c0b884811ac205d46c1807924ee23243dc807f19c6495c6ba83a3056a49e612f90f0a4ef1f143fb80ad06fa074293ac6db1b1949b6018803319c6477c68451af8ece1d948d751f5846244f468c51f18ece1d9486ac3d90901340e0d180b1017a0e1422ec3a105ed08c60dc81c1037e068c05e805308ba435468a8d1f1a4e033c15c9269046249b405687c71176201c8f9825511fb491468b4231837e435468f82b903723454067845d0e461c5c118834300a61dd43b783cd1a3609641d188fd1a0543560dc806121aa47c4067919f1a8d47c686a80bd23e2096412a8d64a3e311740d191f10572440a8f9c0bd23e9440e02991611116202c11e8011000e440a86ac45d034602f402987650ed243548f882b924ea4584445880b23e5458602987b30fba458293ac1b9017a033c063925719bd43a625f90e8a2af455c12051f188ba06fc0dc81a300a647846a780cf23e2018a86ac0bd0162435417b52738ece2dca938cd591896355a931c7db034644d60298126a1ab06e412a90d508ba07040d180bf017a014c3b28769074244d415c92451ae2495c1418ce103f201d4931526fa48a350a86ac0b1017a033c0638d4321aa337a8e1c6db1abd44d60df913488bb06fc22e831f2386096412a8d93226b49146b4490b816202f417b445d837206fc02987750ede345468f80cf057211741e6920504b20e8c4858d03837234540df8d1f074607046939269034648d4878445da26a336401881c11a4e49a40df8d1f057206e468a80cf0346014c05e926d015a1f1446487930f86231c3fa87ab0f6e052441780b10ece1da4031823308ba05c40ba81d100fe0e8414282ee88bb06e468a80bf0ece1d9401480f101f2120400b8d031a4611740be8080a26b07046939269037e347c15c81b91a2a033c0d18053017a49b405687c3118e1fd43d591df1a0600cc03182551a2e44d48c7526d80ea49ae92b8cd8a4d31d9c3b284b70976348c6258d20a38706e40df80bd00a61d9c3b28769063e47846a780cf00c61eac3d688c711921f0c3ea87b92386028c1598d9323ca495c141828519de009c03f817502e1470e0df81a300a6470c68680f30245499e25b80aca38706fc0dc8d4f019e07046dd81a3017e014c3b3876923be03e4677817100ea05d405684b7096212ec8e18db0a40b364c18f8d1aa26b05d40dc81a31a2e345489a9204a4cb1da416191e6a24b456c3f24d658eca1da48928d64a4c70e143b28837107622ec44588070f96090c0568631097e43a416286dea48b080c9225261818213f292fc4811b2d497641e8854a4b70ac492b525987660bda92bc7650ed20a6c13f52558eca12ac8d88d8d24a70b1436d5251a31602b2927c047053e49361018226a4971f1405651e3819e031c6a291e319c549260798d18a337068c88a919aa1fb1da487e5247a2720eaa922c7650ed20a5c140524382ea074289fc201227d473e02591cea483014c063807f00ca48fe8d687baa47b03dc090523b8ac2050291cc769246d22c602e88b0a46f06fc161839aa43348640565235850a4792919c2af24630afc141513d8eca1da449b482fa27a1d943b48bcd165a1ccc17f882f04c60c42417c75d0eca1da45e68b2d05fe207446c882f06ad48be0828541028120c64678830a45b014c06781a703a204848f7d15b0ff12fb6166839a95e702c417b47a1a27a1e846828af31a622fb41328cb297db04c46994af395e647bc5f6522b81be4352913c0e905ed487e4329215907a1f028f8c7ab118e1f540934af395e61e8468281351a652bce57987170ed21c84161839b038614e2579d21515e647c290acd3d0ee61dbc3b280ed01d234ec69586030ba63232909cd2d12cb) (q (ReplayFast.packedGroup 6 0x9643cd926f1a8d1e6e12a8259063e02f46b2879b07822d2a3cdd2451acd11f61bf82330f36353c23e82591b42364c1e08cea88fb08c43cd8d350466353c1bf80bd120211f409487db1b42206469e910b1b7934fe05e86da9a7b08c469a807724b6068c05e8053057612fc68292051a7a08fc405888b0f9602b4063925719dd34f63b387650c7e36bc6258db10aee28ba682c2bb00a6034405687c71176201c11f86c3233920661188d3500ee068c05e80530eca1da41e0920501a20acc8858dbd097e43c4142827e8f3702f4119890108fa0dfc11891111a5620643cd82311a5601dc0d180bf017a1d946a583b31a8e03448e18d47097e44da40cc0b1017a09646a592591a8d04a61198231017a04a448088191a6a44446954901837a070c6a7481982520e841bf8233016202f4480825919d6444440c4ceb816202f417b8d92920308cc09483a10f36353c90e8da0916f233c45b870a8fb7496c07b81a300a6441c05f80bd0eca0aec36d8dbc8f370dfc11980bf017a1d943b49111072e0c643cd82bb23851e6e02980f703461e6c8f9447d9b7644446ae412987420dfc11982310e461c5c1ba831f068611f43d78129143202c405e825905ee366a094c31f057206f407b81a3016202f402981290fb622b440491f304b2206617b8d468f5f34fc0de8d2a88fb47b418f927305720dd41d082310b5a071423e89010b5a08c40d180530ee61d9c38b87710eca1c8429c853f189634e425b845f16c61ebc05691550f8e004445d8807047a090c8f1863120ba12a23d7c231017e02c40698d3b0bea112427e447d86ea08c42d681c524e611f40a781db130111f63b48b4086ff08cc11880bd0ece1c8c38b87650e4234bc6a29111037a0d0c6bf8d8b06fe11f43cbc7670ed249cc1bb8bb886ff02f405f876506fe49d2364c76717f111f62bb90f91b050dfe1198d45037a362c05e91111afe0af48d782311a5e01dc0d180bf00a61d9c3b28769050609fc0158203050a12046b08d830aee2fe46be83c11aea034493c423388fa0dfc11986c90f2e0c649058d7c8f2f1b2423e837f046646941188d2f017a48b40bc925719c51b261bf847d0466071c05f80bd0eca35d48bd86db0f2d08ce0e180cf0462068c05f80530ece1d9440c8ceb0d921fe43fd88bb115a1e543d787d90f9234140318259046a08cc6988d9b00ee03dc0568017096e0f4c92f4d058346014c00281228d9333ac40c81c3019e068c02981d703a205d468287d50fb6231c45687ab102a1f244048d3d00c600bc001800700621b246cd85d122591b260d180bf016202f43b282b305d602b411f82850d92024c36d8d00a25b02c467392491b3134f60e180cf0462068c0298259046a34c46cd80770ba202b46cc916923ba3672682c1a3019e075c3b7876910320c641cb8775038e33ac1e881c30462014c8968d3f0b9e34f409180f3026a3412896c1a31a1303dc0914ceb90320c6406782310346014c9058d3301ee49146b3912d16dd206611881a324f620646988d33076647d240cc1a324f6033c02980f7247a48b43ea817502f2231c8fa87ab16de484c1d9881896df014c12a803500c52066675918f1acd0dfe23e80cf0462068c029837f103249ec5b78d351b2603dc91e922d0faa05d40bc88c7238233bc3d58065231e00d46b44b6f9032068c1bf80cf0572440c12a927b0e461c5c1a1847d04622dbc69892451a592dbe0d180cf0572440c12a81c7017e02f402987750ece1dbc3b2807701ee48f491687db0fb222b445d91f50f9220dc1e680ad07021b6c0a792630d8b1b145b7481986fe08c423e80cf017a34bc6bf80f7244a48b440c8ce286ff08c423e80cf017a488c6978d7f244a338c1bf881982ea05dc68488192399442e05f80bd23a12066142805324ae0a7c6ba8d61056a097c01a82eb00c6205e8d6881686ff489467182311a5e11f406781a3017a014c3b2876903a2442c3fd837f115a2064141827f24ae080c1428d751ac2097c1755225846234bc03b847d019e068c05e87650ed205e40e887fb115a1ef413f8285006201fa885c0f700ee442a911c231019e068c029831f1a6a03dc91181752449488e118831f1a6a01dc06781a30162014c8e092771b6a49fc0178031006a33bc6b48093012a463c142849b240a36c412c82b3095a43c223ec0cf0462068c05880530ed20e8423e8319072e495418f8d3500ee488c8e092771b6a49fc0178031006a33bc6b48095231e126c9028db104b20acc25690efa1de01aa93fc2311a6a03dc06781a300a649fa93bd1c1046234d407b80cf0346014c93b927f80ca44b689687aaa4ef02c40178031249233ba92dc0bd0eca1da48bf51c1838e08c40e2842d24b647046da525b886610f46d7852d1b7147061188d3501ee01dc06781a3017e02c402981230faa231c3db87f524b6074c2e584f7090612848e08ceea4b702c40bb81791a1a33bc022924989420252911c2310ed20c641cb831f1a6a03dc06781a300a605d4924922303a549263ba8773038e08c40ce876906320e5c18f8d3501ee07140d180bf0162014c2e581230faa231c3d59249085a49dc6dc852d1b5e10cc92d5277885a172c05f80b10ba6496e6da84a109ed49263ba8773038e08c40ce876906320e5c067805300d609649249204a4ab0e843b4847d06320e5c11881a300a6) (ReplayFast.packedGroup 6 0x201c42784130646360c8ca8d9704b208fc00a841c864701dc02980ad0f8e22ec42781290ece0f5422d8d75064603042e48415086e10cc6c4cd890bc6361a191c7c3118e1eac02987650ed20a0c10183231ac1116e1ea8053015a1f1c45d884f24f9053603b8053015a0c6c09487650ed20afc922835104fe0a0c142802303f20534670845b1b7d33863b987670ede133c2e480c30a5a03b4074860288b71f1446487930f86231c3db807700a635ac679803508b5053603b8053015a1f1446487930f86231c3db8ce1006a494c6c18ce307aa0532929c0530c7e095423e4ce18f8a23243c987c3118e1edc03b80531ada33841ea8031029b053403f521d863632ac1ba87670e461c5c3b287691b9e44f46c6921d095a11846ea83431a5241648f680f7063e357c59e814f2459487689e8d8d06ea1b348fbc1af00ee0c846944dd782521d9c1ea91f7086e10cc6eb8dd5098a178c2e451f780a610528d2c7c3118e1eac89e8d8d16de498a8cec2cf0db532ae26991c0978f096441cc31f2205201615a82b91ae91f2e02987650ed236046ca82cb050609640fc823e8dc7470c8d245758eca494a190c0f7063e455218dd21d0aea37643b287670636312c6e284bd00ee44f46c582bb0c7e1f2c1908dbb035e1b8a3e5c5750636034492a82bf1b351b8e89e8d8b0f961d943b38c4b1b8a1b8c48082591b351f2e3b287671896371421990551ba51b8e3b287671896371409482bf233a47dc2198dd2863715d418d80d1018e366c1a88cfc8c7b196431f8bc686a30afc92b431ba43a15d46ec8dcd09720c6c6dd832180ee04a402987650ed244f4164822f1b160a0c1cf839b050a0aec0fc820306320e846b88255047a202c402888b118e1f2c40a80ad05d606946cd911b1ab90c6e89e85751b1648746ec84b900ee06bc02982bd015a1f2445688390af232ac3ae92791b3609643718351070e41b4190831b0d0641221a8c6e300ee06bc15e835124d618ee31e863b209149f631f841ca4f31f1446487930f86231c3db857500ee014c3b28769057e495c13f828319fa0a140fc803108b7444c03f845b029b053400b5277893611fa93ac03500cd49ce8fb911b1ab521f643e8d7ca4e336bc1cd83b31b4549be09487691afe49bc1cd51f78ece1d9426080ed23ee12022bac7650ece15d4625921aa4df0ecc6be4dbda27636f2654c7651951495609487650ed2031406880c701a60a0c01180c30982366492b8cfaa22700c40414ca993b21b0c4ea4575a2260ac490e857721d206c403b8053059244f415f8db11b06365c06880ad0f9222b441c8575070e0c7c8a64575a43a43a403b81b122260ac40298577057e365c068913d1b0609646e782c91b62495465485750eba0d44935863120ba4652935c0ad0f8e22ec403847d048207fc19086e3209149a605a82f6a22715dc88980d1018e365c92b8cf4a4ab48742bb92551b92373c15f925f8dd2365a92ac5771b92034c889d21d0aee373c87481b100ee014c3b28769227a0a0c6c18203057635b40568255006a444c3e14ceb81a212d4675523d895a014c1ea923ca493014c91ec433082d489631886d6a33b014c3b28769227a0a0c6c58203057246746b8522381a2031c6735185a30a02b290ec2cb0eca1b6c909c7170e42134429f51d18eca1da414180230eea1dc43b2876904fe0a0c061820323a1483e0298433083547de01280c2a3eb008c8f9c0b90505478e16886daa3a3038415751cd8ed21d94165828300561d9c2668480a34b014c3b287691b9244f416580d32349471615886daa387131c8e0c765235f0b2c36d51a5850610cc6c18203057235b48cec0ad04aa00d48c2c7c7235a019a8b2c5f509f91f363e680aca29b349c2bb8d22a25b37642bb90e6a22334a425c8d22a20f22ec3ca50e78ece1d9487350f98ba216d287ac053024540d605880bd05e504a689e81289a971d9c2bb89c09a7b104c90d4d0586320922675c2650872240602991848f3f1e7c20d4323806a097c031431d86460c7482448fd9896373240cc2e105ca28da3edd14d1b8e12d46e747bf8f8602b23cdc7670eca12dc25d8db1189636ba366c6cd05760af46bf46cd9b1a0ae46de437fa2ca3732118c3a317f104a61bf81290462068c05e80530eca1da46898d191a4e01dc92d92690506080c68b8255221634a415d863708fa0344063926b1a3511f687a823e86ff04a468c837f04b2095447e8d1a86ff04a468c81c31a3e06f468a87230e2e0d0c05f80bd0eca0dfc8f68797241e496c1188d1300ee0ae406781a3017e014c23e880b11161f2c3d980ad08c212cc25e91c51a4511f615c8769047a0ddc513437f8252346492d82311a2601dc0e18d1f057206f468a80cf0e461c5c1a181a3017e02f402987670eca11f411f86310d9a1b7c68d8d290c7e34846258d23097202b43e188c70f6e0dfa366d25b0462344c03b8d1f03461dd43b782d3079a47e48858d290d9a341223ec0530252070c68f82311a2606f468a80cf00ee1c8c38b8343034602fc05e87750ede1d94405888b0f9611f41e691f9206a483a23ec1291016222c3df837f8462344c03b81bd1a2a033c05e87650ed209fc92b828524fa3362119c7670eca12e425e9270825308cc1bf812908fa0c7c391871706ea0d0c3cd82b9034602f48fb8807117620dc1c2479b84aa)))) (q (q (ReplayFast.packedGroup 6 0x105420d83d307aa4a2c8ca8dce863710cc257807700a60c6c6dd8d7f036243bc6de86cd0c7e1e7a877c0c1095e052c03b8765099a36c41ea8a2121cb489491e4a21909a232442b885588c61214371c35119dd0c6e257807700a606bc18d86cd015a1f1c45d884f0f86231c3d58433095e18ee0298a20863713340d780c1086612bc03b80530eca1da40a680ad05721b8c1ea835104fe1054671828510aa121490a9112829b014c3e388bb109e10540d7807707aa1b8a0a5c1290ed20c6c31d814b018a033c06880d324a649e4161911b0736356c1d984c521c9052e89e814d02961d9c18d916b21de49bc9389059238e45ea939c7f503ad471e1648129238d49c603b87670eca361c6cc8dc11a4a096462581ad1b9212e489b526fa1de49560949254a1df45ac360814b0c761d9c3b28daf21de312c8f4516b8c7649bc6de4151a3a636f20a6d13d09ae052c3b3831b025205342e4863b0ee61dbc0a88dbd096643bc92a882d251214b430186e900ee05248a38d1b01ee45ac8aa50ef8d9a43ba92ac7230e2e1da48e2c2c307360e7c8c4c3b3067d43be31d807700a611de68f80f7035a44320a8c14d0eca471431d814d0aea052c3b3876523a636bc0a88c4b095a36c20a8c14b063618ec03b80531afe36bc6c982590a5a347c6dc81ad087a43ba0a5c31b0ece04a40a685c90c7601dc029814b08ee054492b8dbd229212f46c9925524a60adc21b81a51b1302b43e187c7118e22ec3d5884f14430194004841482a311dc0a58413029a18ec18d807700a61d9c38f87170ed249bc6de8659097a3624416884f11761f1c05681a502a249e48c490591a8a18fc12c8a20a3131c5c209871f0cb2361c31f9188a4a71d9c929526f829a470292acdb50bc636e2929cdb520b2353a23bc14b029a18ec23b9257250e36f223bc433095e052c3b3831b025205342e485cb0c7601dc02991c11b7a20b49298151015a4a0c23b52538e2e104c38f865924a518f62a88408829744f40a6863b063601dc09480530aea36f425e926f24e2362442788bb0f8e02b40d2814b0c7a35646a7898d858649ca31ec76720b2446c6da414b8c7605342ba8dbd097a01dc094926f24e2014c18d8d89109e22ec3e380ad029605440d2884b118e1edc0a487750ee61d9c3b2876924ea01ec018808108be18f44c690590339362625e84130ece04a42e480531b120f4c1ea928b232a495420d528b8ece1d9424052718ed20ac415d86cd0736361c1d980ed21cb43940614d89897a1d9c09485c900a6105420e84370c7e3622937c63b029a15d46de92712516014c0a6831b0ece04a42e485cb0c76104c2ba8dbd086649c423b84bd0e2e1c7c32c807724de4622945c4130ece1d943b49195090200ac9184477897a104c3b387650f861f1c46388bb10be213c27484150836120c1e98477232949c6219863b029a15d46de84bd0ece0c6c09485c90b9601dc02983d5082a212c42788c71176217c3e384e908be41b4937c151015a0ac415d926e829b18ec18d84cf09a636f40a6927f24e24a263748d94a4e304a406087690c760c6c2679271029b18ec18d84d31b7a133c262871f0e2e05346da92891b3245246c386590c7e09645405289825203043b4863b063613140a68db507360ecc6d35287a2924a163748d92a5071f1c45d884f24bf10cc02983d50829053689e831b09a6053431d8dbd0996133c255871f0e2e1964191815124a7462431f86e91ae90c8e416832324bd20b615b82bb1ae9053689e863b0636134c6de84cb099e131438f87170cb220b4929928106a218ec677814d2236069466f52818ee61dc403d848509521da45d3482d895601dc0a8814f250220b41a8814d8c760c6c2698dbd099612ac0a68ce2a50318ec18d84d31b7a132c2558d83029b0aec0a6482d80620f5424280810f7622ec427882c8c770c6c31d80cf01a2031c069927524f149fe26284cf1b8149f602e82c1018549e63b38d4720b2366293ac76719f641641a88cde99f70d4467d526b86a2340231ec4130e3e1c5c3b287690c7a361a92bc765233934260298d091a510c860d780770641495621b84331b96178c6e45253a32a462290ec4d32339328626284d31ba920b6029882c8c770c6c3b38765194218ea6abc7670eca328626590d48c7706bc18d81290ece32ac90e863b0fb612cc25c805f1b9244f4888905923620c7c6ac927b1b2e0afc670463ba27a18ea416c433082918ee90e82bd00ee06bc02980ad0f8e22ec3ec831b029a494c400863b0642348a31dc31b035e0af403b8053015a1f1c45d87d9100215e431d480180a6342468c463b857a014c05687c71176201c3ec87c3118e20541ba87230e2e1d743b287690c7602e4400852d0686329c12c882d05020a1417591ed0d8611f412081fd063e3284935482d8f8e22ec40387c3118e1eac029802b03f2080c11f823d0c620c7c4168d17085a49d2653c053240a049c68d48018f86231c40a87ab0eca1da46ca825910020a14140820316de35aa400c2bd0ece0bac1d186e91aae41646e0463b82521dd43b987670ede1dc43b2876904fe0a0c142802303f2080c157863b099e172406191d10a5a0374301463b8f8e22ec40387c3118e200415e80530eba329c6ca8d6b04b200d4110821f047e08f435382fd0c75494e15e8077035e014c05687c71176) (ReplayFast.packedGroup 6 0x1d9c3b29166829b0534191914921e61ba426a479f84b221f226ac31b029a0c8c8a484d500ee05240298d750f3e451c056479f8252014c3b287690f8e22ec40382c905060e7c6b281f90632095411e4323a27a05343cf83230f3e1ba40a686cd23ee36323e5c07700a602b43e388bb100e052c12c90f1047a0c643cb479f8636053403b80531b2636740d782bd227a02b46ba87c711761f64653414d829a04a43b4879f05a20e7c3e59257065e368a3e5c31b0f96474c03b84d309a236046e28259036244da3e5cd9509a2474a3cfd13d029a470418d807700a61d9406084d309a234246c08daf057202b43e388bb100e48943e5414d8636052c3b3871f0e2e104c416814d229243cc32c86e91b7e35d20a6d13d063620b40a6807700a61b343cf80ad035e4a146de479f8f8e22ec427879e905b47040a6d13d02990c8e3748dbc829b10cc18d814d09aa0c8c0d78dbd0dd2364c06080531aea35948b8863f04aa1e72191c31b029a0c8c26ac6cd105a43ca191c7710eea0c6c3b280c10ed2135c0a6827f0506080c157802b082601dc02980ad0f8e22ec427884b09aa0c8c6eb8dce90971d9c3b29276829b030418d812900a61da4269814d014e06c46848d8b1b360e6c1cf825907420c6406087650ed20a0c13f81f9050a42620a6c769018205342668433063601dc02987650506080c8e291c70566360c6b0803504be019c3d588c7109643928e3c0c10636014c6ba8d971aca0f5401a825500ce1eac463884b082947163b280c10ed204a41cd83a104fe0a142668053015a1f1c45d884f100e45c48e590f10c62096491e8d82a2e304a40608769073e0c646ba8d6504aa45c20a6c4cd018210cc18d807700a61d943b48283040605346bf8d931ad20acc12c803523090536219831b00ee014c402814d01590c6e89e831aa2af36d42618dae9b4713446d15111a3de075a684c1af036236ea18dc1290e461c5c3b491c5063521563b38dbe8d8b174463a45b9a2ae02b218dc31b0b7236d4076814b02521b142ba88551b5e23f602f916a90ab36f490a8d7e8d8b0c6c2dc8db51afe052c3b3871f0e2e130c2638daf0cb236fc6de45b98636052c09487670e461c5c3b281af0b7212ac42a85c90aea172c47e8a2118960d0c88887971a1246c418f86c49a131d9c6ea8d0920b21f546af88c724e528863b387db20aa370247ec767082612f43ed90551ba921563b3876510aa43a46ec84bd097223f48c84855895615d22dcc1af063601dc02985b910aa15d436680ad0f8e22ec3ec88010b720c6c42a81af00ee014c094814b0aea1b3405687c3118e1fd43b385c90b961c8c38b83211a4a41641a18d150f2e075a42ac14b0ece1c7c38b84c5099e134c650927f238e361a2dcc31b029604a43b388550b72361c076891f22d516e60d7807700a60c6c42a85750d9a02b43e488ad1112288402f81290b72374c92fc0ed22d516e60d7814b0b7146960bc8d4a9443052c3b3871f0e2e19648c88dbf234921560d7831b00ee014c42a86cd015a1f0c46387ab144235ac2618d87248a2dbc6b74a21835e01dc02980ad0f9222b4444814b0e3e1c5c209865924de052c3b38a211b7f18fc63e4a21835e01dc02991a50159215606081af063601dc02984cd098e13446e48d871b820f5415c80ad0f8e22ec427841d08ef1d94912431b9b7e21546bf831b00ee014c51085750d9a11da90ac7670e3e1c5c20991c78c7e196463e4a21829601dc26784d3099636bc6de8db10c7e0f54510923ca2f7213442bc8c910ad215642a8dbf895612bc25984ad0aea439a42ac31b09ae04a43b987670ede21542e485750d9a36fc02f852d24f2180a8b5c2bf018536fe2ba8077035e014c05687c71176213c3cf8d81064234823cfc05308661e7a42ac1af063601dc02984cf09a6132c36680ad0f8e22ec42788551b02497c6c1485580ee06bc02980ad0f8a232442b87c3118e1edc26584cf0182052c3b2876910aa10cc8e38dbe90ab01dc0d78053015a1f1446488570f86231c3d584d3099e132c0a588551b7e45ec8b5846290ab01dc0d78053015a1f1c45d884f234a18fc9228901247a09546b6431b829601dc02987670eca0c6c90a928324ea36ec6d781b1189636c42ba86cd015a1f143e388c91176215c3ec88550026048c68f52838ece1d9425884ad06fd49d60d792150636052c03b812900a615d436680ad0f9222b4444919100be49d46c585b50ba2351493cc2bf01d2030a93ac077035e014c05687c9115a22240a59274a3231d9c38f87170eca371c32c919118f949c602980ad0f86231c3d58067000e11f290ac31b029601dc02987670eca030425592151b7636bc0d88c4b09a236c436680ad0f861f1446388c90f6e215c42a80090eca1da41a8827f19de0a142428082a42b0c6c029814b242a12ac03b81af0d9a02b43e488ad111249c40d784ab24eb0c842dc8d26a4e306bc255926f8b72362a6b5c14b0ece36049228d6b04aa29a290ac1af0956030403b87650ed213342688dbf1b020ae405687c30f8a231c46487b710ae471e8bd846300120d4413f8cf3050a020a8bdc48506a233ca8b5c0530012019c12a92451ad50c6e03b8053095e10cc18d85750d9a45ec6dd81b122d545ee18d85750d9a10cc257807700a606bc8b5c0ad0f8e22ec427879ea1df0d44671479f8826)) (q (ReplayFast.packedGroup 6 0xc7c6c5414d825232d406b8cc8829715dc6d44129a27a053409487670eca1da40a5917502e5052e18d81510136029c0a6814b0252014c3b287691a5e34c412c822f05920a0c142839b073e07e4891415182a2116c89e85b888b7053409480cf01a6116c4c687908b73054409487670eca1da42dc81730052349c24045b982a20c6c3b28767189605340a5871f0e2e34bc69b8d3104b2473489d8659097a18fc478913682a344f40a687230e2e054422d879109ab48e48c4926488b70344067814d02964834695415182a2053416487670ed204a40b980270eca0a0a0a8c31b029a0dd40a58d311a7234bc22d84ab0972054222dc259029634e403c913702990c6e92a814d829604a43b387650ed2053469a817300520c6c6d884810182200218dc14d063644f46bf432380a602b402987c711761f646828120863701e40a5814d1a3e34d43b38769025205cc07c8d0d222a05d426a879123c2364c8bb87ad11921ee418d81b5034e36ec6a79253225e33bc2428080863713540a68d930296347c69a87670ed204a40b980f91a1a1e448bb87ab118e1f5407890f4829b135418d814d06461d943b38c4b02521c5c3b487210b7247c40a58d411a6213048a74323899a495a0a6c31b0646355c0a6432389aa20143b287670636312c22c845b0646360406882591b45116e18d87650ece312c09487170ed21c8422d85b982e600a424084cb0a7d116e8e691f1029613042658ca71a750c6e89e831b09aa1d9c22d81b30352053468d8d291a2a41648a8445b89aa0c6c22d86cd0b721e443cb8bc706451e5e18d86cd09aa16e439187170686052c4178797105a12dc25c8461095a28bc6ea4797a3ca0a1403c87670ed204a40b980f1222a05d43c88053015a1f0c3e388c711761edc3d587d91ad61e7c3cb926d00fe338c031829f23a91e5e03c8053015a1f1c45d88070f86231c3db8285029620bc12c90f10d861e5c23e824108be001c0fd831f0106345c14f8cd88f3f014c68d8d091ae916e60a58d411a6234e46978079097216e40d98d128b730964068814b105e014c689831f0d8616e222dd13d09aa0c6c366845b0ece1da40948173004e1c5c20987211bae34f43cf85c89baf1d943b480c10505116e20987db02961d9c6a08d311a7234bc22d81a9029a47ec695445b80f2052c69880d108b50c6e18d91c09b4720e46904ce1836620e25e3cd83178e348a47ec5e70a751e4609480cf01a245b491144d589aa0afc40044d5a27a13540a581290ece1d943b488fd0f22312c2408d37005205ca3c8c8fd14421b3426a812919c20afc3c84ce1829620bc09480531a6e35046978d3900be01e425c924506a20afc6708d2d19ba05340fd8255018e1b0c23e48fd89aa1d9c0948d3d0b92104c38b87210f3f157429d47918eea1dcc3b3876911f913560a587910f3e030409487670eca1da469e84d51acb34ec2618d368f3f03040a581290ece1d943b484c509aa34ea3c8d13d0f221e7c0a68a210d9a35923cfc0c1017604a4670879e9acb030409487670eca1da426a8d649ad7014c6948d091b19359606984ab0182052c02987670eca1da469b8c4b1a7249141a8827f00f234b466e8285015a00d4242918b01051e460608a2102521d9c3b2876909aa1e42693c76901821d943b3812909a9342618f812099f7348c655c31f16f91e4689e814b1a820af421980d3095634bc31f814b00a649141a88d2d19ba09543c84ca782963504697863f08261c5c38f8659057a034c2558053029a24cc05687c71176213c9074a218eca0b1418d86da91fb44540b9802101f2030c06f80e9034121f689087aa90ab131c2ba4801829604a43b387650ed2135469a479f829604a43b387650ed234dc26ad17302e505360d981b71a4d052e0a5814d01a21d9c26a913d1aea097453444d5a27a053406390ef0f3e49ac094814b018a135490a88fd232113560a5814d01a2031c069879f09aa1c7c38b84c30cb221546b5479f829a034c06881291002131c2ba879e90971f8c4264801829a034c06380d109ab33ec6cc431b89a6484a0a6c14b063613540a6880122764524416884b23611b261a1837f8f2e1b220a6c4d5029a0c6c0a587750ece1dbc3b2880121d220b443e8a2f097a12e41bf905914420f341198c4b1b6229961d186c886ff1d9c3b2837e945f1dd43b3876f1b7a376489e90591b1a0f346af8259074628ba43ec4d5029a1d9c3b28dd5097a12e45108c4b1b9120b68b48d9c900313543e5c4ab23811e7e6cc82cb23a1135618d814b09aa1f2c40091490f3e1d9c534480189aa05343e582d123ba04a43b4839f06320e6c1d080530eca44f411782831b0e0a140fc8259056642623e5d13d029a20b403b80530f961b3405687c711761f6440084d50296212e3b3825914d1205605687c3118e20543b287690b7211f418c81f90f2e0a0414282ea905b06bc0d292531a111f2e8e184d5029a1d943b48d871b6a0ae4165828304fe06bc0fc82850f9513560a6831b029604a46cc84d5105a212c6ca84c305924742425d1491aea36743b3871f0e2e104c31f865914ca09541648d64905b13541ba814d0636366436084c702a1135618d807700a6364c0d784d51b3a0af405687c711761f6489e8d93035e329c6ba44d5829a0c6c8e18d98829b053425784b3095a4a0c65590e68647) (q (ReplayFast.packedGroup 6 0x1b343748dd288471d9c6ea84231bb11e5e0948cb50f2e33322dcc76f0eea0f3440281af00ee04a43b98767197635d46a3882d1b3a016c3668d9b0f9600f406d85b9102b17242ae860316b60e622dcc057025232ec02d84c5099e36646ca85b907aa18fc3e388bb109e01cc21684168f97339c06489848f271dd43b887650ed2449c13f46cd8e461c5c364445b82f2268a0a8c12902a2442c22d86c5945e331a22dc7710eea0c6c3b282cb0ed209fc1418203055e054406e8023100a06bc03b87cb0186131c26984d123021e4c22d813702960cea22dc76905961d941418203025232e4830914b2376489440a41518ed20b2c3b28283040609fc142831b100a06bc03b81511b06365c6b68d5900ae094c1d180d50f9643c20a8c31b0eca0b2c8e487710eea1d94165876904fe0a0c10182af03f2008c1428805035e01dc09487cb02a2134c06180db16da32ea0a8c76f0eea0f3440281af00ee1dcc3b386c516da036c06184c709a217fc8c081511b0e351422d8d8a82a301dc0d788050d9a1f1c45d88070ede1dd41e687230e2e0d0c1bf857702a235c4129823c96db04a465c8cb5233e46ec02b83a321e11b1609487730ece1dbc65d8d471b36036c2bb80c3098e17fc3628d9896bf02fc69f4b5b889601ca517c1371b4920be38f87170eca112c4174a21826e36a23c9c12919761e4c6cd499f864234524c2c3211a3507560ea899f13321fec230921892fb1f24056497b8e461c5c6cd86c98aee1b224bac4ad235520be32a86d48f5f0c8466c47938aee04dc19dc7750e461c5c3b7833b07920dfa371c5c90aba180a366c5b91b32356c6e980d524cd16e625680ad01b2035c6a3445b8746108e2bb85d117e50c6e09487170eca1da43908423017a068c18d8d351a7232cc697807900ae0ae48858d41248a0d4413f8283097234b466e8285003a00e422d822f01921ebc69585ad0aeb04e429c445b825232cc242905b1a750c6e21181a3017a04a438f87170eca1da403b8575063633046bf805724b61e4c3668dbd23d21b8c92282831ad200ac32890570c6e095c6da80cd08f90c6e2ba8423017a04a438f87170eca1da43c9831b198e373c141802b0ca2415c3728dc886371e4c3668575084602f43ba87730e461c7c38b87650ed20d0c22d81bd248a0d44141819d00560c6c4bd807702521d9c3b28cb91962333c65a8cb7195a015c18f84b9007205e4064897d231a117c4ba431b8ed2108c05e8765050600ac13f82850eea1dcc22d81bd06a2067492287230e2e0d0c3c9857500ee068c05f80b70e1e1c7c3b78771063612a4328862f085611343aa8985105e28842dc831f1b0e4a048774a218eea1dcc0ce8ca9029e341c908837e930b375468084851881116e391871706861e4c2ba8423017a1c7c3b2876906a20a0c015845b0fb625ee32890568fb704a43b38cb91962418418f8b7288b7104c38f87170ca2116a3cbd1a519591e4e88584228f2315b430145b98ed234546928cd902f212144c2457580ee108c05f91810aea1f6c2dc8db11afe36f46d7925b07aa18fc68f80f70dc649146b480390f2516e638b8423017e15d438f86590e461e4421180bf0aea1b3438b871f0cb21f6c8c08077034602f43ba87730e461d943b48343243606f43cb924506a209fc141819d050a07e44bd8a211b0234646a290ef1ac20f5407b81790072032400b85b900fd288618f8d211a2a345c66c863f0192095c23e497b92f6288431a8d80944318dc4bdc7670ed22cec5b6814f12f51e5e38b871f0cb21dd43b987670ed236346948dc7063e18e459d8b6d029e0d440ce897a8f23360c6e79195068633ea211c1290ee61dc43b2876906a20afc141801d004628843c88d39196634bc6a08cdd01ca030c3cb8413131a108c6b284a9090a18dc62647978f2228846a08d2f1a6a1c8c38f87170cb234dc31f83431956344a3c8ca210ed21d9415f8283004604a43c88cc11b7a0394061879708261b948ab47978f221b8c9228d69007235fc02b8a2123d236f46d880770ed21d9415f828303f236bc1ea863f1a3e03dc3c9c0170f26232442691788f2301dc51087690eca0afc141802304fe0a141a89245035e1e444c68797145d116e3b887730952116c5ad882f063e1b946c3482f905e1b0c8cc4b5b9b1a0c7c5ad442381ca108c0394b5b8ece3754935912d090a2d6a517c1290636331a4c6c0ed11e3130c06147978ed21d9415f828300461e4400e80e501861084039431b8252333c25c8cb900ae0c6a3c8ca210d9a1da43b282bf0506008c1a887230e2e1f6c1a1921b10021e446c18d231b9233d406683208f231dc43b983510952491415f87650ed209fc1428283004601dc0d787970e2e1c7c32c87db230207e43c888f1131a43bc6c38d61090a033401c8d7d231a04dc6a2498d8ee21dcc254831f1a4a336469084850c7e3132478c351105e263487788f11b0d20be3b38765105e2db24c6c63f1b8233cc478c48516c520be5bd845f16bd1e4603b8d291baa49ac9318dc701ee1e423cbc7db230204a4663831b0f2e2006076879f898a030a3cbc7170e3e196409487671972333c66290611b7d1e461ea8039090a033404180170b73441c3dd445b8ee21dcc2548767229a349466c848518710c6e0948cb9199232dc65682b900721214066822fa4a2020a0a8c577229a) (ReplayFast.packedGroup 6 0x20f442c414d815a1da416183b315e60e6a091c8c70fc102b61198da5015a08cc6d040ada27a048c0a487230e2e08cc19e81590ede05343ba83c9089602b43b381b9225e1dcc3b887210636116c25490590ae9112e1198da1024605341198681089605243918717067a05643b78775079244f42bc444b824616e402d8233089602c4039847723be114c0a144778ee61dc482d84a88897048c2dc805b04661dd43b987670ed244540b980f90342050c06d847686ff01d40658287007201fa119c14d024604a41198137198e3304056c079037244540c48175225e04a43b38cbb196246f46568caf056a01540d98037246a01fc3dc88c90f8a25d40568cc9096e41646664233a27a0534091812904660dfc68f8cc11b6235fc6a78d93034e16e4098807901aa0acc68680f3027a112c88a81c11b761e6c886444b8ee61c846dc8d4f1afe0acc0948cc100b6069c11987750e2e05d40d080db00e611842258db488c3035403c89750ba644643e1437f824608cc0a6812906fe331c6c18d972352356469185b902620c7c06a83a31a1e1b3409e87d51b96231c3fa81d70ba6416c6e4437f82460534391871706861dbc3ba83cd06fe04f4387875506990dfe1bf814902b2118403c8805046604a43b38769197232ec8cf8cb1196a0c7c0d983a3015a1f0c3e388c711761fd43ec86cd195e03e492181708d9b03cc090414da27a0532364c029081d1b161a282f68d070704400414d82461d9c3b4814d037205cc01387650ed248c222dc45b06fd0c6e18d8d1c8d0304a465f414d824605340948cc10eea1dcc3b387650ed20d4415f8283004e05c40d081311b4115e62bc837e829b048c39187170686053407287750ee61d9c3b2876906a20afc141802702e2068490882f68b7300fc3ba87730ece1da490b444b889614ea2bcc45f1a3a0c6c5b144778ac201ca22dc45f16c50c6e18f8d7c8467015402b8d18829b05240ac81290ece32e46638cb51962015c15c807903520c7c0a68ccf097247949228351050a32dc65680c9007208bc22f8b72829b01e402b81290eca1da416288551992053425680ad0f8e22ec403823322fe090a119c2c508ed048e89e81228463080411541d5884a14ea0a8c0ad0f9222b444485b2824705440918d33025204dc6594151824634bc02b8d3900f20c6c69a88051a621e843b287691a5606a41d180d502a2350425c825b21e20a14361828103f211f20a8c6ef238634ea091c1510246368409481371981048e0a8831b1b62048c6de86e71b25048e6c98d4f1afe0acc0948cc103aa08c4073845b04660c746b481fb02450c7602d831c8247134c0d280570eca1b54318823f1a3e202c07b888b0fba048a22dc4d3105d0c760208072846704a4660805b04a601cc0208d688463134c3b28d3f0ee61d9c3b786e283ab470c6a781a500ee364c06a8057056636ec25b80ad0f9222b4444857721f236d20a8c15106361d9c0ea823320b208c418e915f063605440ea87670466416422d431d863a3642118c2311b55116e118831d026e04a48a9423383aa08cc09486c4846708cc0ea81290d9a2884666433b8d8631f218ec129026e32ea119c76f06361dd41e481d50e461c5c1a181370fb508c609490f683ab0c6c3ba87230e2e1dbc1e681d51b06365c6ac83a30686348c18f8b4a83ab075405e876f0eea0c6c1e681510e461c5c3b28769046216b41a1827f0f260a7c1198d451a8e34546a1831f04a62862119c2850e461c5c1a1837f0af220140d780770eba08cc1d180d523f2118419d86830d02116c6518d19063a2d2a22dc05721e2094c5a5831f1a2d0cee6c68d7300ae094c87842338e461c5c1a1837f0af21da46ba8ca5240a2d2c8f6904d16820dfc0a7898101222d8a118c76f0eea0c6c1e6823112f507563b7877506360f340a88805035e01dc094876703aa331c6c18d971b9e356402b83a301aa08cc6e6845b00f616e42e4833b0ff622b43e490d7015916e625586c888b735643ba877319ea067422d42339ab206bc03b87670ed243a40568bf917261f0c0a788c70fea07420eac76f0eea0c6c1e6815102521dcc3b385b9046207541198cb51abe016c01e80db102a13148dc4233900a06bc03b8767074603541198d8d23621e5c2e4833b0ff622b43e480ad00aa34623cbcd8d098a46d2119c0d5074606bc03b876700ae08cc25c80ad0f86231c3fa86c906761722364c0570eca1da406084c504fe0a1414f86e921e2094c6b7423380ae03541d181af00ee1d9c11985c906761fe445d87d91a52108e07b8d088677172c0eb423380ae1d943b480c1194209fc142829f21da094c6b941d5900a1dd43b98767033a1e4c06085c90b9607546a28d5f0466337c065899e83ab06bc03b83a301aa0cec671817911c6075219dc1af00ee015c0ea81791a0212e43d741d58ece1d940ea42318ede1dd418d83cd02a20cec11886c908461b346c546c98ede1dd41e687230e2e1b246ae442381b600f43b78775079a1e5c0d7807701aa015c40284b9015a1f1c45d884f0ede1dd41e686cd00b61f2c5ad84228f9712e402b917d1b891e5e6ec857714c908c60948767196a4184118433b8ede1dd41e68773033a1f2c3ba8773033a1e5c6ae85771a960cec0988d068f970e8c366845b19f9108e3b78775079a1dcc2ff84232372357a211c3a30846))))) (q (q (q (ReplayFast.packedGroup 6 0x66a6c9c76d0dee1d426c8c8cb1b1b0bfc8d383569b1721644404d8785fe0d5a6c1c20304f936069108750830707340c14d7f8a0616026bac2c906c2479a3f7c8590fdd35ce02b8853230643ec8c3800d047d35c603c84b90f7d35be06e80c29adb006c1134d6b8b3a16526b4c04901293596025822a9a1303ac684484da32621326b0c3d50872357e20b887d90fa019a3cfc1bd01d61e7a6aec0551176423c0904d5b806e01540648d570d9a35668a287b69aaf05f403f4d4f856a0e8c1c04d4b8e6e08aa6a3c6170d35351615a83a323fe08cc1c04d438b4a06826a0c87d00c934fe2cc85a302da006c04a4d3d807a025269dc5c50a1a163a300c58b206d17ee300877b0bf533d603f8cf503a534e60d9831f024134de28685990b76163a69ac0f9037206240b54d3382d605bc080858e9a63030427c44d58c3e1352697c6410c8e1caa1f1c6210e550f861f183e10e5534b687f823e878f0c7c1e39105047934ae16183b31a3d34a64ba84089a4f130c2154ca585563292692c3af05e9348e281857a9a4307ec5b790ff0479347e07682f69a3b12c43df4d1b877a1e1a68cd23f0101345e86383a49a2b0ecc1ca48c989762322689d145222d343e24180809a1b03b427c4d098bd607da683c2c303862002682c1c319dd34062e984e899fb013c2044cfb83a6020467ad1930fed33ce4ba840c9967134c6594cef85a241f2675c6170ca9339e882824099c70bfc1a94cdf86320e5266ec5a70a5133660188062999f102c015822a999b0c4440f88410749332e2e981d2999346cc8828242998f130c27b4cc5a34e232a517ca2f0f5533061eb8408997f00ac2054cbb8f7e1f343d5925d00ce002420a4cb9a3de46ca65bc7bf222d32d62f184fc99670b4436e4cb1a36644940aa48d391a61f3a657c023044d32b61a7839491ab23540354cab840e08b2654d1ad00cd329e1eb842a994b128c04b4ca3835a03dc8d94ca189a2030a5e3c2d107352dee42f84e896db42348d94b5b8d6a1e1a579d0870c4d299603f87bb235a018a517d1451145288607084a1012d267e1eb840c931b1eec4c2d15b236525ee3b68847074d25d61ee88e387b61caa46cc1b10f7d129e031910110150ab602382ad094e025a46bc2d1073923563d588d3a28a46ca2eac82d10ee1752468c0eb09ed233e42e882c919b140c28d43418e9a0d0a19cc3390e3a0d02191c05d064523260d8910e845f01d4117447d80ae11f2463c0c92319230603c8cea8f3b01643ce45378a6e14e2190c2b9064122ee25b9178917301d492048b58e6a41fa459c735212922b63b490a0915303a483846cd834e1b32452c05f1319228e0d390f49137069c93d4899895e492244ac0752225224e3b191a0911b012c113488b8ece420a033c05300cd018e029806280d3014c034406580a60192035c05300d51a2e3af868a8d0f1d7c34346858ebe1a122bfc7610afd15ee3b0857a8c4f1cbc313415380ee054a11ec0570479020e03a8082810b01d4042415580ee05520abc07702ad106602c8418882f016420b407f80ea01fa232c07908c9105602c8414883b016420e441b80b2106a121c057048508fe02b823e8483015c120412580aa0492093c055024d048602a812088c701e4231408180ea0202444c4e1205d0c56399831486271ccc18943178e660c5a290c7310a41147e398851e8a3b1cc428e43118e660c42233c07908cd0d4e3b183528b031d842c0457d8ec215f21abc76306ad0d563b183548a371cc428d44238e6a108a441c8c1117121e64608898902b233c40a480d919e20323cac8bb0f2921d645d88a2909322ec43a47bf918e1efa423c849108d20d64248834904f212441348139092204a3f9c8490fe521de44a889290df22544414865912a21ba42ec89510b91fc644a87f090b722cc45448599166216a42ac8b311351c2e46c870a909f2364452483d907a223241dc83d10f120de41e8864905f22b443b47fb915a1fea401c8c910051db646b876c905b23543b64815919a1db2408c8d30ed91e66468876c8e1722d438540178f32005a3cac795002d202e07b8055226515d60d28574900f017491448058e6647aa3f0c73520ed18be39b862e8fb7017481d424980ba0922128c05d04a1093602e824c84970174125424f80ba093a1b2c76906c91d5639a87548a531ce429445918ece16422c9c7670b2516563b385948b1f1d9c2c7442b80be10aa34dc7650d3501ce02d80728eaf1cd43ab475b8e6a1d6a3acc7350eb1165e3b38596829711640a547d98252465a3eac04120d51f2e02e90308f9304a466747c78252332a3e2c12919911f0e0948cc68f7304a466247af825232ea3d0c129196d1e6e0948cb48f2f04a4658470f825232ba371c129195916e60948cb28af31ae43c3457580ee03d40bb815289ab187401644779046116e4598810889703448bb44238abe41fa1e7c2b501aa0e8c17543c9835e0f1c8f781d0878f06bc02b842286a30ffc08f433ba2b620da18dc5c90a1a1652119c88b107505361e7877d078d052e05687230e2e1354056911b0eea1dcc1a8819d029608cc3d0414b815a05341618769073e02fc3b286db063644ec3b3833b015a0b0c3b4814d073e070c905814a86371c7c38b8650829b1c8c38b814d067d052e0a58d3284671d9c3b28c8120da1d940a789d882b3) (ReplayFast.packedGroup 6 0x195c96284e3085a02ec057805f0872110409a84fd203d195e21c84e3085a02ec057805f2599194e32b87190ca54b3627e8f0ca597169c6e752c9804a006439c873708194b16271842d08724b12963c42d25114b1605d80af00be13f47fc4f4d804200640c8811e846b01d401880810f761edc8d6915b0f7e018c11a81209d5b3ab47a6817b1d693ab60be81771d594b0e8a28120a58311c434d52bf85520bba231c3d508c5443e0d6910e9ccf22f440f83109bc3086c40248dd80b601d403c88dd1bc2126c73352bd80be016c2188e64a577017c02d84311bf5357e00a80071abd4ae602f805b086238ba950c36b25414ade3d59121082921364268080868f1d1c1a39196a56b1aec3c34ccd85fa3332959c81f10824ac617483aa9f6b3e6412f8fb4a55f017c02e805b085e10f472652ad84a6095472f51d5a3aa0c42954c0bb016e017c95452ab80be141429d52a98a7614342e452a79a3e3fb2952c563254744bc05d80b700be17243a2850d0a75435e1b890d6a543167c0b1819aa53f207c189529d81e643e294dce2904b638aa94cc0b9015e0bda94bc25d04ca3dda94ad1c123f93e6e7cd825d1c7d4a4e12c82551f454a4600a841ca51f017c02e928d8c1e1952944c0bb015e13f231dc7b110a210cc31d4d4f8352353a82bd0570e9a0f82943d101024d4a16159847c8f3b1e7411f50c9835a06bc864528386064a061b48364a4ff0aec11f4ca989d232a4431527b89a210aa93cc0b501661b7a93bc49b24eb0f6423c527381ea05ec0aa458b8b1605ca937c20b0491413e1b5904ea4db15dc0ab526b81ba062c04952678a1e0f9c3955265815e0f64026802ca4c706cc090525b8b3a11ac69d4cb1835a03dc0bb8cb0a4ab036c0395253832241fa928c371033a350c07c8172a493366c918524590b62202921c05d018549063b483670f0d48fe28292398e9a1caa849c78d212548d63a691e72451470e37d86fd238548c62d285fea45314342c7906d0a7d48960dd910ca4471e0c3c0921b833a066c0228096a0ef184483b869aa433217444e505b8c5e013c82d52178d6201f490ac81110b2123a467c77b0ef211b42544889919e2222909c6c30c161a12908c3ed07fa00b2364c01b0d91483e0248098a41b084c8e6c7332399482e3c58422a40b183c8fdc4250ca947e610991f78e661e648588310a1a71e2c8694d2d9a5a019a8f8c72d0a9236028f7c7410c1641228f6d1150bad47ae2ad91a0a3d316ac25451e78ac214e265cccb903ad47961fa84fca3c30c4c8efc827118a1d428eec1051b69475642a8822a3a70bf418951d18e9207526ecc5a11bb11046208876ca39b421440251cb8aa2180a6dac72d0a8a20b43cc88651b69472622f86848af7117c2bd51c78a061472771c55511693b867708e8902f23b8a8e2c45f0d15470e28e83132383209c43851bd8a0e16528cac5ad0af93d2e1a591a09ac312d46b04ef38c1e1caa343cd970d0d1e9640887a50de13ba63b188149d673acc77443278e7e0c9a768cf0902f63b42759d1951de605ec7594ee99dd23d2a3d3c6a910590c9e19387510f4e23128ddc8c30a1546e617f90bca36b14342ca51b18062019491f8894a35707a41e551a98a0647f48d2c82510ca147a8d0c7450eb136ee6dd8798a33f40c428d51998e8a465e2b1878b0eb13ba6774817d1d5546560bb81791d2d46460bd8eb6a31b0b1c104824aa31744040905189858245da8c0c049012d0a36399881f102a0a3418b517f91960d4e8d383528eef1ddc3b7917d841e45e6108872aa2ef0804125506ba0d60dc404a517581d20f04177517380f212dc3df5171857206dc8c3516d8b9a16da8b4c1bf22cf0d840b5515f81d206ec061515981d2455e0de80c2a2a70afc1795151898613e28a7c2bf052e4536101827aa297140c2be51478c12189a89cc72d226f4884285513385ca414a6a0cd41082944be02f853ca25b03ac06e8e9c90fb21f420d51278062121404051238c96094288cc1ad01ee054a88bc5032099445643b882c9a1f031c0188d090bd613dc0ba8d0ea227034c25690f8a21b0b24061510ba0aa3a6a883c5cb0a9543fe07980f71d1543e602a910ca1ef03cc0bd8985835a26143f28152a1eb013c01650f38c321d2c39550f1816a02cc36d50ef897a18d420b506d899241b2876c1a722b2049a874c1bf06c20b241ca50e786c242a23f7c07d091e1fbc0c250e58aa2156420442f981be025a178c2f901660bc2421d0b11085435e2d58091034142868508a010cde2c92850c6770cd627f284ec2c3073d42661e88d070c0542562b785a50bf9420e3c58786a0ff03e40b5507d85920e7283bc2cb213941c62aa902ea0db0f7c21544118fe60612203c407003e1042835c0e1012d4186024849b20b70f64204503b85fa209c188503190ca20b2817c59b0a0e14a26ecc5050aa214a26ebc74d0a7d3756408885b0d15374e392862f009e0f6c2044dcf8a0a14a26e6c74d0679372e308869a9b9307c41e54dc78b3a11c42c74dc58fe220b26e0c74d0aae14e26dfc615005936f643288c30ea136ee435851c9b730b241cd4db5917e147437d87509b631384354848a9b5f1854309802c9b571bf43a84da982c6369628685909b470da43c34da1a2720e9a6cec5510bf9366e0f781df0185366608c85289b2f216c4084d95826a)) (q (ReplayFast.packedGroup 6 0x330c3dc80b9004a00640cb81950f0e0f144b28e5b1b9e2374204809111e9234e02d805f1c2203cc6fc8e1f035a234c6f84df9806e016c02f8e1101e6017472680b7004205b40b98175021e1f3c8a28d3906c239ba6f9d1751cb524662a0805f205e14f42dd92a5122f245c2a489189be300dc0bd810e8d9b02dc01086cc8f87016c02f8e11016e00840d981ad1cde387c366c18d06b605aa2bac05b00be38440d380f300ba393405c80b700a21f0c0e987f90fee456c3f186cd1a720c6473783ad072a0d3c1ad85751c3d1f0e02f805b02fa379405b80af00be016c010801902ea05dc3e180929bdb17cc3c384a3817602bc25184f89a43017c02e87490ca9346e18c812699f70c7c44d492f8e9214fa31ec287010516de2d9883d0fbd0d4687284f683ff24bc2168025003207fc11ac557081107fe690892f026a24bc2ae81ff046a10b421c835089cf4a641e1c3c31a350d4602d80bb015e37ca0ffc351046a12ec690892f00b610cc0ff85d1027637c20ffc05b0b6e139c0ff45b780ea01e46ed849b1bf907fe02d81ff1bda06d402885b70f9908d602f82351bf2348409a892e846b34844978351085a4b1c09a85ef00be016c3dc92c90bce17cc3c385f5004a006477a863d00b6017c6fd8ee5019e06d402e8efb0b9616b405b8051090612442508f0b1d3201e425b8031046a3bac77e8d3302ea33ea77ec05b00be37ec0678ee500ba3bec05c80af00a20d3c1b3836906b60bd47838efd063e351211ac0cf046939b641383169a433484216892f1c1b15749444df78bea4a22690c05b1a4237dc21c8e689bef0d44690805b125e10cc6fb812f1c5a17442ae89269b8746cc3ef85b7907a16da690c05f1ff2016c02f843f1cc908d607b8234925f0d44484c5ad225d231e0688259056622363df90f90f56001403145e98bd210dc32bc433200917a67fd85df887a3fe22eec05f00b610e484d435186a210e449786570bba0d442f4842d00be177c463843d111a3fe2463c05f085a22347fd45df925e195c2ee8351118e17a4094842d016e017c02e85df0bd624247fd8f411f9a3e4c6e180cf034e09742f387871a423f94159889b10720c6480783ad11ae1b9c8134d21877a02e4057829905e9242622083508bcf02ec05785e691c3095469048dd85ca2422463c5e9085a017c8128ffd087a408446e812d0bf917a605c805f0f1a231c4708e0d0bd2347c7f34e0d80be4a647f1843d1fc923863c680b9086610dc47085e925323faa470d2a72051231e21c805f00ba231c7e785e91e19231e12c88f286a3177402f805b06a2426a446c88d025a180a446c0250032149c2d1840886a3195c2ee912f00b617ac0a3842d017602bc1a884f88f87387c1b4816a873316ec82a43518cae24bc2ee912f073210b424f92c920c61f0c0108019004622346b2837106a11f0e49786570bba44bc250849f085a4b243e180b9015e231c17b805f00b639b2463c92f0cae177489784830922128424f842d25920e6483185eb016e008400c88e106d6047c4638cbd8b7605b2470c92f0cae177489784830922128424f842d25920e6483185eb016e494c65e88c780ba016c028811911c210d47288e331cfe37ac7208e23056601e425a88c691c3017c02e805b1c9a38bc6f28e3d1c3e094c0bc88e08f8717a42ef839924821f0c7a68e0c8733017c1cc4f4d8bbe008c849888c8f87017c02d87c320c60ef4736ce5b086a397a3e1c05b0f861eba706c2d31c1a0db41574e0d8172008c13d4dff834e075a692c69f210932f605c80210032008c08f837104f523760128019093a149c20445e7893e13e22eec657125e016c6ff85dd0bc6179a2eecdff125e016c2ee85e7826a39b22eec92f0cae37fc801842d017202bc02e805b0bce17742f291df026a159c3408e491c1a32f47168ecf0f0e3d3470d80f711ba0ae41598e631cae0a6469248dd80b610b401280190812120c46e80d71c1a069c25790f8a55f02e405782f28f8702ec02e805b004a4a2c0a5c14b0f85477e6ff805b25a224ba803c16306060d92801cdff255e24ba6ffc657125e017c6ff85e3026a10fc21c8ff89f1b477c8fe4ecf804a006420686b9081137fe6ff8135025e3e326ffc05f1bfe04d47fe4dff885a10cc80385ef0be61544067812900ba01440128019081a102439b86b9090612442508787026a3d347b18fc31e72400c76780f7035a37fa803c135200d4abe02f805b026a399232bc657124d407e45e881f23a53c4618f900c9e1b017c02e8fcd255e3f2a701c43f0882407a6fccf0d00be016c21f8dfa925f24bc02f805b1bf637e421f8f0c9bf3017c4978f111bf24b1a497c439125d37fe25a823582f208d26fcc05b0bc637d62f58140925f016c701842d017602bc49792bb1be713f46ff492f80b624bc385c55d028107fe02d805d1be602e405782b9056637e492c8df483fb07fc0fe870a925f179c2f58e01085e37fa32bc05b0b96138c32b892f258e37fa962c851230642348c3800b236524be2e5865709c610b405d80af00be016c49784fd1ced24be32b842d017602bc27e892e9d07183c31748c78072231a740c7250e3214ea497c4e3254a02ec05c805d00b6393c9698e810a924b14497863f0dba3a0a969c05b09c64b4609a8e68a59f16342e452cd857220e2962c5490a8624643a492aa8caf) (q (ReplayFast.packedGroup 6 0x39f47278e31096a0f540d391b30fbe497431c841c817717742168025003208d4216802501764a2c96482ef092e1264273849b085a17741a8838100a2016c1568075086237a2156c42d0bba0d441c082ef0276016c15692b91c610ab624d8483085a17741a8838103fe03cc028805d00b60ab46f48ddd1bbe12bc3e145f38b1a05b2156c1a703fe03cc156435189220d42156c17d131a0ab22f7c5ef0be51f0e0d387c28f73069c3dc45f38be61e1a47ac1a7197123be18c90e886a302ec057802500320d42469c42d1c19179e0be81771d5d0f161e285e7085a02ec05784f725964a9448b85430a8e24821e2c105078917760ff810500b617740a047c385661ee606a90f88bbb01443e185dc8bd30eac2ed8877108915d638d872906850bbe02d838105de4af473443bf890610221c0c43900a10bbe46985748537069c110c0f3236502160da91b280a30a6c042805f00a2088421680bb015e10fc8b28ff88537021402f8051044210b42f485e725110146110808500be0bbc477805108823f92028c8ef085a4b2411081ff010a014402f805b0f7210b405d80af00320a6c701838109ee41ac2f8405191ea0414216805f1c062464517844101a202ec05b80af00be01740288fcd077e406c159844b076a1eac3d691931a1e24548124a2f804a00644b2c49120aa40bc204491988823b5a48ac1b522e523d602f84411e8123be09d822091db0a1c03f48df836a048246ec2e50755234e2168df70f874b1c2f3c5eb225d0efe068805f00ba3d047e6900f070f09641598ce0870310b402f85e71c050a8e151838685df0f0494c42ab83664b3214dc4a11c05088604281ff00be017414d8f851ef608847bf82ef255e0aac1c082a51eea09540578019012a017c6a9805b0f7210b405d84e711da169427b88ef09ba3e421c0d2af0556017c6a9805b0f72129427342ef80be3c7c079805d1ef600cc216802500323ad406382ef07021eec03f8081050a120c1c38f7516de1eb43e888d28703017c75a80c700ba3dec01991ad04ba018a177c05f1d6a031c78f80f300ba3dec05c80b7015e00840ba8ead02d60d3c1df8f8f03660ae418f8d3910721f7412a82331eea0e041d0829705dd0efe0109168844307fc02f829b1e3e03cc02e8f7b010a008422587ab228a34e47c783bf02ea08848b48eac844307fc042829b00be0efc0ba8f1f01e601747bd844b0f56451469c87b310361eb440182b304b2034401980af0032024c14282eb074e211c02e805f1ef635446aa8221053e3dd2110c28503f60884385c6a70ed90efe02f8f1f01e601747bd844b0f5a1f448c980d1006610b40878517087e3e4402f80250032102424184a101023ad214dc3bf053602140ff805f00ba1f0c7e58f3f1fc603cc385429b8f860a6a469c10f0a2e102214dc29b077e02140ff805f00ba3fe47e58f3f01e64a641d083b31e2248b22f2c297044d0a6e1df808503fe033c057805f003205d40be81770f863cfc76a8f69034e024c14d802100be3cfc02e8fcb1fc6179412c883922d240323e1c43f01091c2e517844a8d9b167425445e580be008415982b922d23f7a2bac1ff020a016c09f43bf885a02ec05783bf09f9136615b8d70894709547d343c580b605021dfc1ff020a016c3854387803232ba0c6cd3702d9021602f805b0f7207fc21680b9015e330c7328e1101e6021473c818d1c5e069c8d9915b0ff20e1c1df8e770bde0f1406480d51bca396c6f684a307864afa1e2c5ef0b96016c02f8e11034e330c3dc81d30aea05f46f68de4877f172c02d805f1c22069c07991b322b61fe43ef883d19861ee405b80af0042006406b81d30aea05d40be81771bca387c04a809302da34fc35e85730f0e179473d84b10b650e1e02d805f1c2207fc732818d1c5e069c07991b322b61fe421692891cee035c27181d302ea05f46f280d700b6017c70881a701e646cc846805d1c9a02bc028801901260a6c27184d91cb6237c159897c832b05f40ca42ad806e06560648080831b017c02d8085027639e2042c42d016e02bc01280190a82065428b85430a8e10240c682ad010a168c0fb834b12410216767805b00be330c3dc80850f0e0f1483a85ed225d021602d805f1c2203cc02e8e4d016e00841df87c323661f7411980851c3e05ac366834f1cde0ae418f8386810b016c02f8e1101e646cc3eb9193004a00642048483015e02146f282a10125021601b90f702f602141a7828506e5063621681950a2e009400c805f00b610242418ecf0a8e150c70880f3020a02e40ba85ab11a6379401b88dd031a387c0cf81ad06e246cc3eb91930102032c6f948dd80b6017c6f281051c5e06840648574831b150402d805f19861ee40c687871212017c02d8e7b0bda4a8c49048d3885a009400c84090b563b3c02e805f00b639347088cc30f72418425080911cea39dc03c84ad09ce396c15980d921f2069c0d68e2f24d6387a0cac05b00be150408280b7004224644698de5032a387c0b6818b0281065602d805f020a24644698de50a82330c3dc842d015e00640ca809501260ab446e84a50d7a017c29e92cb122a053c48283690f0e0f142f6907491bb4b2c47342ad80b648ba0cac05b00be384407981ad23661f5c3e888d31bca15040828175021e00ec71e81950281065e2d48dce832b02bc156805b00be) (ReplayFast.packedGroup 6 0x4bfe39a876906061d1c39551b98e9236042a091b90a69277e10e821b13bd36d60848db4a09f1da482752fd809e103297dc6a510594be62a192f78a06467a97ac17b09191c4603e81868e1b1c34388864ea5e7086c4f552f1872644326dfc62f080636fa977c36b0b3a11ac0b185910e520d94164849b04fa0674973802324494bb6109862ea5d7158c45a4ef38e9a3bca8cfc731233d4ba607987b89ccf399c28552d78ed20dac0b192d6a5cf02240f3819ca5cb1d3429c52e38e92109429a5219891a486431352e1808e026296fc54525114b7610e92db85fa0c42736ce6d0ed94b669688c8895571a845554a8b8d4a1a8c54552d78b221c4c3c352d5a0761db2969c4cd0185310e1b3830307120d9255fcabf0d5e1ab45564abf957e1ac46214aab8d4a1a8c5554293a0820a4a701c07d1c054b462a292cf82123d32964c04701294ae617e92b8a58f07344bd52bf913a227c4138865257a0c528e1c5451e9b470c7a652bd8e12147a95dc0e101294ae61098310a55f14540b48590a54f01ec15752a3904a209c432876d0e02147a94ccf450a3d4a263998d80a1371a8c84d5031a062148293fc3df099211ea936c1490afd399e17e8e66a4ab183c929c7490e55368e3b48da2a24b02cc05a9124967347f418982fd16712cf617e8b3ca4a302fc1ce52478e5a1cbc592523f9a6a17f291ac0511221241e0288906a45f053c6c3522d804e00a414180c10901484e0738072a3e705246c351eb838e0e9a8efc7350f121e1a8dcc7250c9d4666287802ca323491c3a851758292071c0ce51718ce62a128b6c1db018545963a285349c5f1d8c37ac73323711bce432889c8d1738bc37986f50d1649142c04e2f9196375443d8e2ea2bf412c6bf51478422080c3175125850600ac24051238a2200b27a6c751117a207c4348f4ca22b1c2428e50f781d613f2876c60f214d43960e681869f273e4c28e50d3a062147a853c7430c9d3f7685883169fb70ba44a94f7d9fb63df42e88fdca137182c6ea50478212411a84ac02d0616420e288872aa0ef14446eb506b8a22040a823c1cd2053474c813c843075540963a18650a0431cd4841501f85fa47ba80dcd87217e2012807c5db201b1bb41d5500389c630b27fed01f0a1536866d0850a9ff342c41894fe78e5a1cc45884fe58372030a7f1d0b123a53f7e02a90ec9bab1d7c6ea4fcf8a8615144d64c2b8a8615146154fcd8e8a1caa7e5c2bf05ed3ed685983169f4f050c229813e91cb01444724f93a3820c5a486c05112193e460e681809f1f02cc0588283004e05aa7bfc0f9023d3dee8fe90729eeb06e40fb4f69840608aa7a6c51d1e8b1c241894d918ec636427a0c6a719293cfe39f873b06862b6278fc50b15b13c462a18545160139ee3af8b2c89cf39ec2734ca981a632a2786c5a524a133d60648cf486a303541a8463b81a618ea785c50d24693c1e02b91709dfb033c0e947ef8d621fba77dc4b122d935760da8d5c878f0ae41e343c181d20f0231ec0390c793bd63c190769dd706c49364ee58e7248fa76bc1eb21293b56161915e930b03dc4c24d57806e355a45dc059117522e601888b89c27167c7094dfb8b3637ea476c1c111d93b460e085f2832b00dc0ca4ecf8d42451a75ac34b21a53ab634f92129b530b3c89148d78386235a684c59f1b5132960de8d08912b0384652488b818e2252094c129111539f63b3876902e200a43b2816f017e12040df80ac9cf71da4011876523e5372e3598dca8b1707042c54e778f1247aa73ac03d24a9396e1a591988c0307043004e3d858e411a708ce111c7a025a726c3d908f538f600e801f04fa030423d4e318c7e1e72717c7050b01384e0b185929c2302cc05a827d005611ea706c2cb0185380e4088859091937f62ae81f50bf937ee0b189549bf308041244d978e66365a148d0410521203e40790b110261ccc18887030ed937de82f85f89beb158429e4df38582093a6f8c027003608aa6c4cd890006003c6a043c1878207da6f6c201049937a630886b30c5d3796068879c9abf1ca419f4d55a202019236cc4cd05961a5c36c479d9abe1e726a9c4d31aa3070c2e44d3f8096047a5e0c66b0cc62f0269ec69f0d521a9c6214d0f9da23d9a2f3c5e723223d3a677c5a10a51307e3368c1e99c319b433286751921330e61486c3185932e63a5860f0c9d28fe3318677147d308e611909a995f039417b4c27852e22b2611c4391c0528f660f8c230cee28f260fc6790cea29e2532c65b0cda19ac6134a2f9846198c60f4909806224222c5c1010b15263602d80db19dd2586882812692af036c69e49558a0e1642490c1c120fd24663958975122f186c01649158412429a484c0c714c9128e7da8259094523b626592ce91a7234c47689550436255a476c21704322582469c93b129a087449e46d78e92193a36ac6d501821b5a2eec2c104950f1689281568127012404941ff85fa412205dc63f24fd014621681ff00a202ec2ee83c5086e10cc7a292890bba02ec02881ff078a10dc02d84331e8a04144848df51e8d0f1602d81051c2a10bc1e28e128bbb014421c85dc8f8716ac0d045dd80b602ec2ae8051258e10c47094381869e0a0a1a8c17d11d90bbe3d58062846b062c04a40bb80a207fc17785dd070202ec2188234855b44542ed423591a604ec079805d00b6)))) (q (q (ReplayFast.packedGroup 6 0x426c0fe46f98df2452a0fec1fd193912664108c6e80774d1401d8c750932151455687332006249437d8d80924b2ab42a29003233d12664108c5880774d143f3849900762ab49a94829868a3732194c4250dad07f69a584250e92054e48a86548077323455d876115162a343998761105a21bc281903d00ee1e6485888cb105205d41a78985124a2ddc17e873f06520c4485e81fd0076054a546c73315761e648588aa91bf62d72545c3030ec21ccc55d882d10de32342818c3f08be40f40a48dd50e0e220e1b5909f003a42f40828a8d11591be62e783aa8933208455387610e66126455b8b6905fa1e648588311042e297a24cc8830c1a208455387610e660dac1818c6d08be2474416886f0e9a1be42a084990a02499c972909f0b5a49b224cc45f0e660dac0ba834f209a40f42d685cf0292261424c8df506ca3c8421081e724491be63b0845f0e664a2437c8dd49107208461b460d904231820a9c761209a220c81e81b10c1a03d40a947e7a68a1f9c545882115f24dac5908acf16162c045888b191656140c22f8dbc959f1f9c9a2882126d62c845458af9162e3f9c5688acf226e2b4a567ca8b162e3f9c5678ad7226e2b3256bc5031b7a233422f886523762b5a567ca8b226e2b3a568c7e7268a20849b58a8b15f22c5c7f392210a162b42590caf915aa2c845878c3316291f9e9b593450fcd36f626e851b091221644364c338e7e36f23f3c82118661f9c9af919d19064ccc617535f955a151480192ef16e64d4e2a292f68fcf20846198abb0fcd36f66de88cc8fcf4d7c647415382a61f9c00b4c3398c22a9c61950a5a14a1d42619cc6f26a6400c559d2ef16d12a9e55386b10d462aca553cc330d4a2a9a825d04b22952c2654592f6951b1e049b64a8b95162c24546536f9afe2c3422f8b2ca6d74d14410830306d624549b59365213d4db60cd819f01ba025a9b5c30306c20d029b4cd7f18a6117c64f53678a0640f29b2c01d00561022638c7610ebe31c29b1c67518294d8637d919e915b4d2c456862e9de71cdc77950038ebe400a9afcc1d18ea151c97b4c3b9b26209c18887030dfa360255dcabb0d461a945544abb98761ac455d535d8c2a184c99e535b86d64d2c35c862f07e2080c99e4c578ec21d7c62b4535989614d29acc40326af493431753458d72100c1f89344a6ab19dc3318a6ca69b4d3463093538a9230529a8c2e1051d4d3e5ba854316ad3c7e78f8b2ea69b15142a38c1ca6971c9c30a909e97a72f4c5f44f1185be0e9257ccaf916022c842a18b1095f34d2c788854915f14d2e57e8547161d2f4e2a48bd2a6932d942a38b50a68b451c9a2933ca68f1cfc39e8b7c962f1d843af8b16a68b02e413e53438cea27ce33b89f2a68319d457e4b098d622c2299fd33b06c94cf61b5933b005a057c84f533b86120c2c016511380f2444a99cc1e70342036c0a050bd8e6642f299bc75f22654cd63b0875f18fd364e4628d92a64f232c43d903ca64313842ea52678e6e1da418486150e55308634f8c20a37304147fc4f459e8a15f28b2c69f22c946768ce86a30d4a2aba8cecac70d62313a556c69f1559402636a90089bf70bf452482170621216e05e81c3216912666fd8d09156e12643528dfb0ebe1ccc22c8c4b233a204442d8ead18d61d0c990519d893237ec62586a50ebe1ccc22c8c5918de2044465885b10f63ab4635860f0e92499c5b4873f233a46e2933c7370ed21164181872b24ce1404993858126460524621878ea6471cdc35c904ea643183c9914dfb9bf64c82991d0ed233b1954266919c8933126464b92098cde2a12818c7331022116c81650038ec23202688c105038e066a615c1052411126661583d90e66116424c8aad241e11ec2608c8d13b22b2462884e1264512666158499092e0fdc2488403191a30846368733266a4abc08f89d9185a400c08485431a2240c299acc2d19024cce2a192f6a663085c96d52ef8e7e4a22615c3d909324c9c9778c8d18421cdc35c904f07ee31b4998878b1856320497bc76125ed4cc61ec8481099a312c39b86b9209e0fdc3c790ed265f30b43328c9aa65b2054995c84107554c9e684847e830f073498b8186a6330b943785219a5a227628b2c6ab158d30863558ac893574c140cd49198ed200b41848918893345946fd859b0a0e16440a4845918424c9c98d8c8d24324c6c2cd873909320fd44d58c9f26564c624d5c9cd0cda26aa995c78b24814ca61438316984345946fd8459264e4c6c610921998a248644ec4c2187ea3082993d1651bf61ccc22c83ff191a2ab41fc920f09ea314456489d920064c8e444807d19f145969918c4b0a0a4592556c6a90d562ab2991d32126453086335867518414c9639f8b7ea64719ac64b532187fe4c7e1ec847e9ff33fe437b870323c145968b28c9ea63b07342eb531b95921abc64b53198e6630245648c97043a4c6c98c8f90a637041483852198e662b2464b807d043a123490c88590dfe204298cc7ed0fe642c43b6870306294c5e39987ed0fe642c43b68703062545962aa9164a62b087496a53138e96186c3955311843a086c4f4509fa13e0d927fcc72d1ff14c3e3968d80945319c451444ff89fe1d42986c67312a54c2e817930987b24c1e026840aa60b04148e94ff9a5121e6437e8ff8a6071cf462653018e92246296ac73325a9) (q (ReplayFast.packedGroup 6 0x210417286f90ba20eaa595c74506060d245954c2b8f3242f4435911496bb00ec55d8b5d185619bc4f54c2b8e5e2c64801876d102630ac10e902c91f71cbc47d4c2b8cde280a3adcb1b043a1db481d875a9843205442088dc96bb19bc51b4b198d3e4c6a3adcb730e8e0d24336875b0ae23062562c1190ad614a255dc1630b3e2aec3a2850d0b2a49fc2b1853a9577167c0b1873506d61d142868d6b254a11bc5628abb26752b163b49179213d2afe1a48758913f204c44f4abb822e023c0cf429185ca0a42421c3a710860c4a555c05f19412aa62d481632379122622f8488954f17342444a9995562afa49ac75f0e6223ee8438ece915b14e429d84cf0b91220e26f848883930b3c937403b8076058c44181c9254a2a620e4c03b06d6058c2cf8d0910b622b40e48e7a915b396c44147e78ebe4bea3abc0bf09ed18ce33b8a0882a705248ca403b8076054c58d403b8c660fdc01d815310422c4c3198aad2006054c1b5873111f6232c43d936f084605243bc87e68c67054c591815310422c4c0a9863316351be617287a48c6718cc2a18c2125ed18ce0a98b028c1b21ec2be41538c1a396c0a941ff8e860d2c8cb4153910620841b581530b3e058c684885b254a2a640e48bfd0e3a2a9c3bc8aa90eae04ec3aa41c982c60dac441859f1a124a9454c83030e8e427c456801d0ef22aa49b6812d0ead054e8018abb0e66220c41081c903fe054c3198aad0eda209c37c8b7315724b6c10b8a688df3183c3999003155a1db441386f9123e2d8c96d821318ea18ba37cc7330df2247e22f88888df330dc97c8c1083ff07248018abb0e66220c41081ff155a205446588af109e1be46ca891f0e662ab4416886f0eda209c40a884106d6140c49a8c4d158a301c5be936705ca05249a58dbc926b1ccc465884f16320bf449a4b199196213c8f7893598562d8a37cc82106d634440a488a10df1247e61c8c7d15722fe427086c3263122863a38b5c8df3247c8018aad105a21bc37c9367189a199460841ff83922aec0ff83f710421a7c80188a1123f30643328c7c91431ccc37c850325ee150c5ac901f185107fe0e488830d3e0fdc20190031042228462c891f26ba07fa450c6f925ee1d1c58c46f998d6199460a41ff8e8e4bfc2808b19233d07268018abb0e66220c3a7882106d6188c0ff86310c1e054c3198aad102a1db44168841115e209c43786f9085a31b46048ac9126a31446408b7f05ca138496d86f11b7a0eac10b90530cfa05240e781c906fa22846b88d7e8df32ab48018eac8c67183c35c935882a7220c3a1928f0c1e20841b592ff268a34440af8c330c1e4bfc3a188211ba61de43aa852b02a507fe41090030e661be47908aad102a22bc6368c091592314464d8c8116fe0b9427087410a061bc431981fe8df32084801873306d63c845568d11102a20b40a4884110de31b46048ac919020b9437c92f69e430fdc9974ead98da30b497c8c809cf72ff439485951bf7132c7264d95986e31646358c2b88be3ab25fed07d06c92cae48a833e957b04ec6ca4abb9106396c1b58b2b26961ccc441882118562aec5fe8c8d157a1d7c40a876d1082209c1728dbd1a222dda6dec2fd25b60eac1898213038e0414317878103353446181909f115a0074015877908461022171c2e305ae25f2553d34b0fce2a9a615cb2b124e2a66201935a93c72a6417489e29657220c72d816318e20524399882116562aec416886f191a30ac6304c33986631d63bc84229867183c3178dd3242210941008654985730fc9b38c7496bb157c5674b2b82c631c43998c8d0d3e1db440984030d722ff44938abd26ba2c86976902c96331504567c3490eb5220e3068b2f110620841b5803b02c64d143068fe70b3e34242d68e7b155a2c4c5678e7b16262b5e2a291ec95530dac42d8769033a488c05a8e110635220e591860da68a00ec68485ad0c1a323c5848733155a0dac0b1859f105a217462984e12186071c0ce850d00f6165422c848a8c1b00ec5548d090b5a4d14441860c93571384852488386d6058c6218733155a167c41088830a8a26ac3af91ed159f071c8ee819a935715141b581631886167c9928b7f05fa30ac8f048838e6630dc636875f0f3242c427090c316d2071c4d5460d8076058c9a28aad1552310c3068c8d0ebe2ddc49382fd25de220c2a383090616484460e4aa98e662aa456b8ace962f0bf41d58d1121792b5e9a2803b1a122c2439b836b0ed2167c3c7878702c6216c2d6919d15ae314c27090c3038e488c059839d21692c263af8c9e95af0dac0b18303213e14343a69266959f2aa46474ab7899611ea554c36b0076058c2cf934510421cdc3b48aa90f1e1e1c5678b0906ea2b5c5568733156e31b499b8bf096130dac0b1836506120c2c85a80b924212b3e1b581630e662aec5fe8c8d157a1d7c172881520a621041ba83ab216a071c0599222955300ec1b581630b3e4d145548acf15af15147a6810515a74db4568c049033d2b3e33a8c1c955320849b14aa7a0b6374c2ca403b80762c6c01d8aa7165d0ca63078328954f00ec4108b2316261514410934500762c2458947e7915a0c24185921083fb1d248fd403ba68a1f9c01d81fd19052a3636b8a8b859e0922492c42508ad126617e90bc83fb126464f873306d64cd48ce882d10de4da40a48c5308be) (ReplayFast.packedGroup 6 0xa2c146932aa5f720543cc884121624ca41d552f9884a158422b52f3821247f23acc56f0eb14bc60268408a16742cc8fe4cef8ace33ba974c2c522b1313e34f86a9189d4b9e29d90890a714a4e6c48eaca5131ca46e6526d8e361c74081524ba67600b4088815f20d5491606d8096923f167c48f52398e9a14ea88dd11b0159488e324872aa4430dbc0f88d42a413140c28f4d3b83860e6a48fc91f0b2a34ec0e080c296cf1d2c32a4b4f969e2d9a80fc74b0a12407a8fdc615044618ba8a3d14705052d5e5ab802ca10f421c60551ef805a057c99f48e38e9a238a8eec1bb17f947562dd8da4a37b1d8c3af8bcca3771d843b18bb8a1071d24841519d8efa06828cbc1c306c945e63b38d8922e913ae0b084eaa2eb143491c475781621d5a743c6110c5e013c7434d6d804e35b28b6cfd11cfe09647f4514b87b200b25cacb95172e151c5d54b958a8a2e52884c02b004e1d9c0b99109017e44de94580aca22b0f9423c4b4fa69215245a747a38f460c427f3c7331fcd42d663e8dcd214b0b3412546df85a21b7a84dcf5d07463d3a844c4cf0855421e5e7837717012d5e2cf851502c22d5c55b859496af167c48f859108f60584844415d82ba16425a8c07909724ba25a7cb4f16a215145ab507d8e96407e6c4872aa01b1ac414a5003834e43e27ecca19144e0ddc51b4c39987238e49498f96972b15245ca4f49842e2012790c1c30a793c3605980b107353ab63a690829d0f18449ab4d818e5a4d1c6c04d89860a3a1a510c049144130e66c48c389d0f0c1c01644f7898a13da73dc2cf049536567f78e8720323f647a482651b29231e02b88c69caf1bec28d4d9581a24b326c4c25f04a63922684d21119571d3428883070e5504562d48509005a04542944c6ba69a31aa63ec74d067d2fee04891e897b31ccc6c84b67a69e2d9a5e9cbd317b22fbc2a18bfa97a72f4c2a3854517a931ae6178c6f0a86323a628c1eb0bf530e67d892931cad2cde1868974957f01646c44a9981f603f439541e783ce45b2235c46b1f62097472b491f8b3e163a486c2ff05fa2cda42dd00d0bb11f9e043819c89e3366c06180871e1913ae28a859088d7096c1328e4882a7133493a411d8d6e1d942d2909280471f9c011811d007616942a0878d03e217f45ae860309de13ac2788d0906d6054c2a3890d162e0e2c2354153807616942a0878d03e217f45ae860309d613c41b5815308d70f3415f8c6b22d5054e277838b12222c5a08ec03b0b4a1f9c2a080230f1a07c430184ef1cb619b461740238fce150448f80230e720c0c01d87691bb214143a68ee5023a4aac54c83ef1955008e335891f0fce00ec01186f90e9a15043c48abe804711ac3f3891f16321d342a083030076216c6288c0b0046400c397876d108e20b44378503060600ec1b582e50cda31f40a9485b8a821e243aa446b987231ba011c30300760dac0b1846b215a427c1b284eb00464bc20a9c3a507560dd40e3836502a617ea235c36b02c6427c42d827308d511a683d90d508d2420248fc66b163236545658b090e5e247a42dc03b06d6216c0ef85fa9b7b0c3c28f4d9580761e243f38541116935c63a486509a2319c45ac4d098ed200ec2d2873906d61e343c381f1093e180a655d17d0c4132860b1859492130a1c48447e790421f9a640c0b301620e7254cc769153131fe3368b0098eb18243424c6b804609f23f3c66b0fcd2ac63a5865090ab1d7c63647e790aa31ac01d8ab10fce0c0c63a92f7190531f62778c2e923f1db4413891e98eb4cd43f38ab516224c545b34c6b8076156c3c4871d0ea92ac62dd8d0890ab30e43f38ab118de215497b8c7e98a32ac46414c4d8b4a1e242ad8c3b83d6180a61cc03b18671e243a2855b0ea92d761b5815b10b5183630688ca90ab21545654b2b838e4cb2235c36b0076058c84f90ad0046030c23585bd1c251e462778790962f13c427580c291f7141456341cfa48a40f201dc8fb0076322401d88fb192e20840e788fb00762cac58b872d164e2b0c61d821714f52cae3528ac2962f15146334ac9a5de2de2563c2fd25de15043638528957715145894ab98ebe4c9a48bc619122d1476433851c95630dac0b1850d1a12167c1b2909f0b2a171c2e28023005611ec973910c953343cc989933c9523475476748798f3221e485883110e0e189a496c5531b9d24a60278caa91f719ac0e7c1cf007632640e788fb1595247e59792dd170123ee0e78c9f039e21563f38b09165e087447d480d901a21023f3c6af0d422b1a3adc7270dad1be633789e8839f1be40e7803b19111be672d8b5c839f396c0e746c7820a42f2148c21d052116c60a4819a891715546e74291a5e62a420e7c03b06d62aec80181cf0522300c63c8a99188e325c593873310222164465887b102a210422f8ac30e8a1384172848b0ac6208403d8c670eaa0eac9b3877b22e90a4601d81cf15760a443978a99200616c4558891f159116c6904872f20062a6440888550b62087476745b18e5e400c48f8b0c852300ec55d81cf0e5e2a64801875b1571073e5ae803b0b562c642418abb2006300c63c882106d6325c5618b2718ce0b9439987e7102a21bc42081cf229605245958b1716f1073e399881510821f9c432850305ca24b449485b10b5e1be436383ab039e173c925851d2326065414846f9902a))) (q (ReplayFast.packedGroup 6 0x41741eb84c52122017c1d085cb031a03240ec87f922b6148c9c187390a9e044c0e3807b11ea0f5c02f804d005a24740d385b8923b0f5c02f804d005a1e5c9ab45b9a36603dc2dc93568a9f013407c891902e5128e0c683c9038e376429293830946051c08c834b1359128e08c867712890f261cc83a10b96063406481d90ff221248d69183038e1e342d08dd90a4a180c9c18517085a0fe4221938d0232482c1e4894d0cee273a1e4c66b0cb6153c73c8e1d1cfd0e662d0878d038e376429285fd0732180a01cc0c91c7a493401c84a3079238d47ce8f99086e4e321e4c2b3047e096471d8e070792385a251cf251f4a3d441e48f94807303241bf80391cb2386470583c91c8d00e601c938d00c62dbc25184371f6d23d61b7819c8d1f45f413d46298996163493a43bd837e0d8469943af899649d20c6c18d1bb108b62b9816c831b08b49c1817502f216e40c6842d2396071c3c683a10b421ce429285230bfa13140e183af077a0d9c920838b07120f4426c80f919791366216849f098a013406485cb11ea01540d381d70ff21fd48d684d91b3a0f5c848905d081649bc31486b30db6194226cc49f098a386448e86910d1e136248ece4d0db6136671084d91c490ef69c1822d0a4a24741d683bc902f205c175491d8b421e340e385250bfa05d4490873923960634064938302f216e411683a10b961e1c47a81a703ae1fe48ad891c9b3b383c01880631eb6382412c913f1ead247624f81c3098a10b40938319073e02cc27c48f59e3a110470243af875e1ff2116d383045a376429283bd838e051a116c1c70f1a16846ce8dd90f1a071c39c85a123960634216938302ea05e42dc84c5077a0f341b3892102ea1e340e387390b42472c0c6842d270605e42dc84c5077a0f34026852306da1e0c2f180510742172c70d822d07e6383c48e8d6d0c5e23d470fc60f20b924761b687830b7200b430a862f239e081c8488e1f1e363d6c7b28cfb1ead23d607888f4845b0134028842d01920e84205802b00520f5c116891d034e075c3fc91ad1c1e382270dc18d07fe0d2c60f4e0f886a10e471148f5819223d448e4e099c3e3d4c7ad80311a1b097c031491d9c0a3c7421b8f1a877b0ef43fe45b99cfa16e23fec787093e34321c1c7fb03ad06366ec852502f203249c185cb0a2e06341c18e051e3a4e3478c87b08707071c3c68e1b0f060e0c6ec83cd02ea03e48b443838b960e8406493831bb20134292818d2396386c24f87830b421e340e385fd098a05e40ba80ed09f20fac2218383271a1ec43fd81d70346029c05481a90ffa49f40a383b31e5a097431c879c8ffb0e843fd81d70352071c0a383b31e750e0e2d0878d038e17f42e583830766051a1c1c3a11c1e0e0c4908e0487070d3c1c180b703824cfa1c1c0ed098a49f40d481d70ffa08cc1c182b91c1106360e38dd90a4a05d49c183a10b96145c48e80f90b421e342fe8ed10382063248ec1a702f203249c7891c9e3320bc2a54e1b8f1a1684064938302f2071c6ec85250bfa05d439c9241124216e43c383a10b96145c70d938d0f621fec41781d70352069c78c854b02ea4dda78cc3ad1e31386e3c685a101924e0c0bc81c71bb214942fe81750e72490449085b90f0e0e842e585171c46386c0d4938f83ae1fe4424854a9c3b0f5425a84169c3738741d68e1aa71b00c4032491d8192388c78e8031034e24740eb538b816202fc27c4e4d898239328e5c1c70f1a16848e5538580364e129c4c30106a94e1e0e0816a845b013c01683f304594e16014840a966f00ac0148b36a223069c8888120a707071c3c685a10ace43643014ccb81ae332a9c0c209058e09229bfcd73082e4df6007801508f934062178d00a6f716546fd8590a6f311c46b5537782fa05e478289211ec14dd69b78d8918f94dce2a08e66845b013c1165371848a089a9b7c619084e19529b6c4cb08f14dae394871d0a7140863b286b520414da623a858ea6bf144429d4c518ada314229ad0810a694d76027914aa17342e42be4de585663792526c69f0d5229329adc27704d200ea9acc1b902d50ee60dd83b8a6af14cc298917ca30b014c8c25353841609329a7c1b5044109fe16380c282ab12d41ea841481eb03d40d28154842309fc13d82110d354d362e781ab1df90ec61dd83b10f0d4d2e34b91ae892b03842608495012a007c23c50c389c2430a999d333108125562cd8954a693034403353478f6201929a2c76311131aa4444533d82c61ca41b2533786ee4caa6ccc5a91b314cd634b847aa66720c4995532f8212474a995c2ff06a924768db806492234cbc3a48931123a014448883f90cba24aa27fc1c709fd24769958927265e4ccc39d805b0282041448e85450ea222f44348520a66744bc0e385ad0e76247427fc54509fd4cbe3a28938a65701442b08910a653166c2c7532786020ddc192531b8c9639ea1a8c03706a118ee257863a98eb1a8463a4ca18b3e3282562c5a9158926360e1898c8c7b032c31e4ed78f123b5a6abc0c91aad47562cc91d489d7167c27551fb8d7647ea923c733248d44263b491088eb31d1c3c483490eb14c6662580ac9a070af468150c9834a43226a2c1a91a894b1602a92c4a62b20243d88063000e08fa6a0c63b086642344518013000a350297dc077221d409e14592fa851b409c8fe428b8ed6) (q (ReplayFast.packedGroup 6 0x68c05e8322a7af02f46ed809d057a0adc74b8e93041206fc7448e8b08fa4f56747803504c6129c9e9c319049111f64588393229d0bbe02982bb0c6e11f43df800705dd4f4602f80c305864f229d3d3cd274e3a5a9e7c6c527014f3615a82bd1d263a8c07684c724f91b1607282c10d8a3a529e5c6e51d394f263738e92a37f1bbc74e4ce799ce049a664c1b300aa0c7c006918722aa46fc0088242801b002c0068cc8a78f4ed474e5125a20244d2882c3b311ad42ee0da8e889a2b0b3466b8cd3004e03fc68a872b1d5a1d241284d15804e0b3432193a504a1162e89093a50fb61f2c74c86310872106a11fc3610b16017c0e184cf221a03141648cd719a608fc74980e5229e376c74790bb1d22238418c8d151d2942ee9c0918d0e960cd4322872a88c33a5489f8e8e847f0d842c584cf0386443466b8cd3047e3a6c2c691250a6605cc34c90ba847f08fc1b0858b099e070c8868cd719a611847c7c52d1d3d11860628055095a01e44be87fb06c2174c23081d702ea0e848b48f8f21d2006c014861720f908fe02a906d211214b474d80291d3e45a40ba8460802b004c00a91b3220a08fa429c85110a6423487d91b3278b004411f53c380b6039406153c1869e05d40b550f58566497c749497592ea43d222ec45d03ad4efe217939ea77b18e420b53bb8dd23a4a9d9c0e3225a376c9d7825f006a4eca9dcc44700e54ede05a8072a76b1bbc74953b381a6019a9d8c1371d294ebe219842f1bb604e474f53ad897a106a9d5c06904ba098c7488df91d1d4ea62658588a74f4e049d2c32f1d294e8e2238f24a74343a4745539f9d3e4e7609e8e94928b036415d82590866251294bc58d189534b631b929700060034696483990723a229cdc25f1d1d4e661ac8371215123f647e853ea72f0dc404381a0980f085c5934bc9980e2f241bb8b7ca72b2de4601837717894e4e297852b0e552a4e54f8a9306ee2a5a9c8c5310a66082a9c7c0cf03a1266e2a28aef0a8a04244cd538397de26840848af4a6ef36246e6415d8b3e0572996c7bb22b60a6a993c73704614ba60d38126a57b4b4453551b1818e46c294dc04d023d4a5e15d825d24e13af687c92c50026105271ccebd04ba095c71c4ebd9f2e098c72441e383c617ea6efc1e30bf9377675e8ddf04b6377275ec25d04ca3af2949c1c10b0a05ba922d2972535482e12b825d1c8947d67b8825d1c4d3e5613182571c51391e07f816a9c6b391c7ca8e351c8e3e5471b51cf96d22ecc1bb8bf0a39727c44ef8a309c8f098413182571c8d38d612d8e34a3371d8c5cf458381ca3c9224bc4970b060eba8cbc109257a42f255cc6a3157144ce0e690d0a233141492951158d3e433608490bc8bcf0b942b243c98bce0f22833c72d265941462238140a03b1af48284fd3849219427e4c6ab22653e5612e826504c63e527d2c763039a4cb27ccd18302a93d9628285510a753d6e0bc81d291771494206484b9176212c7754dbf8d7236fa7abc02b00520c327a9c2af23ea45aa6b5c0290a2635ac9c3858e9ea31d7c34f930e913f1abc14a889f0c4d3cee210853a9e5f0ed446b4f2da4fa1942794c0f302493c9e4e8821b12a53c9602180729e37086c4a84f19819e019273cd12110e539360f885fc9c63419c0aa4e25894235a2426c0cd02aa12144264e218366088270ec1e30b8617f270dc7370e72267a70cc6ad2429385e39b873506610e1611983849c1f0b34937458987ca16242404e0b9ad63826490858e997f007465f4e07809a373a702c7610f31370635d862e9b3b4a4c0164d9989a64ba2686c4711c2533ae0e09196999f143488a48178502097c40b4cbd8a0a48e203fc17d006e032403f86b1032900f601e9244992344dc1ec80ac964b14146e04a7f809a376253ac4d323c5280607c80fd0b21090615c8240928b12f4718491d818e019a3fec2cb05051a2e3a08239264d159681983772199153e3af868a89b317e407585fc89471e242b2875487a30f447e486351fa50f4631c863720390f3636d8ceb0db90f2674f8eef02f23bda198c399066229e432d8a7e878729e4500821d13d10eb610b821916490e6633b866b0cc629d2198c66f0cce3242140c0351a190766132806a831b00d40324039838e37640c680c9270601ec1d085cb03b21fe43fb915b23260e641e485b906620f0c01c91630159084612c931483f3093c1258333041500e619885a10e72424c3c68787038e03249c1818d1bb20e842e581d90ff2456c3fb919307320f24251854f0b72149430185fd098a46b49208921078646fc0268147075a0144089834b050207e401c8631079a1b7410843cd816618c467083ff09f10a06016827b05020f74165869a87871e342d085250c0603b439c85fd098a13e42418081000a0f341e18146879b466c8d987968663153c25183c90742172c0c680c903b21fdc8c987e3038e1e342d08dd90a4a180c2fe84c50a464e0c39c87710f06127c3fe83d1079a0cc41a78389071624744a2837f197a44641b084d8997b3cc470584371e5d25161a787710fc6148c29287391aea136488c8f291c0e10dc793491d809a18b466743318b421e3429285fd0f061ce430184c50ee21ff41e683d10a46127c26284f90166070c1cf83310a7516e66ec85250a4636622a7c5a10f1a071c6ec85250bfa180c1e485bb0b86) (ReplayFast.packedGroup 6 0xaec7518057098e43d277dc4b3097a3a744528e98913306cc02a823b0f56448400580130f7e0ae415a8e911d264f3c6ed918d0c62192c44c8e989c7b06cc69c91250476355621f80649a7306cc02a823b00060024002803502423a3c3ef915b2312497431888991d32192c7518ce789660af48c3496184b24d223eac4e909060f1c832447d89a2015c20cc2c527850f1e2b985b286470b148ec42ef9d2608fe3738ea2846f4b1420a406d87ae42240368e910c963a8c0d1c6e521b23a72036c06d21b23a7426793b11d1a015c0d1823705620acc9e18e92846f42243188e89034e071474b823b25f608fc745406da1b23a749d88e8d1d12069c29890890c62016c02b8cd719a602ac2598ea31a5e068c0e28e971a0a0b446738319073e01b499d41c5863e258412041a384ae096c74787d51d25015e02b8ddb034610b40588f2480af068c02b843f1d39068e02b8e9d034612c475083c71d323e3c0e28e9100ae3a740d184b11d42070c74b8e89063e06f474681c121fe08ec2e9847d2221068e02b8e9d034608dc74b81bf03863a2487f8ea105de3a7c8d987df107a3bea177c2ef064508de02b8e9d047608dc20c8e8888fb02c405e83a107460bdc7494419838a3a4402b8e9d04760ae466442ef80ae3a7411d81c51d220bbc03b800300163a2c0df8e891d2e355469c42ef80ae3a7411d8237038a3a440d1825d1e0e49c211dc0d301ae38f211bc631078e3a6411b8ddb088e0f1c74c80bf194d08de31883c71d3202fc11b847d194d08de0e28e91057208ec11b8e9705de106223ec1c51d2211f474f825d27c2000c9ed447d878e111474c43c79d12015c74e847d1d1a12bc06b8d411bb60f1c9cf447d80ae3a7425781c508fa3a421e3c0571d3a12bc0e28e91078e3a3423ed3b1037206ec6ed8e8b1d2e034c19043c780ae3a7421784af0ba60f1c3ef925d1076106c331854c878f071474892e908fa4f62191d39d1bb5015e02b93d680d342344514057838a3a4412e8057019e3a340dc81bb1d123a2c74b831f06460f1c3ee908d000e43ec3d880690c62090202bd10b038a3a4412e81a300ae3a6431c843926fe3c1e15c8e9708fa0bbe880806a80af4f8c9ef8e9b00f20714748825d23163a8488581a3016e335c66982ef1d464f8474f805716de018c747802f000e0f5c82e87490a5618c4320872b250a4cec8a78e9280af01e40e28e9100ae068c05f80b10f561ec48d69145024645cc3fd8f0705663a5c0dd81bf08323a347448e8b09fa43fc2bb85cb02ae15940eb53e1838a3a4412e918b1d4211049f053e3a7be3a6c03c81c51d2209748c58ea1221610b49f0c06b0f5646b48a28f0708fa3a5a9efc44327bd4f6e0e28e9100ae068c8a080771d1606fc9ed4d2d84ba0aec69653df817e02c49ee510b838a3a4412e80bf0162027c8c58ea1096e3a6c885842d27bb124427c510b813e442c3d5806aa317071474881a30386462a9edc8391d2d4f6618f8e96a217451404f81c51d22068c885918b9d2e4b34744510b837606fc7468e8921fe228a834c0d501a238f674693b11bb511f60d181bf08fa3a22681c0d1050101a6031806901a610e474e905d1d310c8e0dc8322883306fc191ce3d1d1107169ec93db038908ce9d28e96838b3a2483481a31bb608cc06781c51d3e049c84687b1088201aa119ce8d03763a5c0de8ea103723a2c83480bd0412092420c83191d46202c25f82bd0fba0c8c11980d11a05071683481c51d46082420c447da1fe46ca0e2cddb019e068c88593db2316000c002803522aa3a3c15b81c508fa3a4a8c5d06927b6033c0d193dd00c6002c8c553dd80a641a40d180cf27b6129c8a08e8b057a06fc74b53d9a70241a410484191d461b149e45069a70241a4362931b9d2643648df50699bb602c405e826304ca3a3c74a8e931bf20cbc74481c520d23a3220cd31b1d324f6405e82491d120c6412586310346049c3ef908d24ba1ec49ce8ddb087201a40048418a7b302f4125931b1d32092418c863103463a7c21a8e89024e1f7c846925d0f62106420d8009095e01a474e93d7a1b2376a9eac7df24ba106a885c4bd097e3a642968ea09a07340c74943cf801e1074318918c838b376c0678e97017a02dc66b8cd3038a3a8c1e793d904c63a3c74a82011bf246249eb8333065a0c6431886431d321cac21c93d51d420704745880b0fbe423492e87b112ea019428a80091132105c74e84b522154f669ed8ddb019e068c9ec8e8f006a449403153d9838a3a8c6ed80cf1d2e4f5c74c843927aa01ac75087ab038245868a28e3d90163a2a1e7c1c51d46376c0678e97034602f474982651ac20c648b082331036353c1e7834f050a38f26b0cddb04ca3a5c1d182b5019e37e47478035102e0a1410487db0f9609f474c86310d2e358474d41c5a792376c06781c51d1607047508e97017a02dc66b8cd327b2098c7478e95040237e49ea918906660cb474c86450e5604044ba53d9a7b24f6e18c9380a7b33a5c06781a322c208cc68153d7817a192c8bb53d5819e068c05880bd087212ec55f82b51d260a5c17941c5a7ae068c6ed8077038a3a6431a84bd08722404191826304023a3a0e2c1c70292071466b8cd327224f5c05e8ddb064612cc25c8e9d1d364f541ef80bd016e335c6698df9009e41748a58d890c8a3ab2191c0f700ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a240da80a301e20bbc0069154824b08f474982bf00ae0c640928e94889b309c74b439d99923a5c74a83b3244d0c8611e8e931d1206d405180f1058a1e5487c8243814a3a2c014802700f2090c74d423d9d1206d405180f120d208f46ed93b11d1a0e7475190f9004e01e474d83210d2e1ff21ced0691d1206d40038e9901460cee31f825b01750c860528e8b1d1203c41a783611d2e0c7c46f833b1a9d08f68348e89036a001c74c80a51d16028c014802704b202ec31f8ea3047a01e474d82cb0487133434b828302d2120211ece89014606d407890f8817735cc9be841c814b11347499069064202ec75180071d32029425a934b1d35029611e8e97073a008402b81490052006c1218319014a0e7a121c0771d1206b42268e9320d2090a11ec44d047a3a4a226c0bb1d463a2403b80071d32028c0108057058a1e5419080c301da3a74257910e864302ec7518e89035a01dc0038e9900aa028c25584cd098e1f3474d8e9d24ba0f541ac8414847b0e74834823d1d223a2419080071d323a240108057095612bc0618e9d01ce44b46ed8cfb1d190e7605d82cb1d4502ee11e8e911d1202ec2268e9320d20e7418f846785923a5a226c2bf0177001c74c823d1d2218fc74480f10042015c22680bb018a08ec83482ef01863a74749831f098a130474b8e951d423a6c1d98cad109502ee0038e99097a08f4748863f1d1206b403b8055014647fc3e690fb24ba119c749825b0175119e744823d1d220e7474a831f1d2e113402b8124873b001c1ce8e98889b001c74c84bd047a3a4431f8e89035a01dc05180f106324554177c0071d323a24078802100ae031411d80c31d3a13142608ea11aba3a6a11ec027047a0bbc83485dd1d250bbe0a4823d089a009c77582ee889b001c74c8027097a3a8c1678d2b04a108f6013823d059a4e94124439d897a0bbe7448077035a090e07880a322a908f60a480071d323a240108057047a0b3c3ca8243095612bc0618e9d225a119c07680e71d1a1eac749914510160c646b04243800e052411e82cf0f2a3a240d6807700aa028c4be908d1e0e202a11ed26d0eb6193c392810280db130c74e4007800e0c64744823d1d220c7c74b8e9500da069c0d68e8d1d160ed4874406d9d12001c11e8e911d2a0c7c74b831900ae0b240368e93024b0ecc1ce406d9d1201b46ed81250c62028c078906904b22db498a423d824a001c18c80270c96201c177406d824a1094014801b00da01cc05a90910a224e7429c41fba7023a42092c029024a10ac0fd84431d3907ee0928e890042090c75081fb034e06cc7468e971daa3a4c3748cb31d4507ee0148125089a376c11d842b085a3a2405180f1236608f4889908d1d361ec40fd806b04ba3a42226c029024a111c21542438476135c01481250856144474480a301e216b40da84b1047a376c9d8844d1d1a3a7c29c85fb21f2173c3a289330cc6248a11ec029024a10ac2168e89014603c48d990f9211a000c9a341259d12028c07884ab099e13242618ea11d363a740da8079047643e2003ce89014603c400384ab099e13242618ea11d363a740da807904764552003c01b047a001c74e81252426376a092c2431d2600a411e851108563a2407881250a5a3a840da8121211a41a43188e890146335c66982111d221a4c32580ff1d463a2c25f92fa824b090c74990691d3e049484687b108820762121c0071d3a008402b925e800f00a411e842b0c62028c11d8da91d4214b474f806d1bb641ac092843d1d261f748468d5521f61ec47488065000e090a835cda91d4214b474f8125211a10f43d885889b5308ec014823d085618c42888e89014603c466b8cd3036a12c48aa8077001a3a2c74880ff0d2508f62168125211a1ec42238ddb047a3a446aa8e930b1341a40ec41fb804e335c66984b309623a8c7508da903f60c1c94b85890205355601380571aaa0b04835423d888e376c092908d0f621f7487d842d014642a411e8e93013e355211ec42d0146097411e8066a15309644b0823d800e08f2092ce8901e204926aac2bf1d12028c078802100ae030c45293c3018a03a474e8ddb1d1a069c0909155211a000c3d88d54a0d73bec751864b04953c1e01393d29dd70c641264d2b860e41aa05dd2910175309e6958e948fd3097403547e580ae096c12e8e932786376a3cac02100ae031411d80c3098e3a7213ec283250209f2349c6450c9a1caa233ce9d01da039c7498ddb087207621cac027049507ee0138da90d2632aa051c0a3072a08cc18381fb19ae334c15e8ea30d2a3ab21cac0a30562009c12441fb81460ac40138249014607ec75182bd04650d6621993bf1bb50bb618c8d5d1d1107ee158802705060ac401080a30052006c0138cd719a64cec288824b02b3190c91140a39d220ae474b80a306c200a4010801b014b4cec83540a39d220acc74980570562028c15c8e970042030c15d8ea3004e335c669828321521a541768cab0729028e0108e911e0e3a741598e9305723a5c15d8ea3013a0ac4078805709a63a84051839f07720e6c18c8e8d074217448888e8881470aec75184cd1d36134474c83d509a63a840108f071d3a0acc74982b91d2e02ac05280a301e200a400d834f26760d841ac8e8b0aee3bac3f287e923060564233867f184e3a3c0fd8795006a376c9df93bc9e0f) (ReplayFast.packedGroup 6 0x22c4100874b12e90bbe0d18ddb00ae0bbc74882430582462474782bf06423a6445281c51d390c8e105824a8643068c6ed8439006a12ac43e42ef80a23a8c02b82bba2d60aec0d18ddb00ae030425582bf05da3a6445293ca85db10e43ce42bf834600546ed405180ae0b1402880c2854f068c6ed825d04c63a448c48e8e80a3015c0288e9d0346376c2668e9b09a23a6491e925d0f6a134c750843f04760a9c74880650346376c00280351d1e0bb445842a783461fa46ed41a3854e18c415f81a2854f0afc1538e9905de3a4431c81a3a6360a9c74c81a31d464ec4746805b00ae014416282a305ee3a740618e9b074208ec257843109a60f547508417035617441c1885085df068c75182091cf50afe07280e7278d0a9e0d18ea308fa3a4c15380e7237d0a9e0d18ea309a2016c02b8e0c84a312bc0d3842f04a2003c75e4251885e0942151c4cd083109460d38236849b3a6474882b300b208ec25586e91d4613342698e9b1d4201e41ea8359223e06ac74693b11bb6055492e87b500d507160e284d10dca3a8a0e2c1c500ae490a11ec057099e08f42968e9f087a335c6698e9327223a242c487ab228a09341258319059a049c0d98e968487015c11ed27d038b37cc0768e9d024b3a5418c832f1d1238f474b409f9d1206cc41c40159d1241a4749823b1d3a015c03081c5114a3a6421c809f013602740928ea11002131402e8e910fca18e400a8853082d049674490691d2608ec74e805700c207144528e990872027c04d823d024a106c02e86391d2108f621c885124ba42343da8127010a0c6400293aa838b376c74490691d260b0474882c31d2e09741628ea30c6e026c0e2412580ae031411d8e9d20d23a4c1918ea3114a030c74c84c1024a0f5474d42338d6e0aba0acd12102a9049621c90ee817706ac8b940a580ae22949e440a3801a3a8425d8e99096e3a6c0a08449092213d2028c0ed064500367468ddb00a20034749844d00be3a6425a8e9b013e02ac02e8e911d2a02e405784ab19ae334c18f88e11d1e0bcc15182a709ce418c24984fa80a3015c05282c510010036006809f0152001c02b805d00be3a4474c889b19f6096425a805106323a5c74d806b11ae1ec41d080a3073e1fec87f8e8b069e075c2e580ba814b3a346ed8e93001a027c05484ab014a3a440928e97074608cc18c81590b9644440eb86dd000a1fe432591ad1d3210e478c415986323a346ed800d015212ac02b8cd719a617240ac874d0ae6143487f8e8b226a082c3eb87e302ae0d3c141869522ea0cb474a42339bb600346b0415999ae334c11941259d1a376c0528e91001a335c669812502b208ce4768e9b096a3a6432593910495056602b800d21fe3a2c05d834f274a0e7a092c4ab00ae178c58b8cb30c96192474c84b51d36333c29d40a5801a027c05480ab00ae226c67d8e9506323a5c46b839f07420edc1a780a521fe3a2c05d85cb03ae32cc3fd8631042102ee0548d530ae60f1445140a58956015c061800719ae334c1af80a31d3612d474c80a51aa614c429985851a5e1cac920868d24f102969108cb30c0234ba051c8ed24423b42006c2cf05a23a4467d8e96800f015c01080291d12001c74c80a51d16003425584bd097612d42578ea31d423a6c74e858d08f241644768e8d162e0b3c16282d11d223a4c74b90d919f6376a006c0a51d163a2405180f10042015c0068ea1046602ec751824309a6030c0928e9d225a1a0c74687b91d250496092823d1d1904960038e9902b23a449d7802101763a8c0068ea11b323a4c12893b11bb637943188e89014601541198125048632ec0d98cb31d2d094605d8ea302b23a440068ea1004208f474693b11b32376c12c8e92847b08cc05d8ea30486003475081251d12028c0789002817700347508233024a029474580071d323a2405180f10042015c05d8e930d063a7411e8e8d034e35046ed93c309963a6c03c90f8847b08cc0068ea101763a4c74481591d22049405180071d3218fc1ce40bb800e3a640ac8e910c7e00347508233024a3a24051802104b602ec0d38e8d27621e7c6ed89451d3908ce0ac8e91000e3a6474480a304660b2c751863f1992119a119d069057e3a4a0acc2c7001a3a840528e8b020203fc74480a301e2009c66b8cd3024a08cc75181590486094418c91550366345474b4233847a001c74c8e8901e2009c1778ddb08660e54318841b10a24234124831924c608ca177c02704921b149dd423d801a3a840928e8900423a743cf8e8d034e003475080a51d163a2405180f121f201e474d858d20a904960108057018a08ec06184c51d390036013800d1d22049416693d3001a3a4409282cd1d1206d40038e99014a3a2c08080ff014603c40138cd719a6237c3ef925d047a455403c800f1d3610741b08631126e094434c83370e5508f601382ee824b00347488027024a08f48348e9305820bbe1778631049508f611e80071d3203c4744812511be1f7c92e800d1d2206d40528e8b01fe028c0139155001e107416386311b9a094211ec0071d3203c4744812511be1f7c92e800d1d2206d4051823d079e455211ec0a51d16040466b8cd320d23a4c16081f90c620bba092c00d1d220c6400385ad014a3a2c0808027125e0932006ce89001a0c7c0928e96801b08f474980071d320c84751863f057e)) (q (ReplayFast.packedGroup 6 0x34e475180630f562264961406786c245a487381730b3e4e5a028ce95002a000c1598e9305723a5c1d98c811d12068c6ed8015018a01447478b6f0f56451400180a71a35014600182b91d2e0acc0288e928017000c0d18ddb00163a4415982b904aa3a4c74b8e8f1d2a01461d9806c8017000c0d18ddb00ae002c74b82b5279a3a4c0288e9c801b000c00a80e91d260ad474b82b71d460acc74880ab0346376c006858b0f55003600a80e91d26001474c8003056a3a5c1598e9127661182002c003056a3a5c15b8ea305663a449d287da8007005406281a31bb6000c033800d000a44b425884b302b23a847518e91013e3a547978e96801b02a474981a31bb609640508e90800b000c0d180a9002a03bc0068e9b1d1a048474c8e890166376c0e28e91000a1eac8a2912b00d213cc05280a31d4501a68368631278a228a006ce89034612e425b800c800b3a340e28e911d12068c6ed80a9002a03bc749800302423a640628063000a41743188069042107160548e9300ce000c0908e990fb608fa050c0a91d26000c0d18ddb01424e6a054c067000602a47448015018a02d405981a31bb6015c0768efb1d3a3a8c25881591d423a4474a91051d2e1f949664067800602a47448015018a02d405981a31bb60c640338e910fca440a033c31901523a2400a80c50346376c0338e8f02b23a740768e93250e0a020acc1211d32068c6ed84b109663a84751864b0479019e00a80b302423a64100824b00ce3a4c325823e82433a2400a81a3095e12f425d8e9d225a0036751800d1d41028610080150166068c6ed824b00ce09947494067802a02cc02b80ed1df63a7475184af0c963a62001c067038a3a44001800ba74a068c6ed90df04c63a3a001ce89001605640058e89035a3a2c03381c51d22000c121800701420cd419b812104120d848b490e7126e4e641194121802a02bc0038cd719a60902050c01500163a240d68e8b00ce001c8b481ed21d1002e03381c51d22000c7448015018a068c6ed80532282001401a91551d1e0c6411d40039d12005406280b30346376c003805719ae334c03c80770142000c0058e9b1d16018c104836122d21eac873893702e6451435b858702424e5c1d88cde838b07140338e89002a03140d18ddb00a6334466a824d1d260a5c1d082a70f561ec43d982bf0ff6206c74682eb034e4e3c35587bf00ee1042153c1c5002a03140d18ddb00c60aec00182a6857f0ed474a4297838a019c74480150166015c14b82a7035a3a2c1b0839a8577005474481a71d1a44b40da8ea1018a068c6ed806b275e10f47c78e98854f09347498e890346231c6ed42979d12005406281a31bb601dc0508e8b11de440a126c1c500ce3a2400a80c50346376c0748e8d034e440c74a83190766090c03b93a084873a2400a80e91d1a069c06281a31bb6014c44641c5802a02d405987e480cf3a2400a80c50346376c74b81b300ce0714748423b84020054092c0b30491019e9c08e891d2e06cc00a80c5015e068c6ed8007063208ec748824300f2002c74d820926ba3a3c0338e9d01da09347494067800e082403c8e9b002a02bc9ae8e8f0016000c18c8e89024a3a4c03387ab228a498a033c1a31bb6097c00a80c5087e019a126c12122020a02121c3191d1206cc00a80c50346376c02987bf230e1fd48ad82431d1206cc00a80c50346376c029800700ae3a7489680ed1d1a3a4c40583a31a8a3a2c9e0938e84873a240d981a31bb6005406280af000e335c66981251d263a54196833304823a3c01a825f087e4612120c20112e904960d181251bb508ee7448e970366005406281a31bb6071612e92cc80db0a5c1784015802a01b474e4015838a3a6402f80570986383400a4159834e3a3200acea3002a056474882b30346376c12c90690476027c74b423b838a3a64261805727a1071611d80a9038908ee74481c50346376c00a81591d220964159863920d21e7421b8e9f034e3a3409d8e94838b071474e8413002a056474882b30346376c12c90691d123a5411d863104863a8c21c82ed09763a8400682411d2e341409d8e811a41090612c831f04822024895908d0f56498c0028960848700540ac8e91056641a4121423b802a056474882b320d208ec7518243897a0cea11dc01502b23a4415981a31bb618e446086d91d350716209801502b23a4415981a31bb609648348057128a093421984af1d461e7431882cb01863a2411d88db038908ee0d98e97036a32cc75041c580a632ea0acc2c700ba015c0368e9d22ba3a6c0e281591d3107160368e9d00ba015c478415980da3a7402e805702b23a84262827e82b301b474e805d002a068c6ed80570186131c7518635056e42ec460406d802a0b4c9da4015802a3a4a028c125270100560d18ddb002a18c415380511d22090c8c482bf1d1e00d40368e990c6a10e47518067099a1eac0ac8e9a80db0b040d18ddb038a01b2028c01500ae18dc31c8ea31d320b1455540159d2a014400a80b924b100560d18ddb00ba3a4412e80151d2e0ae404f40518346376c0038cd719a6014412e82631d223a3c74a88b104020ccc196897480a30144751805704760aec748423b85de014402b927d095610a474c875b04763a7426084c5274e3a6c75081a31bb601e421c90bb002a240211dc00719ae334c11d83211d1e) (q (ReplayFast.packedGroup 6 0x36940a4889320f24bb21d4c6a9161a0da41b886a9101225ac28683a90b5a371c41943a986ee14341d4938902924de4419c69f16590ea6419883110ee21044b481cd075217624b5c7850efa25ac29b8b2292d714343c2877d160a16ec6fb480995b20db41b483710d5225845bb877d18c62cc459a896b039a4b4459f84231666150c27188091409318e1b6836906e21aa44b08b7716d22d2c4c08109039a0a341748a1896ff11c477a8de896ef2d8c3c2877d16ee14de4998d370b7617e4277853696df2584354837106d20db45b74843965a32344ec8bcd16fe31b417e81cd02120ddc4214c27986e26d45868ba716c6042417e83770626207440f91a710824cdc1d38149039a475461f4b6f8d4e1a7c6238c030a1a319c4e88bc5164e2de464b810926f22ce40a4881d234e4cda4b0c50d0f0a0dc41b48b6f184e258424582c108e21a9c5b6c69f192d2cf6349833e92c31df43ba877f0f0a0da41b88c2707ea24cc4b0850d02422db449182c1118e41b24e3c671185925861b6834d184e1e141b6836906e21aa45b7877d18c611c41cb893307ea0a142ab812112c214dc2488105093624844e393950d422cb46168c8d193e4c942a491e11f1a2cf24e3cff71fea3b1c7af89c71f0604ac731843d2361271e2e9817913861a844e34c638a1a382c0904c2796de2fee35486a7188d2eb63a2853a96df14343c2837106d21df41fc83f307fe155c0908b6d058214dc1378ab696db155c0908961111a2b8e48892aa8a6f143429b4aab8e3a14ea195c32b072d29969678982945f431436149cd98ce4b644e8498b92224aa24bec9cd165a321464a92d118c525868ea85bb247d25165718bad1776262c9688bc28ffb1c9c38e87230e5245f449b87fd0ca10d661ac8594911b044c08d802c900f069444646d98b421b6220ec41d100d07563a481d484a3035c12849358e724462499c46f1ad51a96352828e83b303440ec40238c46008a231c4b508c51ece3c687b284771d2411d492f818e4e3248ec0311239248e2ab8cbc87730b0c1dc491f8e924dba480c4cd269503d60bb80f484ff017413f42a783260a9a0dcc189037123c60708e2491df0dac8f748e18d5a24d246fc72d1b25236e39892a291a31d9c8ba47918b461e42463c305262523062cf92d6917716dc11048b78d36134470648b186ce4cfa452c443198d228e2828821265205b211ac0dd0469226602590ce911b03247ad41e1893641844108956829b07840a6487d9ae210aa429c04907b2126c205484b89824f7241cc1bf2219206e16586971b05202e38d8d5e900f201c01d480985d217a2403c6bd209d200645e883127111fa630a862e8fcb1d0c876928d1d060b3c6fc433386de0cca3edc60f251a487432741b78f1a16941b79099036d18360a7860c8f9b169485b45b1820a16c23d9c5a51c991b662b386d88f3f1af46d143a98dda0ea23cec6ab0f311e5639b92b48db314146fb46c58d564d42361c1090a411a5608481808d1b180c86c81408d0b101c206804920f51a0e641814f13b5192e64e86c3193d192626384fc8c7f0c0c07f93588c031d2429d45f59f023fac0f58ca48bcb2fc408489a282bb247c23980c30b8e05722eec07d20820a522c5c6170c360a0a2c4c69b05961b722c3c5f511a1161602688ba89e7141c2a885bb1a6e139e1ec8536895735b469f44939eae0f82191c33d067e0b3419141cf88be073c342447d8e8a3ad2236c7311b75119e2828dcf009a102c230c3d70a750c968638324889b1e2c7a5441d8d6a413a20cc3890606373220bc2e913d510462868dc6879f21a43998dbd116d0f161fa8b84876b2fbc1d1c3490ac646821cfd2eb06990e76336866b185d0e562578d408707069c0e9435f8e6e100c8bc435982d605c40e0858e8677009c01593651b7e103219bce570ea10cd63c6924086670d148d543218976173c20a8e790a950c7e1bb8bda85df0674022819a85db03f48cc42eb8b8217ec261853c858f082c01642c19c1246d215fcdc521a10aee07c816c8573011495d41b981f206e40b642a781ba0256022809483ab15840ea401599c2005212ac6b52581094e15382531c5609547bb425384be094c71442a79ee6389c12c8f70852f1d8c98742938e66414a140d20b1caa098c7d0425784ae47d414085d11f350a067cf825d1c85095e7ca826304ae394c2e88e4e849b18bc2238e8084870dc40cd42418cde29a211fc50f084e14ea11ec77d0f0a387211dc619084e193a119c32d048a44fc6488ead12e9084633b8a688413017416792d283f7132c8ab41c5964636445df41b78f1a0dbc6e441a38eca29d489d415980ba0902090c5571b9d02ae08492950a4102a63588e02814b1ac403e8292814711dc18840a19bd24dea04fd0852661023e08890d680db0fbc13c802c80d31d84033c7312095015e35e8bfa80a312c40db87be806b1dec8ce402f81ae347200aca65145d0036024914a80170dac04791ee800f11b435a8d46800b126c8c0400380060c6402881fa800701447488e890346376c0068003002a0314003805700163a4c15a80051d2e3a64104843903b2019c8b087aa801701a474b80511d22002c74481a31bb6003400a80c5000e015c10480671d16129c01780350bca3a3a034c01501da3a740288e9100163a240d18ddb000602ac05380c5057a) (ReplayFast.packedGroup 6 0x1dd42ab81210226046c4c5917d22951b1e3b1837712f518fe2a086c7205d0d5e081891684af082c1a0416586e20da40b2892106be0d5c5738bbf04ae14da1abc14906da00941ab8bd915ed0d5e01283570e5a0da41b88763102a223c0b289210b5a18fc5918969263a15042a2902f162518fe012835982922f621abc37106d2059449085ad02920d7c1b6802513b6323c5978c0b179e0734399876323da20b42a087f1205e1a5463742578aae40ba0b2c50d0a7215840b241c593b62cbc5e78c6f02d71d8c1ac4165853a0d7c0b2836906e21dfc286853f0a721dd43c2922902d6185c9c98e47037e25ac9238dc70eae02c405e863f05f615042c7814906da009412b832d053207147be86f511be20d41ab87fd978a19cc51346f5950e0ba46054257a48e116419c82f7027a38d45288a27268a29ca0b5c78506e20da491481650a1a163c29f84c90a7215041af836d0efe1dd43fe86931de6202437a8f0d246e06fc0fb816b0aae04f427e8df104ae38d43358a868ffb0da43c2877f0ffa48a237ac77f0eea2cf20b2c50d0f0a163c1b4853f0a721dfc3ba86f502ca210c93f85612452185c9c9830da2fa0c32421c50d0a7215843c2836906da14346e391bd0dea05942c7853f07be017c29c854102920d7c0128843248e22fc4998ac9193124ce8de85411196469c49992ef1a2124ce5c08bcf266e302a45fc50d0f0a163c1b4853f00be0f7c37a81651086371c8de8b2d0f0a48a437a80bd0a1a14e42a0858f08b20d7c59389330d8231d445388bf1e3d24ce1b4836d072e0d7c012850d0efe1dd49378d710e4e24ca4b0c377271124ce5978b0316463cfc8f848439b7e47ec9ae46f58a1a1e142c7837106d214fc29c835f0efe1dd4723816b0e5624cc6e386f5108648a43078b270cd631fa499d27f0c2e15848364843884a0fdc85746f58a1a0da46e391bd0dea14e41af80250aae15045598c6e8deb1ccc3bf87750a1a0da41b88e470e561e1429c854102920d7c1b680250dea1584914860f178a30ac084866b131d1bd628b873305fe433437a8801198a4caa400c37713011bd64d0884312d91b363a2850d0b76156c29c45d78bae042438188db0625175e39983e1905a21948cb435f8efa4baa1acc1090de90c9e398873313ed00963be8327074620042dd837112c21aa401289b118a500963bf836d06d20dc44b08327100216ec2e3802506b21e14286877506be0f8424891b487c332943a689211c8e15840a090570a750d7e1b88961100216ec012878307ee175c23882a10d990d661fb89c70bad009640085c50b760da41b883270e9a258428687850efa00944c583a30a760d648da83df07c21c9c1af83270e9a1434012853b06da0da41b8896110020d642d685bb0efa0e8c354937918d62c344ca897c86bf11ec1af85d687c341b43be83a30a1a1dfc3ba88d11de6185c2eb43598b8e1d343bf87751c8e05ac46883e1003642243078cf2804b24cc01288010b762584286856306e20d642eb49c78a1a185c9bc8e4711a124ce499880106e215042dd85ad12c21aa41b6856312fb30f44d98c3517ca2c2c517931c9267258440085bb004a1aa42868371136225f41acc3710f0a0da4499847106b2006c20649b1932a2c324bec8910d42271a448c9cd164d0096400878506d20dc42a085bb0b5a0c9c4b086a906da1dfc3ba87830ac600944be89b11122183c91a835e912322444e1c9530cf626ba448c89117e24b3c57b489193864c7444888bf0ea21cf4614867b1501270e59192cf18c126c61b6836906e2258440085bb0b5a2cbc4ed89b1179e47f40848c6e9363209443b8c8f263a302a4becc53136225f2012c50d06e20da43c2802b004a00a400f914b06b126c62dd85ad1362183c9818751118621dc61f931d136926c62868cab20b60d624cacc3f136a4b4461b4801900225ac193497d97ba2bac967899492d714343c2858f1bae0f7c02f87750f0625ac7798e83044a36224b5c7851e15200619383710f0a2584354880090131dfc3ba86930685095e404825714d629e44a692d114ad095e12b8c8713864b3c62d4809963a095c4fe48018a1a163c97285630a82200423886a7188a26c461892cf160d20062ae85d78d4e1a7c4be43a98cd629ea193c3a90a8225841b8836906da20244b58b6f064e0ddc4c091cf02123d342b18b80864f0ea42ae85d712d60dc44b0832718c207344de43278bae2dbc4b5836906e225841d488090a8215cc2b18327021207347a68c8e864f0bfc4ed89811e9a0c9c2858cb11001175e1b4837112c20ea44048b6f05fe25ac2a0850d0f0a0e9c4208845103e20c443b8313265605248ea85910b5a175c6308b778212272a5b7cad912d60da41b88961075220242a0837716de36844b481cd0aba2c8a5b7c3a90ac62cba4b5c36d12d62bda5a3d0b30d2925ae1b683a90ac6302c1b683a906d20dc44b088090a82210c4b692cf168d210e39f85e51f19202657385410ac62ecc4048109132120267a68bce8a6f26445d992d1179d0ea64b086a906e20da41b68b6f07522024613877d0f0a14dc42148098a1a1dfc3ba8783170a496c34f8b8f0c2211c46e393790b12171c723925287532dbc1b4836d0d520ea45f3869f16fe30221d4c36906e21aa44b0878510120ea43c18b6f06ee25ac61385bb10871a7c5bf884292d7)))) (q (q (ReplayFast.packedGroup 6 0x59205cc74d00ba017c05c853b073615d206cc1770efa1e142ae80cb0bf2180c2e081f30186035406c83390aba1e143be80cb0c0604dc0bb85f90b8207cc1b68369004a0dc40b782ab0632071c13f82991b720b2c1cf837b1b2a1b9c1dc439f9ece404c7848f3d1fc239c41cf8fc6877317d47ae8f311fde397c7db84b3035a034c21f8d2c873f034c0198259094d0ce60bb877d0f0a157406585f90c0617040f980d505561d340a28385067214ec94482cd10150ce619c801f083e01ca19cc36906da0acc0379089048e36e419c438583e6030a168c74d03e6157453f8dd92556248c09682d081b303543be855d0f0a032c30181f30bf217040bb82ab01b10b461eb80c30567362440442ab86da0da46dc812d04fe0ce206cc77d004a0da43c2855d0196180c2fc837102ee05bc1b68dd905523bbc7738f1300ee06b4651915b211a0aac1dc839b1dfe0ac416880d925f612cc78a42ab9dce015478482ab1c0204dc78242ab8f62034c31d8ce71e1e3c5402f843f1b32076477f40d581960da4012837106da30cc06a42a995ce26440848bb2853b2b644c0810916d103563be8177072e15743c28603038e17e42d6816f01aa2e4c5a08ae7179e264417e8da10e7e4784082829c81ab071c2ae80d505520ddc6d086831ecd0aa60e3855d16e62b644c0814f1ece3d8429b812d053b04246ec91ce81ab157406a812d1bb2049e5fc8af717e217940b240d59ec23fdc400814f17f1032e14c80ca81a3047c0a240cb86d200941b8817702de1574065829d1e3a0c647ae85cb06da0a147b082ab0552035471180d1102e0acc0d98127070a1f72159cf611ece0cbc7ac82591436224c4f840d5826e04c47a78eef01aa03cc88842ab856a0acc7b3832f1eb10aa61b4802506e205dc0b7855d01960a7478e83190f0a1df414282a91c4604dc09885fd1e9e426c7778d5b1ece3abc24a898d0c7d0aa61b4802506e205dc0b7855d01960a7478e83191eba0db406882a91ece0cbc7ac889b04b23d3c8818ca5036a3db2154c369004a0dc40bb816f0aba032c14e874d06da0dd484d81f3194a14f49b584c304fe0d0a14ec55d06d200941b8817702de032c7b0836d0efa0e7a104c04f045505de2ae823c8197032c3be855d0f0a05dc6ef912f09b2172c012853d070e0a647f68fe904123cc2065c77d0aba1e140bb85fd09b2032c897853d09864892104c1b10411032e15080ca841315dc25b85b71945032e3be855d0f0a05dc6ef912f09b2172c01280cb202e06c479e853d19460e1c3ef9011107a15dc25b85b281971df42ae878502ee377c2fe84d90412032c14e82a91e6e0ad497d84b720150aa62ae829d004a4154800429d81960ad40d782d30efa15743c281771bbe44bc2fe84d90b96009409b853d098609fc154829d05560e1e8ae826b18950aae8b68f431cfe0aac7e842a99e8e3a141c38fd6853b01dc2bb84b702a24bec0298e1484130ad476e8ecd025a04dc0018ea71bd6328c068908d25f61ec425b84bf08963b6c76f82091d8105de2ae86c702ee3b342ae85eb02ee0dc43be8843028d05de2ae86c702ee0aa47538ca3211a1ec44478d03053a3aea154c37111e105de0bb855d0bd61b1c3fc915b19460dc43be8e1510863a9a0bbc5cb0aba17ac3638757117e3c8c0d2817703a6035475382a91e6122fe08286c70bd615742e583710efa06b40a0884302923adc1e481d301aa223e14c8ec49087255c3c88e748eaf223c651915b0ff21d5c44781ad117e04c477b884301aa074a45fc37111e237aa421c14906e223c41e447578eae04c400182a91dfd1d5e6f582a91cbd1b1e2f586c70aba172c1b887850efa0a143ab884302f206944038cf50ff200dc018915b1946223e77381311c29210e2f58842900320044d148438aba3c8c65187d7211a464c3d8868d026238cc445892f090610b4851929a90131d3489893768d8f0dc41b4836d0aba1df436c85eb1bb2248436381311ec215746ec877d0db217ac363813111e23b343be8dd90262157436c85eb0b961d5e79b8ca322b61fe44038f8a8d8f14143bf8775028e1d5c36347eb818e33623abc50500be14cc1eb873ba2fa2232363cbad12460d3231fcf4f1e3a3dac7ae8b511edd14de0c087ed0fd642c443d8f44852f141482f416ba38e053c4338865234e230c6d5835482cb4a548e34025804a15743be8785004a16ec2868df6804b0db41b48371004a0d7c0b2874d02d614dc39d863f16460a5c5df463f82ca1d341b6836906e21d243c2850d004a0d7c0b585370d8e2f2448881210582044c08d914b0cba47ec9ca42978ec60bfc31f82968d8f1cb41cb875712d21b1c57b475790122e4c3ab8b4a90131cb41cb86c7132226043abc763158d1b1e0e692c71b3e353409681208a6f276c6478b2f18162f3c5c081cd0e661b1a0e2c105024105ae1b6836906e200941af81650e761d243a6816b1646272c5df8c61121a1d8c866416b838a3f9c0b587630a6e2b9a0b5c16b13462bdc6da8bf082d705ac4b492df137905ae0e68d8112f615148e7416586be0db41b48371004a14343c281650b2216b43ab81c51fce05ac591896915ee2b9c58981cd0ec62b5a0b5c80913962efc0b58c60901314dc3b188091b6a2fc45d98fa5239a098452f4809932226f43b1854526c24b7a3abc78502ca46d428685910efe) (q (ReplayFast.packedGroup 6 0xe1c39f837706021e0c06889c10bf226f4281810b05a2432419c8603038e0e9c3d1897b1082084c1e786250c0a18bc4e843398b96135c27789b50d5225ec67a921485a30b442d6833881a304146ec838706ee0c040688109105621049038a5e870f0ddc2a087850efa25a458d8b13029e0e7c9c485ad106217f442091ea870b04146ec8b2f18de04244ed429d804208341468377060230cc0128371053a2cbc189881d234e1a0c9c4429d80420834146802506d246ec1b8872d06a60ddc4b48b1b029e4e2441a88310eda210414e435386ee0c04189835310390a36010802506d246ec619828d179e0e1457382fd217a08f433a8b9e847b0fe41fa823c870b00841b4828d004a2ee45738bb323a60a8628191a4851b0da41b881051bb20aa2010c02106d20dc4012828c853b1bac1d2428d96820a340828dd905390a3656c898116e6053c8fe8d8d10390346180881f10620c4c9c48105029e3764068427f80b605120f9cc15135e2c0c29b8c1882ef1e143be84c30f5100863a680cb0a821e143be817700424aac36c89230b8207cc82e860305320e120f9c0211246032c2a083d71bb2044c3a692ab14fe14143bf8775118e00b205cc2e912a100863be83a306e20084033c9db0cee254a010c021004a02e4068814f0efa0e8c3b180cb0a8207cc5978b130a8e2c0c1dc85ad00ce1aa43538b0d07ee2c9a0f9c0b90efa0e8c08480d481a331640848b1a81730da4012837102ee05bc3be83a30042032c1b683870b5a02e4288830702060f1409680d103e6084464141f38ec6053c0f991fd165e2c4c2a380670d522c0c3c88b0c83e7207443d857d01b3140c06acc6f0cee297a068c76313b625a42fc82ff217a1e4435489b481731df43c283710196150426c849506da0da4065854102ee0e1c05c877d074617042d68fe7004a0dc40b780210ec608340e38ca503e6030c06c827f01aa03441468b1b0a06053c3068eed0dc23bc206cc38706e2009410680210efa0e8c0e381f306da0da4065854102ee02e42e087630e9a1e0c39482fb0e4e14ec06c8c4b054225a42db89d885433f9c15045f9937a151c4d744d986e24a6a24ad29b0d190e1e012837102ee1df41d18021041a032c2a087850f0617e426c85fd225e14f483c81c7070e3f9c13f82a1851a1d8c58d88b710660afa146c76305fe0c4c14688250fe2434462c86eb219909fe4b48fdb05190346589827f18b100863be83a301961504012837106d20db43c2877f0eea1df401091bb01a2180c1508621144a2b94399863f020a12545e1821b062e209c385463f819615043c2877d01a21a32310c0cb0a821e143be80d10d1a1e141b480cb01a21dd43bf83710a821df4301836d00420a8424a87fc8beb19ac51e4495892a17d200fc029003e047a2fac74d253614446558e1f0a75125653f811307bb36bc2ba42a18a8202e2068c021019615041b4836d017207cc068423d8d4e1aa45d140d984d6030a068c02101a21704061826b004a03443a6802106e20db406c85c101860a6465285ad1fce0da411e87850f060a8425440d5978e035211ecbb917662f3488b8ba681a30da4010874d019615041b687850efe1dd43be85f909b244bc9b590790a7a130c06188e301a236e41a140d1848e110c69340218196150411e40198032008402d80d0878b37345f68c7c85570bec17e82ff07b9083610684a705560da41b68775092a0f1417d82fd07bb3b9459843c586da0da401282ab18660a1424a90731bb2041425391bb217a0f745c586710d5a0f145c1449586da30cc24a8c0a8aeb3b941da8d88892b0aac6ec810506da0da401284a705fe46ec85e83dd092a0fd42ba86730d5a28aa2bac6a917bd125624a86730cf62f5a24aca2914610f761b682ab1bb20fe48fd83f3120e2232106c20d0c2215d415580cb0a821c641ee84a706da0da40128c33237637640828505050a14e4740908907ea310424a8bc120e5125617f86a9217908362ba82ab0196150438c83dd0efa1dd43bf878506da14142fa8621040e08347b286d907ba376482e90890c06111c09684948beb1c6428283f90a7217ae8448e808aeb0aac253836d06d200946198dd9050a185c30791bb020a15d45c58bff05fe16de34f90bc8aeb1ccc08286a70eda209c3358f7a894f0db457b43b587ae248a155c36d17e230cc1b6836906e2009406582ab17f215043c2877d0bfa071c14284a7076a15d48398af5270643443f690b125e515d62a38b8315d214de0a78109168d129e06582ab0a820ee224ace39146d112e8fd921087731df43c283398bf2110c29e42ab8b5a032c012837106d20db43be82ab06720e8c4d18b9317f22fc4605814f0a8e2f6c2778be70d5201a21dac9a10a8e264a19cc02506d216b41b8836d06710e7e0a7850305a10ce65a589a317262bdc5fc8bf10bca140c0a7857d1fc621fa155c5ad01961504012837106d20db43c2877d0c06071c15542d1a1724e22159cb31265e2b6a155c9a317262bdc5fc85e504ff053c29b40d9a752312c47e40d5859e0d02065c37106d20db43c2877d050a15740bb80cb0bf2180c2e081f301aa0e8c05c80d9018609fc8398adb053229945c3429994fe3764491812d07ae0aca13fc36d06d20dc4012855d02ee032c3be87850bf2180c2e080d501720364168812682cb0ed457a8bf72706) (ReplayFast.packedGroup 6 0x1dd42a983fb125a0fd457182bf05560b444ce8bf5029e0d541ba825685a31ab4350865d17c62f8430b8574857f47f441287f1103a21ec17f8763217a0dc41b6873f23c21a9c4ce8bf517be053c86881850b9e121c2bf42ab96921ab45a2429d92462c9411783d7118e4222146c36d030205ac0b882ff0ec6032c85e828d07f20ffc3548bd0851b470c5f8418182d605c40658021004a0db40c0828d17aa2fcc1fc91a917d10a360c08021124e05ac0b880cb004a0a34155814f182e0d4c14e42ab82d6032c0b881810042249c1b889a706a625dc19c89c50cd2252a146c02106e20aac14689ca855705ac065817123fa20748d38961030200844938025182e0a765b5833926a90a360b580cb02e247f440e82ff104a1fc443d81810ec6008485e8185183a0fe414684871afe3182146c16b00420dc41fc83f7132906060108c890d4e05ac0b880cb1c5d05c60c08369004205c41468675172d0a361fc866b177506060b58369004205c40128bb50ec20dc44c480cb17563d345ca81810d4e1aa45dd83f71741060639683e082e300941b4837102d6032c0b8828d030215145d489870ec2073414e8b3505fa40a437590bc853b0a341b48171019605ac0c08545053a2ebc3348a1e853b0da40b880cb02d60dc4010828d030215144828b950e9e0ce450f8673128906061b883691e9a261c0e68180851b05c41b4816b01960db48e18b8683970f5c8444171804a0da40b580cb06da1e143bf877502e22e243b081cb051a3ff4598428d804a0da4065816b0eea1dfc3c2836d02e22e243b081cb1ff2240c1468b8d0e7a478415581210226046c1178daf0c3e2e2c3508b8e851b1dd43bf878506da0da40b88903047b1414463822f8242248c1eb888c8397240c28285410a92373c5c183f507f20fac5c28b8b111a1ab432e8ac7171a231c598417186d20dc44c8816b019607340b8818183020eac8c888410dfa4a7a0c0c6eb1ff105c63c285411b9e0da42a4811300422b8c026816b01961cb43bf877502e24304420881f23a60c4c18b8703258e18940c08b3307ba2e620c0c3f907d62ce44468b2526ae248a0b8c3750a0a1e146e7802506d205ac1b6877f0eea095c0c0874923762e7c1fc8171272a2b1c32e8b3a83030da43bf8775166e1cea0b8c369047905ae1b48ae7045e0084012837106da032c1b487850f060a141468aef053a2c545878503029e23e43b1874f0e5a147c433887110ca21ec3f988c3105a35fc2be8181030a116424385ad096e01ec58284a905a20b9c0b8816b1dde2be42a391b108a237ba0b5c1cb038e1504285816b057e3b82173c51120be15849a042d18396053c94d851101f2417c2a081350a1605ac78b82bf86f23f7a14ec22f004200941468b15029e0db457789270f0a1dfc3ba85050242044c2ab811b053a0afc415884105a215d456a8301240e27ea168c9271b5e245c58e865d163d0afe418883f27120d5456a8709232a4b9214ec92706ea0ddc12b8ad4851b009458d836d019608bc14681cd094d095e08d85050e9a248c2ba83d70e4e095c446428d8ec61cb486882bf0fda1fcc3f8886b112e211414e8af7074e0eac1bb828d16262c9456c429d8a8a471a117c37112d1041e071831c8197041c9a1810500420dc41b680cb00b641d491d41f395762c8a065c1071406032c08386730cd22c9c19c8b288197041c0658ad8838b3624016861f1dc9060e3c281c4820f04143c28121020e0dc41b685e4820f0a7408280250f0a07cc49682d10212041c0c18bd9029e31543398a5283070b4408281f30f0a24b4084810703061a9c52b4183804a041414e81f30f0a24b41688109020e060c3538c54830700841b88183043622420c1c14f2035041e168810900421e1408281f3125a032c08383c516c9041e0f9829d0ec600943c28105125a041c8e682d10e5a04247d28bd9029e0984529410785a2041c084802500421e1408281f3125a0a740658285070a084c402881d104a207c43d87f110ee21041cf83c5039a43041d5837906f60ee42d68c591236297c0a785af0ac24b941738183045e14042438580878b00844938a55067219a462e43b9839a216a1cfc10916ca28341c3c1cd25610e163c18e8305a2042408281f30f0a24b46f4869f14b619a463442d1820a00841b8878505a215046e789cb0a8a26f2168c02106e2272c1b881f3019623ac4c082d10ea21cf44ea8339261a274219cc77f0eea47ec3078d0885a30a740f98763020a1cb445e88c3118a207c40a8877108e2014807821306e21e0c0e385610282093479341f386e207cc08489c283e71e14082812106e226f414e82d1039a00941b88785020a048433a81f285a300841b88b7700421e14082812118c10aa699983a6853b04143c2812106d22b9c1b48371053a042433b8940853b0da433b8a1e81971e14082812101960da41b882a8851b16b437685d8841b04144c18adb021204845c340cb86da0dc401080cb041a266c012873f0ea222f4434828d02122334576428d86e20db44668998841b00941b68371019604143c2820d0242049a106c78506da15046e786771459032e0658831206503461a6814281970ddc18087630e5a21041d286eb22fd0086012837106d20a14065820d1866008414680d10539042e8a2829a81a31df43c28541237604146ec8fe7070a))) (q (ReplayFast.packedGroup 6 0x8c473a804100e6039c1138125020e1294253828506323e2479a8d5b1d95129e08384a708623e12253c041044e0a1418c8e7508623ccc6ad8ec8894b08c424a84d9094a04cc25344a5892a129226cc04100e6039c78181332009129e2188f00894b10c47fd4495846201041008125264e016c2a083ce86f743741dc4237808208c403980b322ee08041bd8124801f3af4007823688c71a6c49b43dda7aa46ca15fc5d1057d0f3e3a6853b1d021c8439483b8810712b424284e9243e020a1e2c2e905ca24ea1dcc8e31b390e9e03b88c8874b1d9c39583858a2a0e121cfc1d50a1e448a1c2c51300590d5e392835686f7080465c822a86f327a41728a3484630104100822b04620b3c6fc82011cf6190c020932700b644f4684423180824c9c100805b06f208c412590a501823244115862b1a110de61008ded088e0104115862b0dad03f607e8ef3045508c61bc804104610de62238cb886bf347c060823c8347068c0564355894a35a219cc763179d0c9639981091cd90c06266933485cf145408142d180ee236215fc4ad01ae02ec5bd42b3816202fc27e42ab90022642154c61d0c3e2232150c5eb20f104960928072853b29cc14e8c8885230a44501829d8432450a0ddc1490592038c0dd805b0186143423985c50b2d0a361cb933b17f9018e01980cf00c508f607684fc841b283c50b85451419060e3c08779187505c6231917b02a9049e38e87270ca1024e04984a88197032c62286b11581032e35786ad155d02e635488ca804b0524154402186e20da43c287750042032c05c8171024e0d7c0c1898f0ec60bfc01289bb024204148fe881d234e0a84819897e804b0d7c1b880cb030602e44e98025139e19844a84025841a0d7c1b483710196060c4c7876302e248341af836906e2032c0c1898f0ec6008401281710e662724106882d10ba26fc281823d13664bdc1468de913ad0a36826845f154d08f61af80cb06e200840c189c9004a08344df83f71f9e4bda106c02506be0dc40658183137e140c01089c9041a219435386a9139e26cc1fb8fcf0a350836412817106be0da41b880cb0306263c17f86a70d3e273c4eb8311042637a20c1c021019600941af812702e202e41b48183177a1e143ba820d18be08f4082828c847b31cc0a782ff0ec60b441508b74841b31cc0a7810925e620943f8829c8307032c012835f024e05c41b481cd030608f410692b314cd08f611e814f024e0734065835f06d228949598171024e0da411e814f01960d7c0c18109039a02e48e98313167e0bec9048871108e0e9c1ba918d068108f60b881830212049c0e680cb004a0d7c1b486950fda42c44359209041b4bcc5db4183841a060c1b4835f01962f3a0c1c7750f0a008405c835f024e0734065802502e21d8c17f823d18f6299c1508b710e8208e41bb8182854305ac09083f9020a0afc85e423d82e2049c0a781cd0042032c1af80b90f0a1dd40c08bd9170205ac09083f9057d0836065835f18dd060e19283a682cb4bcc08482a0824f049c012836d17f1049e1b680cb030602e460281270cb63002093c77d06da0dc4065812702ca0a140c19073029e2fbc0b88bd90d520ffc5f24183824e0db43be8ee317e105964d08ee3132d049e3be81270a8222d4065836d1815049e1b68371004a0a141b480cb0a2e1e143be81270746059483941278306145c09341839306083415991c1238d05c61b68af70efa0da41b881831dc60084012836d05561df40b883a313da27ec4fc89ef039a053c0c041718efa0e8c17482e702e221041d583a5039a0ddc56a4171906205c458a8ad5029e25820b8c1cd084608f40b88543162508f657d814f04790b9e5708adf039a108c56e854302e10aae1b4837112ba02e44b181830efa24f417483a312b60ddc68b868a847b257c0e68add15d20604566418381962cba05cc0cb06be02e4597416f838205ba05cc36d01960d7c60580cb06be0da45e780cb004a0d7c64180b9004a0084065835f03060aac11e90b3226508f64938c73029e0b4411e8b7485a3474c85f89608557060c01080cb004a0d7c05c836905562ef45db8bb1039a0b4442083ab05d22892168c50310d2147a155d1fd104a1fc414e814f19050a767c88c8e8307032c1af80b90212060c637428d8242317a12bc7490ea906061bb90cb12c102e601283710172032c1af89be81731df41b48371019602e40c0876104ae108c4c788e90672273c3538f1b2399095e1b880cb04ae26b433c895084af1df41d180b8847b1e143bf8775047906061d1896682e30ba427185e881730dc4065835f12fe0dc4065877d06da0da40b8898f017215920b8d2eb134105ae49181cb1649032e33a816b02e20bfc3b180cb004200941b887850efe1dd40c0825706a60a34155829d07f224b41fa90bd057e25c43568978857f154c57183f507d60fec08981c51a790a7628288e5053a25ba155d1fd104a1fc417f8763226642f460c83f90d4e31e2146c16b019605c412b91fd104a1fc40c08025055644cc14642ab819605ac0c0825706e2470c0b882ff0ec642f41a988e7134a25cc35389b7067226e43348948851b470c62c4257830205ac0b882ff0ec6032c1b6828d217a470c15582570d4e2faa155c6a717ad095e0b580cb02e247f440e91a7004200941b6837105fe1d8c85e87850efe) (q (ReplayFast.packedGroup 6 0x1ce4489890f0eba1d8c60882a904e22a9404c807d19da0e1423984750b1a4cec4588cdb0e562f6c0d7909104f209dc48082e519e200b467f8ce501e212f415e82f502ae031488e43858032141c2cd84050b2a09e40b483f300590d8e00c836b02c62aa423a933e8553059c3b08c190b3601b43af8c2d080a466c95782790afd01b63b08c1902ce141c3af8c2d23360aa49bc81690032100403642a98ec230640b3919b18220aa460e84f509c20d8c554831b0aaa4c2a1b1cc110ebe30b41b1919a86370e7461242a98ec230642dd87611832059c2cd85070b1e159c985416780321d7c61687611832466c154816704f2100c1f88385005a05a49bc41678ebe30b41548167183a08e48cd8c1109ea138418d836384e226bc552807d241e33e218dc75f185a184435987611832466c82d831a85531d8460c850d184a101c154919b0ebe30b43b08c1904e20e743ae83630c2e196c6144363a6f21cd412a827706c6134c3a186dc86370dac99e8ca085531d7c6168761082230620b3c761183216ec00c875f185a1d8460c919b02ce1cdc30882a91b8e1c6c394827908060e92154c1670ec230642cc84fe82cf00643b08c190b321d7c616919b184a0aa423886b51b8e164c289816704ee2c5c34242a98ebe30b43b08c1923361bfc608839d0f120ec42be836706d226bc5ed8aa516060b9403e821d113d08e600c875f185a1d8460c919b0eba0aa439a82390a0e0edc18d86110aaa40bc02683f326763f321dbc36126f10c6e3b08c190472166c28383b7183a0aa43af8c2d233630442708555261640bc5548595020a26bc0a487ef0ac908e61dd81c3076e1d7c61687611832466c3ae83bd0c2208e42ce84710636095211cc75f185a0ef430883bb076e307415487350ec230648cd875d182213d4270850d0e8a396c97f8e0f0472235c81243bd8ebe30b43b08c192336101c2ce847106c246d21ddc7611832466c1dd83b723361d8460c875f185a0ef460e82a9080e146c2a0850d0e8a14e228dc75f185a305460884e10ec230648cd87010ed613fc2cf89af0a3621b442c848f00fa15961388aa484732914614873523361d7497f935316b208e46c244ff8ebe30b430886b30ec2306482d8dd30b1d0ef668683bc87631d8460c87890ebe30b42cc87350eba477c2b286b3080d0aa600c875f185a1d8460c919b185e0ec42a084ff18d6141c817804d05520e743318c2518520fcc3a483c889ff13fc3b085bb183113fe1d887611832466c1db8c6b07770d844aa43b78ec230648cd836123a90ec661783750ebe30b43b08c1923361d743b58581183a2c0c1dd85ad09fe305439c859b0b5e26bc1ce8c250d6616dc5ed83b124820edc6a48ff902fa0ffc138920f19d116de3b590c1108e237a2d7c761183230742d684ff182a141c3af8c2d23361bdc0b193791356304227fc7611832466c37b8f4d020a04244d784ff25410eee2c08c1d0ebe30b43b08c19077630542838dc7182213d427085571ba10eee5818581185e1d7c61687611832466c7a68105021226bc2be92a107761e3a18dc4d306c20c6a2c0cc2f0ec230643b58b030b02305428391b919dd16063b08c1923363d340828109135e07ac95043bd8b3a11c41de85928aff00641c29369005915f67098691118115d639584d5803213522b2c59d16b5152635b87868a6f03a47e5427f848a2ac200cc0191cb609fc479450b8d5a381223cc6a3239109fe33b8938816f0dac80340af8ae611e202dce810ca9006600c805b069224e405789310cd223ca057c05b0e964a3c495866f11e5016e02d923481370dc4048805f8d7a0aba02dc05b254a1e24211405d8136019202dc34d003314dc0578927003248d402f805d00b615846fa850b04fe16b40e3810511ee244429d880b11fe474c412887708ae135c2ec40afa46a02dc057805b0ad209fc0a3811903ed14de02d92350ada051c0f5856d00be016c6fa8ca508ad142e02d8561028d13660d581d2803348d42b0851700b644bc0a3801903d6262a12fc25f1ca1129e0f687e6894b013456843638e560d8c34741c98e4e1c7439187290caa07243ad449591b60c4c381870921a50f2639b876924ce42521bdc7391532148c44c433d8c2a0804317403f807e01ca0f1c55d03c50cde2fa8c1f147a19bc5214231824a010c22383d7046201cc05a8131027a0cdc21542c78a521dcc349423184621f2c2238043024a016c9db83d7046e193470d85050aae0cdc08982c72292324219bc2371b9e4b2c3c08e83081508de20684090d723a0a118c043088e01cc1eb84470e9a010c70d805b016a3624215833d048a19141bd412580b601041009327046201cc09280b3016a45dc3a582370c8a0f5c6c48233077243749bb42378462010403980b322ee080409282370692158c3f0423780b6010410093270462049403980b322ee08dc32180b524ae08ac253874b092a084c1e484a51a520c0c26c833713e62c0219bc337173a303c3b186a923990cde17d8311104a209c43288c5066d136660986771471129602d804104024c9c118812500e602cc8bb82370c8602d492b822b07e236721e4c4a500b6010410093270462049403980b322ee08dc32180b524ae08ac253874b044e12540838e7502620cb409e89750e5634a408090d7079219e433a8950894f0fcc80f44a58402) (ReplayFast.packedGroup 6 0x1cb43b68799104e20d44359299020a2b4c0a484fd0f9a288491044fd8e9e00ec6c38276864b12a41dc801f2686151c39684fd04260c94290c69f0d562a8a192c06d064a1db481d896e89fb151c036872d1d061a743cc886b232e17e2254c4a90cea2c0c109801f1cce18ca254c3b91d061a7433a806d05511276084800288ff399c50140a988be02a21e5d16319210ee63a78336874b0fcc08a439d86e21e521cdc08b095108ce33b8232865f19dc49e41598cee0562123c663048d03f633b80fc865b14443ee42fb82221bb2159c5a50f1a42aa13fc6bb2125091e34f86a9189109163af8c9a847b0e14400401f8cee007a11dc66314b103be1e585fd074a180a00fc0ef003e0e7433a8a448467198c4ff41e78cee198c3a08a6c82b3198c519413f8c560ee209ec75f1509007e00f867701dd03f633187cb14d903be3318a80815702cc06084fa80df19d451f401f80de007c3a58425251a09142b287fd0fb641da00fc27f00de183c6e082250e961cdc00f850507e60ffc31f85e50eca11fc05680ab0fde4b92055c7370c1e370411283f30a0a18fc2f283ff0eca11fc056874b0156375c21491e32292194200fc27f00de183c6e0822523f61cdc00f8541079e109c214802d0b6e08cc3fe80ef01f9007e13f806f0c1e370411291fb0e961cdc00f83cf084e10a401685b704661ff43e380ef865e478c6b8401f84fe01bc3078dc1050a0c6400f813d026a04ec07787970e1e1e6c6ad829f0dc503be3078dc1044a47ec39b8cab02b200b4196891e803f09fc037860f1b8208943a58645003e1c8c8a48dcc815714b43ed401f80de183c13f8dc10e9608943228125048e084c8fd823d0e6e32ac0ac802d0e520bec18183f107ae08ec6eb84d30fb6453c927801f027e079c055401fa686041400f812f01de05743968315104a42c44328521186e1bec62c427f80de09fc15986b30e9610a448a928c856701bc13f86b3235e01bc307827f0d661d2c48a8650815719dc055427f80de3a0c02782b3044e183c3a5833d04fe134494642b380de3a0c30787370566436c02785b7081217941198d5116490ace0378e831ada01bc39b860f1d06013c1f885b7046600b413f8e8723c508f6037874f1012192486c823d07ee112c22184fb19721ff4878423d8c1e370411291fb10121cdc15984f5047a13f4250849d07e203ac2db802d01661d2c402878f0f3e0e6c119480581660d143c98a99027d192603788090c920fdc40286b309f643c42128cb89013130c2638cb8900b19243a58e8308860ff49b8928c8c9313d435c8e830c1e013c1138e8704fe43c432440ab9406297c4a980ab144d20063388cee8bff16fc2ff47fd8e6e1d943088caa8fdf070c45647e78ac23cea3f0c447024a4a3207ec74b067e04940a2868101f91f1e19f81250f8e2a640a247dd8e9a4b9a3e5c9ff129e4b4452c47a98b6e3b923bfc74d0a0a1c82083c145020e050a309c61305411d6e2db802d0772144473e8102868702d405f81f682b3183c3a5873719564e4c0ac928c84671d2c6e6823306851bfe084846c8ad315a437f902e8eaf40bc16083d90ce11d462cc87868e83151452c473d92aa132c160c5070b360b0239dc04903411c8639c872b0ee614a238dc14b22c51c66703802c87230e441c980c28e17169c385852907de19c2385c4010709186630d86188e073c940a046198e4a186433885288d6329fc205406f8cd601ba0e2c765038901be3a783310e9e01bc19b839d83aa10943928df516ce170c2e0824701860e7403892f88bbb1ac42ee46ff87d619c237ec307067d1bee3548e048db30d142b681b680df01bc36c46ed82c20b9a037c6ed0e9e0cdc1cc90a10cee1d2c21288210ac237d452b8e8123862d9c3278105048e0914269839f03ce01bc0a046f78ebe325a376c74f066e22443a783310dd7109449146e18cee1a7c53b46d98cee29aa369c67712991b1e33b8a568d43143c326469589c2485a349c5af12691a3e2d186028d1b0dc404885ab033919ce6128673148906de0f881b70f651a2e36886d301850c7e3458b430d160c7c5c1468b973e0ddc5ac4685816634c21bdc0b320dd05ce0b988f4803300641bd468380323f921e7c019079d0d5e00c8356877300641dc439f80320e7a1e4c019079108be00c822e838b00640e2429980320a6233dc019113119c600c888c851b0064146444b8032112a0aec01902b919a600c8838836f00640db41fb803207ea19dc019067508ce00c823285db0064176465d8032245a326c0192601191600c937480170064005400d80320032321c01912e918fe00c907c8c4b00646d7462180324252306c0191b3117d600c8b568bd7006447745e98032492a0f3c01903cd179600c9178822b006408a45d980322c5a2dbc0191b1113c600c84f08b5f006499d458180324cfa2bec0191231159e00c8dbe8acb0064908451b80324892284c01922b113fe00c910c877b006476a43bb803235ba1dbc0191b350ec600c8d04874b006468340c38032030a1cec019207100b600c802c870b006428443638f3242c496d91d30426041404d90d705a62caa17acd330b250af600c80bf27164922154d19f0df64c3a13bcb95173908e62a092f682cf00843c3406d82ce01b41ff801923361d8460c875f185a08e40b3850700da18442028363135e))))) (q (q (q (ReplayFast.packedGroup 6 0x138460d45dfa63e02b489490e325910b2e2ef82ca84f709ec7244433886618dc31c8ffe88673eec31a8fc485973fec32b8e6a84f73eec2198fbe84bf0b2c13d425984be4ab472082591f51097e7db825f1f39000e01980310005181692280391bb9177e2ef8e69085e39922efc4370bbd17fe527845f14cd179606091a28acf3ffc31c8fc48ab31d9c2cf87948a3318943d44507876e0bba277d0f30cba18fa253c7050a3d123e1fa84f2891b034c03243e184da19c21e2c45f09190ee63078934873314dc04d421993be472c10c8a88857b02f415e41e58b3207921cac60f0c250cf61b684a6852f154414b420d81ae083219dc0cf07290cbe1f8856685f31e343e641e38b86078a167c7331dd10b06399902684931d7c343424580a6450211dc7690c410576286815c839f1a8c0e74233803a0cea017c1ab005d08362578d0083cf1d8c8e64115858211ec05f907f0e7903f61db819a815307c42d2922101f223d2037c01f0cc619dc07e8a13015201bc11981e6815302a4037867703ce08ec07e801f0e9e283450a820d0229079e07e86770cd6007c50840a9904202a207ec0fd030719dc1d440fd848a079c03786770476060c12480fd00de007c2ff86330075092603781e707ee19dc11d81830e6e007c39688cb109e0be4290842506520b3c0e486c104920074013833d0ee21934286832f0a8a296c52381f314a50cbe5248a6f0d12298217cc67700de08ec89c42478a422a2c19441e780de198c33b823b030629f43af83f903cd08ee1fb8a4c830701bc0c1823385f202a20c1c0a90cee198c0378a7d0ebe060c1fc823a830708cc17e873f0e5a15b4977876d0932209c082851925b6412410986051b82060c31741e78e7e01bc0f383f7048d079e0f3930e85f3118c3a484250fb63142152c85d244201ec24740ab854a0be2054c0ab046602ac197806f01561d3c85083f7165a1d7c00f872d0cee27d431985e513ba02a44fc42a98ada0c92055c0fd0cee01bc055813d0cd6168400f872d07f228443708a77129a126456383f5119620b42808507149621ec42e8a6308be4bd481e40ab815619dc11d86770cc6007c4a78a7d14260bf43af911481570aa4307806f07ee03f4055872d0ada19dc5268399027a1db43cc8847104e21ac96d82131d0637043bc8781064a180c0e383b9232e250c1e290668773278446e8a2c873301bc15483f70cee293400f872d127e283450a875f07c10c963c692008553007c33b866b14ae29dc4a68a110dc204243af849884ef1e340fa879081fb03f403783f9073201bc1dc80fc83e7117c44440fd81fa09dc07e81f284ef2cb433b801f064a27b207ec0fd00de0fdc15440fd81fa0aa439b8677015601bc00f8a4d09de0bf413b85410c661d2421283290a4224941fe81c9059e1f841248e83004e1dc4326850d0ab229544a58c71219915663968545129227845238c570d2913be526874f0e5a283c5058a15127e083450684e10ebe175437f85ad0a02191213bc27725dd0aa633b866b0ce504563af82a88157045403783f7022a02ac122c3f900dd02ae08a806f0156118c11940ab8cee198c0558aad022a01bc396846309de09143b6882713aa4cbc52c44ef80de04542318663003e2df2231c3290a420b3c8ed43258e7e3d4213bc75f10aa4864646411580de04541fa80ab09ae1cb433b866b064904563a790a1015619ac58c81150cee007c2318b78815701bc2ac80ab07f213bc00f86630cee293409e86490c6629644a782771425192633b8a028ab302ac03785590cc619ac32485050886180464946498cd619dc08a806f015613bc69e801f0e9e42843698a5704ee2842055c06f003e02ac31983f901f902ae037869307ea02ac00f874f23b6192419846938e9e19dc33590a10ce71b1c95e86d28c9310943a486d70e1a194c392871f24dd19162b092e28c6710948fd860f151a1482093c7290e3a49bc09341c98e2a07222ffc7630ebe288a2bdc5030af5179628681d483cb07942ff4535809600b202dc749084a016a290c7492409118e17e90bd129a042452b43b98a0a075208ac75f22e21bda037c11500dd09de17e90cc822b148433a8277077219cc30791fb080a37041f98213022a4d0c9b985e4877314841dc827723f610141c283f310020ee413b83f308c6183c20287690d25118e29083b90c1e3704109827707fe19d400f86330a420ee43078dc104264d0c733854104ee10148fd86bb07e60e143a487570a6a22b45af84628c6701b45aa8acd169a2ccc35191cc8a4309dc41086450c6619d413b85a1160609dc33a806d0a4223ea322c67500da09dc33983ff0e5a30744d78aa50d2a3042319c6750bc906160a481848bf30b0481743c98c1e1d242828a7f07e60f222a3c4351cdd118e2318d7089fb155c38544a98ce20482192c9e514ee2534525875f242d09de1dc860f04ee4d0c33a806d1b82084c00f872d0cee28245208d2525b509de9b18675160612a42a083b9064a19d429084fd003e01b439687990eda42c441a827716b20bf496d90bd0426041474181838f0607ac0c18a211a8509de3a78b4f17a600ec819827689fb2c0c036872d105a21948cb89ae864b12a42a3852107720c942f285f926864ae427e45f98a8e01b439690848bcb007c31944fd9d061a743bc87810d720dbc2a3806d0a82) (ReplayFast.packedGroup 6 0x9161478fbb097a03b47d882b701ce39240708ebf006201d4062824501ce392407682651f610e660ca8ef8851f03b47d882b701ce39240708ebf006201d40758f79018a02d46bc8d7d08860f5c848828f0a5a14ac7e18f2b097e06ac12287b9187203c410387c2851f110c05a83d7212203b47d882b701ce39240708ebf006201d40758f791af235f41478f2b073212e47de849120aa16ec27a4399834e0f5c06282450f7230e407888550f850a3e0738e4901d63de47e080ed1f620adc02980e11d7e01d406280b11f86173c25f81ab196e05440ba81790ae61e5c7aa40b7816e0dd414743778e6e15e21afd1f3033d0cbe1bb80248493194432a84d1235d058610987a8820f1a7c12441018e3e100c04783f11b820fdc080918f094239d43d786ef0f89040608080730b0602cc3c941018ece1c7c38b876502021164625849109021f643e284cd0862193c66187c8820302b438d913f0d01023e04787370202041c3b28611065e2a6435281610b560dc434987450f1d0cbe1f88403034309bc016410187e20dc42d5810702c21cdc34986a502021e3a0b0c1070b561cdc1b886930eca024435d85f1119e09ac1db410186e216ac048819f020e1d9439b86110d8a040407f8fcc820f1a9404885ab06e21aec08391e907e206840cf839910da057c0b0922c83430fc408886c4820f0fc48fd832f07e206840ed86a5012216ac1b886bb0e6e04440cf815f0202058407f92331b72415405683f70c5615e4395835f0ea6041a1afc1eb0b561a9404883710d7604b40cf839910da057c1fb90f70182451a0d0c3f103d616ac352809106e21aec39b832f02220fdc87b835f01821e4c0d046c58d4a21b41cc46a583d2023a350c1cd108e1fcc1d5870521c916c61f785a706d2381c2c044a78e661d8c35480b912f61db48d381c7094d0096012810523fa20748d38ce2804b16ac048837121ae067c0e38024892b1cc424a44a7904e16c218ac315257e20943138865094d121e39b881e88cb085c36242a5913a041415242e38b1a4db210ac7bd090e12dc03c80c91aae074410a82e320850f0e367846483db07b406143ad87861a841d69311151d1a8653c83ad1581195e32b863e8ac7158c0a1447785c2085c35284771e910aae4198a3105c22a6a0c0cfd915260aac6ee807d16c61a840c08be690db0894111802c8007000c032425d819e01aa12dc25b04ca09747d9425b9cb2096c72542198432472c5788217153521a629d853d0a1a425a05fc04f009248ca049c59d0d6a02fc04941cf8c121a7c81e81cf11022164372848890cf0e5c056483d8f1a20f242dc21303cd20f639b883c90ab14cc2988206909f158c459467d887219f2147c2df051d210e0609268907f477494046218036188241ec6b9207d20e626386dc89773eec25d8fc290670ba417289e48d171a2c3cc45dd85be17722edc1cd0bb514de29b82ae811f0fc4047832e90630fcc338432fa3f600b4112832e86471d342db8322870b10141c246fd8e9a1bf2415c3f30479207e3b286b30565205e3558a8e8f87013c01646e18e6e0ce43708b090606184446846e38e6627f22bcc5ab0af11a2e355869f13cd18761f884030b6d0a8630e82a08ce71a2c32842198c460862287c50f005915263b2854885ef1b8c34d409b81220dc435a85ab0732026c86b819d04d609bc68f80f905ee49948f4457f8b3e13ac2bf461f82be17ae088819a836306c43398f16836306b40d88f3886df09e4016400b86de187c30e800b0bd601343e145b1a3fa16c4995477584f217aa15ec1c105790dce01083728767039c27c432d80520cb20f2c78d03c903be3b387651896446c05684cf1aa21dbc3b9852d0eea1da41618d3b076603ba406c6a9264103f62d280fc90171cc470c42c78e720b1a404c2fd05fe2812402c2e10bb920063d481828fdf19ac33b89e48fc327ac53d92dd14051f762e38df48f9b1e346fe47cb8c1e37022acc3710ab11cee3a685111159020e06680828bf3045c39d4519880a0fcc28c41158bf240bc1ec81148a7f2a6494d4419868a1062230c63f005a1ca4213853e82e74c7c05640a983e21694054817287b70f6c23043ed87fa0fb42f543a5880a0e923e3c26b02b90bd608491a5265d09563b18a26817f11c412a859d04e2162426980bf05e9024e23882550b121b1c263809283431e1c0d081eb0f1d1a263c686888f5337a40374741836a22ea2bac7650ae90de63a083788f3704ac22b43bb8bb21c3c1dd868e8f2f40dc29c423592ae08d40a0474185d21d023c8cc4518ee117c64a428f851e203478843e3840e0f8a3abc66719151d463378a4e8e9719bc54140ab94ba19bc6324047808e02aa3a0c2e115390d5e39383568e7f1aac35389e48e7b1c9434d47158d561aa4557470f8bb241ea386c69f1e811c1616992a68dff1cbc579454f88be153a15cc2a70572180a37bc7630ebe2f2a376c2ed0a711b8e26985888dc31d8464146d78d561a9c560464d8c9a17f2369c0c124a11b1e05980b50db91a864c88ba700fa2a5a12fc6b504be1a6a309d02b0c251a5635486a718891a4e3b28b5a8d131d9c3a846878ec21d8c5db4673836a3d8a331c3d70d61195e21381c88c9b131427c464980fa40322ffc5ff150519161eb90908c7f420c350802c8c6b41b493d8dca8c4300a42064613981e)) (q (ReplayFast.packedGroup 6 0x3847de417f81f63eec21b80e300224bc41ec8fbd01c2055475f8851054e35a40c787fb1ef205d47aa934d034a3f0c66584f71f7d055e3d884370c7624bc7df84a11d7d03ee02680e31af235f44cf817f1eaa081494d802701e203ec79581570c1e420a0abc1ad07ae41b421590890c6a3ef40608fc3194615dc3eb87e30702055a102c11101c601344cf83d7081200b43128205011e3f041eb80111e4a3924220821f08d628e451d85451166290a10fc2f301820b1443e420581c635e46be8233040a4e4a0bfc0e3009a267c1eb84090d7235e46be80f9005a05fc7e0811f0b5606443c3852b0a5e1dda0bfc01101c604642a081719e4a051a08cc0f903124a6a071c1050a2e038c7df85571f8205c47958245056e3924069821f0232051c57e89a7038e152c439882f228a1ec4651892f031a3ed40bf421f843e3eec1eb85270a46038c7df82b71c92034c2ab8fc102e23cac1228d791afa174c2e68f791f86133c8449091057e3d54651908d0f6206347cb885509510afe026818901f215f449042b782e200fe008803e848b004421e803f1c91087e10f85571f82038c7df842f02e23cac1228e4902563de42e98c1c848b18ec19d908d1ef2328c0dc8f54843f155c7e080e31f7e10bc257841300223cac29e85c70b8a030c15882511ef204ac72480d3157e4bec0d98f551f720624490838b1ee907667aa8ca31e5505c62ab88b30a0a0fe40a8c1d5066103a6008815081c7038c00880e902a3130427d40e981d21144724842d01c600444528fbb0a4a3f0428b8fbd02a23f0c26284fa82a30f5419080e11ef20a9c75f40e989ea038e00880e31f76130c8f240e389223ef40718f790aae3f0424185171e5610d41ea832102aa05c47e188510ae613142e4908d038203966518f5481c7155c7e084a109223afc7de812b1c92038621b80df87aa12d495b892e810704ac7bc4053890a38c2017c4b309623f143068fc280230dfc05a802f016600440704051895a3ef2008c0df1c9200c40288fc1005e0b5c0088fbf0ba63c643d687b10f6a464c3fd8837100e3d540298483090a020a029c2d700223efc06280b1032a02042748ef9095a087a028c0df00a23eec01780b50166014c070cf790a120912029ce490022014c7df40a79eaa020e3148fbc80ff3de4029c33b1e550146296802f80223efc7e1802f0ba23de40748244805f00447df8fc309620b5c0298fbb05a23afc0538f7901c603a47248fb1006200bc7de848500a2020c16a8ca8805f038c724803101d200bc0088fbf09620b5c062807f09d232a44308c392326222c142881a814f029c72480df81ca091203fc48300fd029e0d580111f7e12c416b80c5016a029c431888709d2120c2428fbd078e49d2053c2d7235a24ba017c05900223efc25882d7018a3f140708fb101d23de40178fbd07aa121427482bf10c621840538857078500be7e280e11f6203940748059005e03847d880e91ef206ac0088fbf09620b5c06280b50d96029c431888709d216d424180db8ae649d2053c2d723064eb2017ce491ef201d40088fbf05ae00bc3d5892e8013002478c405386fe014c3dd91ad02a23ec407280df1c91014e7e1805301b63ef41ef80a71c9203940718fb11ef20adc7e283010d2e120c625863d032a16747cb8ef91402080c29a40a781b63ef405380111f7e12c416b80c501be1eac3da8885106e1f5206fc2d7125d036e0088fbf09620b5c218886310c246b48c980db1f62037c07284811d7d036e16b80111f7e35e46be82b71f8a036c75f84850c7a3e5c101804f03b23924071844907323de2224c0b507ae111c016842b2122190454c41d984ca247206dc2d701b60764724443185ae00447df80c509d2121475f80df051d014e029837f9d7e0b4606f82459f62054600886ef1f7d014e0088fbf1f8612c416b80c500ea3cac02a81b502a10146724803100a601d40088fbf09620b5c06280b3090a020c2748ca9050a217c61c82d100a245347aa83611f7105463df815110be15cc2748483090a09121a8cfb10dd23f1210fc21f1f790b5e0088fbf087e3924072828f8dde3ec2122d0651f7903ae0be8d130535038600886e91f7d01fe1ec8300802303b407080e71f623afc724801104ca1faa008c2451f8a039c72480eb1ef2038475f80ed1f62135c0628d791afa0044216828f08823f0403f8ef9056a149482e83d7009a191c32082370a5610c215ace4908723eea10fc17502f23d5407c85f2817746c431e828510363e5a008c01101ce03ac0a34011897a00447de80bb0971004606284d701da3ec40708ebf01d63de40738e49048a3f142a0828f00fe3be425e84491e561eb440191930f56451401880b51af235f41ef906d212214ac697846b236603ec008867b0aae15744278f97147228ec521837f050e4b4410f40bb81d63de41228fc5051e031426b80ed1f62038475f80e71c92150403f8ef90f621fec3d58053016202ec15a8fb905ae07440ba81791eaa03e48b342d781da0b747d8407f8f621fec3d691930f56014c6bb8d7b02fa0d446ab807f03a607447cb828505ae206c2ea80bb1f7912f67dd87ab228a09147e284bd096a12ec7de85e31e56328c4768f54897b1eac890841502aa0f4c7de8491060112e62968fc2890324bc7244431953219ea122c0eb1ef20914147c1a71e55) (q (ReplayFast.packedGroup 6 0x1b2c1ee4051805e3eec02280479f8210bc21b80611f7d00fe018801100720d5475f80010b32172c25a83d5007e3924795812b1ef210540d380c901d221449628179211a1fec7aa92e91bfe0aec1be81bf1f7100fe018801100720d5475f804501c23f0201cc0391f7e00bc7dd80451f824364724843700723efc86c8e49006223c475f804d125e1eac3d89145105e00fc28b811f01f2076201fc0451f82441c0004039805e3eec0228fc100620044257842f0072218c42f91ad007e3ef40238ebf125e39240958f2b1ef2069c0ab40478936025201cc02f1f7600e402380451f8210bc25784d70002172c0288e4901a613a4241845725e101460178fbb008a3f0421784af09ae00042e5812b1e560c947bc8251034e035c15881570fea37fc16e817e808f01147e0842f095e00c400883d91f7a00fc43180471c923c9409583e91ef235a410f820c808f00042e580d300a2087c274403f808a3f042178f9880733eec0228fc1085e12bc01880010b96004401c83d907de3ef46b48ebf019a014a01cc5171f7601147e0842f095e00042e5854b10e62124890886302aa3ef429e85bb09964db493b84831d7e0334274402f808a3f0401880010b9600fc0178e49088e04ac94d85171e5600e47df85fb048a152c43981e30b76451415d80e4807300bc7248f2b007e00c494d8001008e3afc0958f79007235e46be806b052e127c24790630b860dcc15d834f1eaa05e44c2402f807e00c4000802f1f7e110c73b929b00d60ffc19b406b8886130c00884f8805f011c75f803f000200bc24184851f7a1324832806b0dca3f12035c4d700221bbc7d882c501860794485402f808a3f0421e892f0f6a20dc3d887fb0f5a464c06380310002172c27484b1096612b47e18fc51f7a3b4405d8f551f62201c0178f78808f01147e08031002243ac4788fbf008e3924069843d00a2218c8d6818d053e3e5a023c04d00224ee201fc0310002172c00880f101f23cac7aa805500ee06b40238ebf012a23c47df803f23661f7c41b805100b33c947244051806223c47df8011012a01147e080010b96034c21e8050807f126c7de84ad085a111c72480d300a2218c42f91ad0f7e01ac158803f08d5011e79580f91eaa06b407880451f8200042e591b322b642343fc87b1100e3de40958e49088224ba022c55d000100c60188ebf03263de40c78f55034a066402281750002004402384a101c60164030d0d91c9101667dd85cb1af235f406781d30ff246b402c8f97031a340c21b8fb11f8222542f74059853e2882023c0311d7e064c7bc818f1eaa069403b81750002172c7df80d703a61fe43ff91ad106e01847dd8059095e32dc03f8e4904f609740c6805105b63e5c0238fb080ff3efc0308fbb095e00c475f81931ef200042e5817501ae04cc7e0842f02310186008806127463922030c0311d7e064c7bc818f1eaa069400085cb02ea3efc06b81d30ffe20dc3fc91ad00c201fc12e818d1f2e0144023846a80a3120c24d805109d101fe21f8fbe806300040ba85cb00fe39240418f7900623efc053843d0aba3f02053c0c7125e029c3d88fc30ff61362018c0df1eaa06440418f7900fe3924063800102ea172c0088d791afa00c47e08525089e178c2f78fc3093e06ac071840703a63eec31186b30c5a1fe427c806f1c7221d426384330cf900c606381750b96004401880e31f7610dc49787b10ff6074c9a681a91f863ee4262866881c7110c8a840318062031c6bc8d7d0906127c04090630f7a3f0c3fd934c81bf020c7bc807f1c9200c4063807b000216940ba85cb00220524403819d0ff21fdc3be91ad22b6464c4978081085a120c06f864d0002178c7e18f2b01ee021206fc5a50c0648c4296827a810707ac000407f8106037c7df800100fe00440998fc102ea172c0e380e31f7610bc25781199e5603a60d3838302ae1fd2071c44702e1037e008813308a204ac0b8407f819207ac7bc4009925e031c68c400180020024216844f08a2110c7248fbb1e5601fc7de80df02aa3afc42888f1211a063c072407f9c923eec7e0820501d10006795807f1f82038c0048fbf0002174c3cd8f7881c73efc000807f1f82174c7bc84db023100067df812f1e560004017828e800304bc02680e302323eec00081ad1eaa06247bf421f890a3afa08cc1191f8606f40268fbf001200441eb8447099e392406980c305624bec7aa80f91a6a09cc016400180fe3f047df8009085a00040ab87ab043e1234724421f825604be03f8fc11f7e00242168f7901ae04bc2238fbb1e5612bc12881a70562055c3fa8dff0dde0e840bfccaf1f61055e8909145082a004c8d9412f80fe051a053c0d7006224bc3d687b123261fec0409127100e120c05341199f7e12c403f8fc10b9a16b4004812f1ef23cac0bf8157023239220abc42d02ad05fe0da9145110a328c2d98f550ae606e20abc0d30b9a1eac439806b0cee1532097c07f0012071c2d681470233111c29e40fb9ab2328a03fc561001100fe9158e38801303ec7dd80090266392401f812f1ef23cac19d84f51f7d00fe07d8fbb1c9200fc7df8e4909423afc2488fbd0872037a01fc0fb1f7601fc097800981f63eec7e0803f1c9205fc2418157211a08147df80091ef2038c08c81d8801312bc21b820d10c6460c8d680090829081625084911d7e) (ReplayFast.packedGroup 6 0x2f22001c2551fb20c9c0cf81f707820314363800f000639cc3738e588007000c8d888b90f62343c41788890a99003e7528eab1bc606b446a400d8a62109420f84210abe108c3be877b0ede1de41fc878b18661fa46f4862f07ee111c1fe8727001a37a461988b30e8a1cdc1a49353001e171c050802d02923dfc11a8169028248cc8de81c707822ab40c08e35064e1a2c4bd90b1128627c4516932f140d003e2e48d51017a070413e400d883e10842fa85c9038206f42f5802c801302cc1628f2c800300bc0078f2b001a3ef47dd800102aa00247bc8139008d00461b0916e8003000477c8851211a3ca46518e2106323d546ba8fb8801f3cac7dd800d1f7a000477c8e4900660ad40aa885124ba42343da805d04410026004800f1f7e035c0068fbd096e06ac03c80011df2004494e8f2a80233cac158800f00123efc2e880d7035600440098fb1002e456c3fc845c802f000414d8ef88027000477c80f30012003c7df85d101ae06ac16e81d70ff2456c042400f801206ac0008ef9001e3cac14d915b211a1fe43d88013056202740e883a121b2392400b80628027002479580011df203cc009842d001a3ef425b81ab00f243e43dc80cf1f62160c724401785b2347c7d8401380023be479580131c9200cc067806502161eaa009c0131f82113c0068fbd002e3afc250855d09e9004e00780090356000477c85cf00c200cc78c91b71df9003e00080531df1002601c8fc30a5a004c0078037001200c413d40379f86004c00884c5196900c673a8ebe801f003c7e1400980023be40be8008801f14b47dd800d1f7a00040078ef8802714b47dd800d1f7a000477c842d001f0554795908f05350036007800d00263afa007c00f001a3afa007c00f00723de2007c00f00020512007c00f005f00449d1400f9f8200047dd803f1f7e10bc7dd8fc100023be47df8009019a05d40bd8f551e56003c0188fc30b9a00ba018c58d0996422a007c4af00023be40088d790b9600bc7e1858d03f617b476885e102de0ac4014800f26da42040d9869306b63ee2017c4af036a00c2004c0011df200240798f2a80133efc0178fc10012014401b8e4911720a14022804f24990116142801122a6011201bc01127463efc0178fc1001201440008ef9006e01542418059021e1f3c3e98123107601ac7e185cd0a9501ae1ec80011df20b8c1d78ab71eaa15cc07a92731ef206bc0dd8fb880b33efc00483d900aa120c021851708121b943778fc51f62054c3ee82a280ab3efc7dd84af005e3f040048051019a000477c8037002202043dd87c1230620dc274820d0b9a3de47e1841b03f61bbc21982c51f61014621780511f7500260178fc11f7e000477c803700223ef424280091c9201542168f2480ab000477c80371f7e3f047de848500123924008884d27463eea004c43d001100be7df80cd00023be401b80551c92004c7de8485224e00243dd827b22b614b40178fc280ab3efc0008ef902723de47958055019a00dc242829b1ab2020202ac0131f7900be000802f1df101167248f971f6230e4484400d8022126c6b48049008a0034296906524fe15fc13a815c808b126c0088d690002065c008804909360f642078d692302011402a90650a79015635d84eb10da189431740458022126c8c083d91ad20ebc3e38ab6801b00342ab9060801b3eec024849b002246041ec8453089e154c7248fbf081e47ec00680f100d5004e022842d088a114c2278fbb1c923efc49784af002501161ec80011df20114028852d1f863cac0da82210fae42348c987b1125e392402181391ef2155c1df8194808b01547df84c1092201142c38f7880ab0154724855700b1015606680551f7612bc0008ef9006e0194009c7ab22421054009806b9e5618ec84680011df2004419d8e21010a3de47dc8fc303f60ec4161835080b3418475f80cd00aa0f647dd84af0086102424180591f7600040088f2b0a7a050c26581fb0562003c0d9851b1f7101660008ef902723de47958195034e055c3db405587b2135c7dd80011df210b4217827b1f82010c0f081390aae102475f8f79090606549968f2a80a310b4008805500a2016202ac42d00223f0c0358f2500a901ae21684c9002201d4832857300d6212c7df406b80023be400884b11e561d0427285d109ba01ac7bc8ebf031635a203ac4c90906124424d8fbf1d7e03342588f2b00d701d40008ef9002203cc0da90f904420ac43eb8683232606547bc40559c92014421680011df200cc7aa80550906124424d8fbf1d7e0334795817b01f6020202ad06d07b241944aa8da50812101c3c0804f1d05014621680110a5a3f0421e8fbf20aa12442c691d509ed005e79581a700023be4079805502fa032401b8079002235dc6bd829b01d61f5c8ad908d0b96464c3e887f9032a043c08684830a2e010c228840909ee0f4c7e18215002d01162608011008a392422a84f8808b000477c80cf008a1ec43fd805100a705d40be88f11d7d0146260801109f6172c2f181d303563f0a022c0cf00023be401984c10022019421684f8807300e47e0403f87b2010c22889648073071c0008541028500c60798dc2805f4d3c7954001808a00c4000801100720d542d185991d7e00bc7dd8051007e3ef482a849702a63efc7e185fb09763f1406681b91eaa06c479583a701ee)))) (q (q (ReplayFast.packedGroup 6 0x44a2021c0df017e14140a880c7164a248c267855701be027c0108505197e4e141eb822f0ce200b48448781058e01240218341055e0ef40a040c78aae248c04f874d0a0a0fd435e8cdd0802031c0988231067d031e06f809f0e9a1414292853b25ca0f5c2d684cf2112102c063876f0ece44dc09482c91aa2070c1dd40c78a0a1ce406384ee81bf027c06f8ee507f2155c1ca40df8aae1dcc1fc871f02021d9c3b78769013e00a4282877f263e02b40b5923908524b940778d51038644a415c84f104ce0e92039c68121ba01ca05fc09f0e9a141439c80bf07460d2419f876f041608ba05fc77b0745027e06f802906060c142ab80211c0e1e0405f402980520c14183809f023603dc20280fb0b3641c4496833681f7248c014830301ee1c9c20284011bb21adc01090650d361b0402783fb0092200415780750d0e1a5430982d3248e1e9207bc02901bf0c1c182809f876a00b2045c78f0a9100a63b28ee50e9a141439c88210aae027c00d83fb0ae9006e2b08511018e34ac3a691e70382006c6ec80de8037144406380290e9a043c07b91e70d9237c428891d11a56006c3a6802701f6070418381411142003c010918d06820ef4045410f888e114c9af40298052000207bc561021d00a606380290036009c39b80f6821f14448e8810f071e009c12583450df9043e183882881ef18ac3ad40dfa05e1cea063c0290036009c3a686710222031c851862101be043c09a80f70dd9043e2888307004e359c08c40df8036009c08781011ad9031e28883070036009c3a691e70ac21f9c9af8443022a031c37e83411be2352c096862b01be23442fb8d50818f009c00d839f060e031c8528828818f04543a6856126be111c08f87370ffa18ac65580c70d01047e013801b04560456450802700360452088c027005219c400d874d042604441a481350dda03dc08ac39f00020cc2045c6bd055e022c27f40f78e9a4d7c2678511060e00a400d80270c420cb470d87fd072a3bcc11d80f68223084c0888114823300fc85a4115860e00a400d80270ce21d349af90b5084a08da088c3070052144400d85610b0a04cc39b8681007e0c8a087c7370c3a04fa086c26d0075042e3868c4f011e459207dc42126be143c29d400d850237cc00640f98166498207bd16f226d017e203840d0092017a07ac5050a76072c29c40f384361ab418a40e381c64e12078c2e10c9103ae39786e281d319ac64e40e58cde2912071c0270e16188206fc73719561d341ed802c81af0dc42a440d3a162058496d40cf87ea0452066c21703cd03263558016818f1d9c87e9318818b1dec6e740bb8b4a0e72053c6ab1b1e1e6201ac7790a6e00d2050c3490ac5027e30b82a0813b0dac30f40078da2001a042c74908c1020e3b385de81031aa4441407f8d46122203cc34b0ade06da03bc2870512061a03ac48b0ef63b8a038c459111101ae18b82130d4101963558aa480c71ccc3ce82171fb90186305847880bb1a8c8e240598e660d8a02ac0550d5e087417282950e66421418b817d1841015610e86af101d014e10e82ff152101462d1879e808f013c31740419d6601044eb89bf1366117c80840459fee3fc421b8e62808311042a3403f8e6e495201ec29114f6301c561403987de1c6201bcc0b191e07344ed40318e6e09fa017c5ab06e202441af40178e66027a009c6ab0e66085c821400f801e491c00f834d0fde0bc433582ab1b1e19ac00f867714221aac3b688270fc1003e11483ad0dae491c009837905e2003c37c401386f208a41d682f10dae491c560800f9ac6410a000c0030f522a1c6f4800f0002118c97c400f8f52000c3338c9c801b003413282611c89003673082631f55000600783f70f5237a4001800108a2111c1fc84531bea3a046e0800d0e921f6a006c03d026e1b5448a800c8003003c2b0824d0006003c3d480170a4232740008de9088e1b540094017801e1aec6f48914801b2c243258c9d1fce00341e88dfb0bf6005a006c00d0062121476c86391d85003e00782030ac9005e647888918a5003e39b8003024a14841fb83f90c5618b4007802f08a6111c02080171bea4d7c38b803905ee1b541a680368073132c93a84970b761e3c3c380211ad900be22384530052327403787651bea4d7c17b82e3092e1c74265927523aa0b9c17d878f02ce12aa007c7370c5618b41fc83f7024a1484001800e802f009c1e7400f888e04940388df5001e04c408884ab002e00ba01bc0130001005e17b84cb24ea171c13580c2801f111c229935f0e3a1c5c6fa851100e21144014812502060b8c17b8d6d006e003c00b403783820be484985c1252600ce13480c2801f01bc36a864b001e003427080319faa18e4811402f8daa0004009801780de3272009c6370acd003e3ab8a70801b199c52740038abe1d14001935f0006157c2118779001a3a04317844b00824932006c0030e8a157c619853d07ee115c262886909f5000e00183fd08461de43a2855f0a7241e4288862f08964932001c41f0842157c211876f0e8a30cc39b8531001a000c2e4800f0cf618ac54c400f837a4142001c44708461dec29885c70e6e1d14212876f0abe22cc1a49353001a215420f877d07f21e2c619874f085a0ff43158565044e1cac11d80f1153203fc142832b0282165422c924f033e0f04001825b0cce) (q (ReplayFast.packedGroup 6 0x2f6c5818093183a02a44d78065022e2d6417e8093014601b48fc8e8280cb1a9c3548065184a023c60840a996b20bf439983a1014601b40e680b3154a02a4353869f184a30b4741827104260c7c3d140a98e6601b440a8841070e2912049cc29012630b4305863116061ccc6618106812729140548631018e09c45cf8b030126033c608409384e22e7c308808f012626bc05f816507fe3052063c0c7154a0b940368a4500262c0a063cbdb1cb6047a05bc7690205028e58180c717b61e043c1877101ca30943bc8795154a046405b87810f061dc40728c250ef21e540518aa48247058c05f40b78f021e0c3b880e5184a1de43ca8aa505ca1ae460886b30e661a740368b59148a085c0928805135e02dc82280be818f031c35d8116818f291406381230d3a01b4094866f184a1acc5aa8017154504a6063811f0f061e0459690210d66101c23e811e818f29143378a45018e0d3c33f87830f021de43b88c250f2a0492063ca450256199c5cd8129018e1aec05441298d7202a2063caa102462d4c57f93311046116c33f811f089a30340638129135104ae0ff811e8253156c01d4125985a2c0c5cf84771549048e1a3811f948a19dc6174119842e291208bc0e51849033e354885b1bd102ee3c68559019e02ea08ac1090a39044635490c280bf4bf402f410f86d20dec1a1868303ee20fc1c9836482070dac8ef41018e522ff2066c6ab019903ee85e870908d900661f986710c2a006431740f78b46040401840f38e6e14fa078c819082e2a7a073c21b0d5a03cc38387090c4e1bcc28f40838d52138404140e1a34e48ba051c2fd0145037e1c288310a51034681a814c819f1d940808172818f085c07840a3814640b205fc211190602fc60c8241000631e205fc67914d102ce35581cd184102a63378c2481171d1c567408383ce0b3c45782610de102060f885a50f1a23d415e80a8809f0244910402f820a00ba022c7310ed9010e585896700fa2a3a01bc117005900366ec8a7f006e0fcc00681130341003601b83f30aa2376400680290a0a01bc02180450bf614f40958539015a1d2436984d107c2192c8438c2f1ce6405421e9018808b0a5c021c037004200a42a883ff001a13cc98f804107e61aec53f8dd91042141439c85c320c60aec02190890a66183c8be8a990059010e0378b09189e00840598581210e30bc021881110b2314c6418c9f08be0202021cdb71b6610bc6d64037806e123c35e8551001a010c4298491008a11a4625853c808b00dc13784fc808700a40068821006e123c6ec80430b860aec2a8802114fe0fbc14685b10082168400a86190e92376439c8a990105010e2a8800d0a0a14e43a4801480831da44334037808200dc292800d017e208429e8ca5025604b4165831a806f00a41a68041104200340148505008614949c280bf261200dc027808b008a0c6a045cd370042022a059c6d319023c8427f408b8a7a170c0b68aab17f901161cb90870089013e037866b04e230941cb9395008b3fc40228ff7085e013c7fa40378082149c41080210e7200dc045806e809326cc5f281cd1879010e0208043001a4c22021c0491d6201040068f8701663e242428043017e3e1421785571f1502fe1eb9306816700340598f850cc613d2059cf87001a13d40248eb1001a15447c5804f01c238b2027c0e705d613e2021cc250cd6303a020c557001a1414020853d015a0f5c214840b009e20040218c9c815b14f43228538808340bc6ec800d212e010404fc1bd0e0501060068dd9205e425c2828529092e1e0465f938500922084014802102da07dc2e491d70da6133c4568e810e3a1a6c5fe806f063648cc843831d008101264108957001a155c0718cbf11e2012401683d718460c6a041c0290a0a1ce43a4830d1269004610182ae801b2084014808300221dec2d0859b0a4e003404f83432115027e7d38ee306990036282855325c600442cd800d0d6e0fd483c8df520ca108413586dd0d35020e1fc8553089a14140a8401187d60fec4968113005a09bc006c553001a11341fc850523a20cc2006c0ad04da0fd44108553019e4c7c0088801001a0fe4014850523a2027c28280ad01061ce48be409f8e8a027c64e40ad87d612a4008800d07d6208401087810ef6149c056878124660a0c0598354815b00841fd882107ea154c014858104d208d477182af244e034204fd087069a3fcc2ff86610f210256136802c801b154c014800d1e42027c2f2809480230fe41fd8f68801b0fe42828425001a070c8f3874506610036006842107d6080c28283fb0aa608f42b48671005a17249b58010801b00a4210800d012a027e1f5850507f616bc1368671005a00460088102812b438427f400d9002108421286df088e141401481c323ce1d14325800d150d020e2a983f50052008428287690eca1dc438b871f0e461d9c3b9872107d64c7c05685e521c620842548083012a0abc7a99381013d020e3b28767263e02b43b480830402427404fc14b088e3c82021cc990cbe30ba014c04301be027c4918557164a133c014816b084e02fc3b8876f0ece03bc89b8d51251644a40e186b10776128414c868e817f1d342828739040e37c43214029964a248c26785571042010c06f809f00521d34282873907ea075420f83e30ede1c7c3b3877301de44dc3908d510572) (ReplayFast.packedGroup 6 0x394030818101561ccc416886f028605249b383c901a9050e13880e5044603a40a1875f01561ccc3b688470306062495881c724060dd470290b10b4a4a0c121930501a5018611180ab04e203a404780e5038206a40c0875f1b2e0182111c14306d61da409181fb04d61e543c78207041617b40ce80870065050e0a1812303f6080e1358269067a07261018205018501fe6918d8b00fd050e410814304460722130c261038107263a4816d824a07020a1c1431886023c13880e901ca09d40c04143811e088c13081c102da0dac3b481e90bf2050c66081c8844709840e086bb1d06088c319838907d905b61308769038209b413b8633044a088c047860f02da33f213bc7cb038109d60a4854e84db1dec1c4833284d707ec091836b044e029c05f83e5094a0252113c12303f6089a133c12302f103ee07d87011f25099603f818084c706bc0c181a71f9109863338188848b09140c0425f8d5602ea12dc25b02d1097698b8e2f02d205ec388812a82b3056485e425b80fa05ea128c0ab0212019a126c2010f99046608c819484971d9493f8040848b01f405d42418e5e21e211fc1cb043602aa013c219009e097c1108073004e4e1a0e7c503039d019621b8064847b10fc032423b8876019211bc4e300c908d621e80648467110403242318a860192117c67900c908ae2b985c8817f164405f42278b2602fa110c595017d087e2cb80be843311c405f421588e602fa108c475017d083623780be841716f405f42078b7e02fa102c5c5017d080e2e380be840316ec05f41ff8a2602fa0fec515017d07ee2cf80be83f3166c05f41f78b3202fa05ec50d017d002605e800883cb1cbc285405180a218d20f0c749047d021632e80848073169c01c41278e46049a0ddc1bb0d521a9c0ca808f03950766399804319ed075e336806482e3297c50c81711405075614e8219258e234a0e9c1bf0dfd056617f82fd02b1074626e8064839b47dc0554049809225ec0c94077805613f2026c1cd00ed007e00f804c8397007c64c40a3803e028a048c01f0121010e00f80428093007c02441c1803e32720dfc01f075906ee00f88168373007c37041b7803e184a0dac01f0ded06ce00f87148363007c34a41af803e0ce20d6c01f06f106ae00f86f48197007c06541a9803e192a0d3c01f210d069600f8b088347007c38641a1803e2e420ccc01f1869065e00f8b60832b007c5854193803e2f920c8c01f1391063e00f8958831b007c57a4189803e2a1a0c3c01f1569060e00f8c0a8303007c629417f803e2f3a0bec01f191d05ee00f8ba482d3007c54a4159803e2cfa0abc01f176104ae00f898e823b007c5124111803e2a3a085c01f13d1041e00f89668207007c51a40f7803e313a017c799119642c48d3802e8047007c0119323193103a600f8c9e81cf1e9c42e83710292067c121807b038e36c42bb811081cb007c08540d3803e2e0205dc01f159502ae00f8b2e814f13ac05f408186e20c44189821300df041401a401f8cee039400f8a1907521ea4109806f07f2297c2a2847e80f3104405f406f803e01e4037808100f229cc501818301ca09dc05588008103029c03c808114e60ea41b686bb01ee05a440080bf0426041c501872d10120c4485886fb128e28740b28a46810305d404040a781d201e40538a7303060d9c3b4883d1002280c055ca5125c227ac4a9807d020612ac24e8a5e814f01e4037ca730306121c037408180f2254c0188a7280f30ea4040807900de0ea40538371011e09c453985a51fb2280c52884a7144d029e4a98079075201bc5018a190206297c084827106a6289a040c0e50256056203cc3a90e9e0d3450c8a0305e21cb406989eb01e2029a039c58f017d017e212805e809b2ec47178b10806300c403c85b9009a101a018c0790f1a07c42d286bb0062023c2ac8157010202ec043808d00e6179427c855d0bed01ce1a2807280f31e3403c811d0b4a15b415484ed0db21ecc03780ab0062156486a91fb0346091c32540ab80f2169415482770b720474037810b09ae42840558c990e961d44543821b01ce0a94767417983d61a3203bc0770582061a03bc28b21ca1fb43f890b1108a0c5c03b83aa82e74a8405f40a381461d7c6378731011e276c34f8b2f0eda209c20c932f170105c64a982f50a061b3405f402f805e47f208bc75f022d024e049892882df024c24940d78126035a0b6c0930cad05ae0498548810b024c042411d812604720b4c0930d11059e049857482c7024c31f41278126049a0b0c09305650576049841c82af024c19a41558126190a0a9c0930475054604981f8829b024c80e414b81264d4a0a2c09311c5050e0498d288283024c2be413f8126082a09cc09324dd04d6049917c8267024c3c3412f81261caa048cb2f05fe2f3a028d0910c8e13246e5404f8b3a02fa026c09303e204743c6836d0d7a0144027901d01221a340269109045648ca095d3810a4104a61f984050b6d04963328064823f085c16f87332085046626f8064822f1a7c07d405181260142081c6750205041e11282231055040e1fc806481d309c403740e58cea0192063c65b01d102de20c800e815307f419b40a3993219bc54340939c2e1c4c0ea87350e6e0cda045c5a5016d01960328c33023d01b62b5808a80cb047c0328349109e047a032c11f1cb6))) (q (ReplayFast.packedGroup 6 0x154c28291d1002a0fe41984015802a01d200bc1bd045500562828555002a180428287450aaa113400c8015084e19c421481130236004c04a8397226e04d200ac505002e1d142aa801500ee4b9a00ac017002a1d142aa87550ef6119a00cc015003203ac11481130236141456280170e8a15542268013003622cc098873f0a7214ec26783d7194e05041cb82551fb2075471d82331f59006e3a284a280331d1425180150452044c28280170e8a155400d803d003200a409887a10eaa38d43bd813f0072119a014c01504520b847d1401b8aaa113417840198aaa006409888b2803300541148113002e1d142aa80130a0a1e8400d80191c6a04e409f80390d09006e00a8229002e1554226801b18720964096823504a638dc2e989e280371e8428287450aaa004c0a5813f03c219c200cc0170aaa38fc1198fae802f3b8c3a285050ef60fac3bb84a8802b1d142aa801504ae1de43b7801900e900561fc87450aaa03d2009c013080a00540898016802b155c00a8013072a04a43bf40178026248c59284cf005220841ff8099002e03bc1e540178a32004a00ac3f90027004c3bd83a3002600a43b9874d0a0a024c00985a903f21e1400a801706062c9400d8ceb0459006e2ab80130b52006c07140178b524a4c59240158026169c01485a9241e004c2d38029019616a40e58015020e005c0c74015805206fc00a4017843a02240fc40158026169c01480cb0b52072c0fc87610b421e1400a82410221005606592470ec2005400b830306ca310c1ba80a50091005e3b0825b02f63ae41a2811d0bba068200ac0cb029e3aa40f38042802701b400981210226248c1eb811b038a06d40e581d703961bac0e0860700520fd406581d2802700a405b400b806e1acc0024007825604240ab400183f61e0400285ab02fe06040558001039607948588de1031100062d581810d5216942d481fb0f0200140488761039a084c00080d518d64bda002c18900e20014069803304be001c3b080170155001603886ab000a035439880070ec20c0c1b5800b06ca0dd403880331886004c0d6905280271d84355881108b6021a005c00b06061da40a280128017057c0a480370c221894201800a8027057c0ad8149000a035439880070ec200cc01b836b0ed2011c1bb84190f1e004c072806922be16b422c8403005a09cc2ec870f24d608e42fd4013806610640d680070ec201c400a818d0026040a00ac033006e011c20c81ad000e001406a807100ba00540dd405d8e621d84829837508061dd2023c15f006e0174023836e810f0634232810280bb0524005c0330ed200ec0b080e9000e001406a85030e6201c455c819300160652002c0ab000a01c410b8188800b01c4355803700661da402e81610b5200143b481610076057c20283f306dd0176003876100e202ac8188182806f017420c9381006600dc01d83310c2e02a201bc0ab039601c410e808700461abc01986bf006e02263b08240810f1da40b0805c806f16941b58123000e018413c808706ca0b2434882270442082c0fe803701f9021e1b5812304f216940308033061600b417781f1001d008e3bc80330d6a008a042c3650292153c0914071806602ea00ac00700171d84355811f0311001e0918086800b00cc01d836b04f2001405a81e905de486c00385e907d20fc400a400580664d6c1b5808700e2067400580050112036a005c36b006600ec9ad807105de06740438085045602c41c6809700161dd42c481e1157a0342042c03300764d6c1b5807103360bbc13c808505da00cc01d835d06d60bbc04e816709aa028e3a48588810b0dac019803b26b601c417782790ed20d94393830b010a1622043c76906d607ec09980a3010e030c13c8061014e1ca40fe8365005a0b2428340a786d607ec0308279017e17b405340c78e4a1a6411040c383f6030c05e82208187028c043876906d607ec0998033018602fc5ae85ed033a0bbc1b58e11215a083427f85808187028c04381fb00660dac39481ff213e11ec13990ad076e00140ce408783f6082c04340a38ed20dac0fd8133006600ec9ad80a3042a089c11084d30e79028e0fd8033007601841b582790146029e177809d0059028e3c7807183ba07b2030c1ff0422088202ec033001d015e11892f6806701c4018800d04e209a403081cb00e200cc09181a301b203a40ad81490e5e2ae4304872f1baa11640c085d900ad00ce0388031001a01c40bc807103d601c42d2836b033a090c082807b00c206c401981cb04e203a4304805d114e22ac435885d24120f140cc405d80ba0602019c0710b4a00cc043c0bd017d00ce038803106d61694019819d010e077c0f7820b01460e440808220810f16941b5836504d21ca41db820b017d00ce03885a5011a021c053820b040e00ca053c0a7017e07fc04a40a380e200c403080a303960dac138820b156e29d40e1927f07220f9c0618bfd059a1c7432c80c68147099c038c0a3030205f403081cb0e5e05740e781fb03e61e3c06b81a5017a01c411041f3839e07ec0ae8202839f028c0be827101d2060422f806103961d840c0872f1111057613881230292028c03081cb01d220840c081cf01a9028e0ae82710f1e208405180e8828709c4074406184e2023c07480ab0ebe1ccc111806102fa07cc0c0406184e203a43af8223011e) (q (ReplayFast.packedGroup 6 0x289a018c00f000200a4542801914e6280c00d8953004e1a7c017800314f61ccc3cc90b10062294427088e110161254187807b01024baa018c00f000228dc501805911422862017c001001e28dc00c8a730036254c0138a030e6600a4542869f0eda20d41188237022e0ab408281c7033602840a48a1912c2289c02b81228053006c4a98027140600a40178271011e289c0678a50805f280c53d86a7005e084c120402f801e006c353816b003229cc501809b14a21384405849500f601ba014ca0313d61aac017802914f500be0078a3714061ccc355876d10261acc3088b20804f00043a2876104aa04f41b58123018e018413c84a502a500960078229007a03c41788d628037009400d8952804b00043bd8423001e280c08487850f0200645398a370462008c528804f0ec2471c026887113d6209c03540238462074436190c50bb5006e00c8a730b5607ec528801b0d52015a00dc0010ef6108a00cc02714f60094528801b0ec207dc12a8a030032008a00dc00100360094528802714f61ab43c48a030046169406b8029807a090200dc02714f600945288a030046006c4108a5e803700040138a7b004a29445018023150a313476b84d70b5a006c10040278002000c0008789004e095c0928a80804f156c00040258002003c3ac8a190f1228dc0068171189a127c248808b0082289c0a685e713d5008e4a980150d5a175a00fc00f146e188c11489eb052203c41788d6300a900560068a5e80270004001822e801f396c000400b8002093c09c8725214d001e1a18016800b00042af805a800300340558005001e0004003800a801f00a40094005869e000400a800a80030014019817f0312001400080310e66009c0f3823f011e03540be818101061b0413083290071002e0138495003d001600980bb031203340bf400181aa0004055802704a21252000c027004a00140c180d503021cc400080bb001603a40d28fc906ea003c0bf836b06060212007c001005d002e01380d5000202ec005817f015603340c44001835600a40bf80ab1c5e04140c18371000206bc02288470756071c1ac819a800b02ac01f800f0c22001435a802725da079a007c00f1fce00140138022807f3f9c0028027007e008e01180aa807f0014017c189017603a423b80aa800b00140bf40238ec600ba002c0230009009601280330025009605580250e66098c05d40258306069c0bf80ab000200fc0238025032d011e1b88001094d00fe1b8832f094e0602016c21900f20e6c0e440278d4e072c0138049005a172c1fb8c6a805b1aa40c0825f0d4e072c34f80e90c221d9434e840304de011c02782191b9600fc1f8802d03fa03fc039812f09a6028a023c69f01d2097c138817f01aa1a9c0e5825f0156023c281806701c20452013c02704be1a9c0e586a9011e0602013c69f01d21a9c0e586ab008e06cc0c380ab031e1844009816902ca02f4013404781561a7c07486a7039600a402480d5008e06445df80438086059402740498d520602023c0d50b46019c35381cb0d3e03a4014817f0087100c9798165103a08648d3826f1b0e052401fc061044207f401640398ec6232c8d3805704622034444919f0b5a116428091f3043d00de67e8e83080d00a6055800d0066019c06a85d70d3e050a00dc45f00fd004e00980aa803302f41008123017d004e009800b00761ccc0748037000a1ae43c087790ebe00342ae81eb01aa06042fe80b90b5a080443d857a8027006405d80130156003400781b90312005403140198832004e05d80ab002600343558067003205f400a80d3262e12643b081a5017a07dc1008073043202fc12281848033019c069818301aa0b948234013802602ac399801b0d561e64858801923a6034a00dc10b0026006405580630175004e130875f01d21d8400980bd0ed6006405587690e92185c09780bb0612003406a8189042e19bc07d81cb048e31aa00cc00d002b094406a401383ee0932006c015001a006419b400d801a04840fc85571bb2006400a8505024a07043a48601085214e411580b1013d0036006811307e621b4006804b249900361ff8047002a00e44108105003201242a8800d07e600fc90781b300260a5c34284c51072349c10083b3015e372c0748043032a044400d81068027005401c80491042041400c8029022604640f18015001a06cc2a8801900261414021853d015a139c2fd81771146071c5fe825c8087005400982010ec20172014c015009200e42a8803f0a0a00641f992e7104200340d9920f072a149c0ec80ab00ca00a435980510a7a010c10080af05ed01960f18113002a15440828013025a17ec30182010efa1d841168bfd02b1012600a8039002620842ab852707e6044c08d81050f1e012407b81a50156017624c80d28093141400c803f25ce1c5c359802d026609e41b9403f80261414300824b077100e600c80150a0a00e40988047009213d40db87c5007e05b2024c019002a155c0238039026204b429388210a0a1e3419282eb05721a1427c80ed0796062401f81510c0900e601c80478226046c1f9820f005900e6293803880870054269820509961d846e5882d01d2217413240398032155c00a8039036e13d400a85051b4e00fc6f48028807307d419282eb0766051a014c1a92011006e22f807d1db6379c0328ed28033) (ReplayFast.packedGroup 5 0xc00080070cde2c9a000c007000200943af8763000619bc5e28271192d00060068003000e00043378c668003000c337800100060064003800b0036001400480c9005232240108ac305d2333496a904706ea00ec5fd89d1001e435c6b280108003000c00c80070016006c00280090e6600a4109803d0436322401082e9208e27440088bfb188e232c1498499045e21ec01d8105003e000413881730ef6325c07393668023001c010800900b201145b6400b8cce000a004c029000619bc5bc80078026000a002c0150276009c018802f001600a400480430082001413886db000e009c018802f0052002c9c080050012010402180390efa1de43b786db024e1944026861b01ba0abc6f88154800b009c018802f0012010402180290016001436d80070b16005a003c027002100160148027006200bc004800b0ef21dec3b78617002e00fc8fd8e83044a4e040b780df000a185c0208043006e43dc0168163000e4daa00bc0090052009c018802f0072002c3be876f270219540b7805f002a04b401380c5006100468fd860f1fa5002600a800b004e00c43be812d0ef6004402480470012186c30780170316082401a4017833e02341ab401180524e0400a812d0016009c018877d0022062c04681db0ef64ce400b802706ae0922008c01503b6009c018877b025a1df499c80292702005c124860f004e00c43be800b0ef20abc0088208802f009c30b86728017005409b800b124a002c0138031005e00740608425002d00760058029084a009c9c0801c801700a40138031005e1dbc01190f701f2131c261800b0ca5008e00a81370046012c015823b04663972015ce5f047a3faa014c0330029007632983cd0da2476a00dc66f1925005e014853b0a7a005c05e400f8056007400d4007801e001a026c00f021d000612b8000806b003c01a404b801e03c2024c00f1085011e0079226808b003c04d4043801e0d0a020c00f06f500fe3f280008077003c9ca4039801e22a2019c349000100c63aa8000805f1e2400040298e8a0002013c7430001008e00782f08043003c601401f8ae2000200dc775021900666198000802b213c0004003802a280c00d800314f61a9c2eb4003801e000400f8a030036042400c8a73146e000c1188023022e294454282710086289a00fc001001e1d14501801b021205d428b8733146e006453989eb003e03c417880b314f61d7409e8d0b0c2203ca00dc00f0002254c00d8a030e6628dc01380290efa00841b589eb1f920e8c7ec40298002254c00c8a0300522a14017800314f600c44f5803b00a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39384 : (runProg 6 (evenMask 217) (s39384,get4 s39384 0) p39384).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h63 h64 h75 h76 h84 h85 h90 h98 h107 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u21 := (R u85 Z1023 85)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have good : Claims4 f s39384 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3488,(R Z7755 u28 28),(R u1 Z3 1)⟩,⟨(R u65 Z840 65),(R (R Z5086 u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u98 Z1756 98),Z5641,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2505,Z6744,Z2505,Z2505⟩⟩,⟨⟨Z269,Z3738,Z269,Z269⟩,⟨(R u85 (R Z1074 u69 69) 85),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R Z1923 u69 69),(R (R Z5834 u63 63) u127 127),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2722,Z6874,Z2722,Z2722⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4367 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R Z5361 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z6100,Z2083,Z2083⟩,⟨(R u57 Z2943 57),(R Z7130 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4965 u63 63) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1574,(R (R Z5508 u63 63) u127 127),Z1574,Z1574⟩,⟨(R Z2320 u46 46),Z6424,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u126 Z3207 126),Z7440,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3566,Z7824,(R u65 Z25 65)⟩,⟨Z887,(R Z5110 u84 84),Z887,Z887⟩,⟨(R u107 Z1796 107),Z5694,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2556,Z6773,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z308 7),Z3793,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u85 Z1110 85),Z5253,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R u98 Z1963 98),(R Z5886 u75 75),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u62 Z2777 62),Z6898,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z514 u12 12),Z4666,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1359,(R Z5401 u90 90),Z1359,Z1359⟩,⟨(R (R Z2162 u34 34) u46 46),(R Z6208 u75 75),(R (R Z2162 u34 34) u46 46),(R (R Z2162 u34 34) u46 46)⟩,⟨(R u121 Z2959 121),(R Z7196 u75 75),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z704,Z4989,Z704,Z704⟩,⟨Z1606,Z5535,Z1606,Z1606⟩,⟨(R u126 Z2386 126),(R Z6536 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3331,Z7500,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z942,(R Z5134 u84 84),Z942,Z942⟩,⟨(R u52 Z1838 52),Z5738,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2651,Z6802,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z332 71),Z3861,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),Z5301,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2007 71),Z5996,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2825,Z6967,Z2825,Z2825⟩⟩,⟨⟨(R u76 (R Z594 u75 75) 76),(R Z4907 u84 84),(R u76 (R Z594 u75 75) 76),(R u76 (R Z594 u75 75) 76)⟩,⟨(R Z1392 u75 75),(R (R Z5430 u63 63) u127 127),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2242,Z6292,Z2242,Z2242⟩,⟨(R u57 Z3033 57),(R Z7274 u75 75),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5035 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1649,Z5572,Z1649,Z1649⟩,⟨(R u107 Z2432 107),Z6636,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3380,(R Z7593 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z141,Z3690,Z141,Z141⟩,⟨(R u52 Z983 52),(R Z5165 u84 84),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1885,(R (R Z5773 u63 63) u127 127),Z1885,Z1885⟩,⟨(R u52 Z2670 52),Z6838,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4050 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u56 Z1195 56),(R Z5333 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u56 Z2044 56),Z6048,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2881 56),(R Z7037 u75 75),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z632,(R Z4946 u90 90),Z632,Z632⟩,⟨(R u85 Z1487 85),Z5462,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6352,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7358 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z790 76),(R Z5063 u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1700 65),Z5603,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2484,(R Z6721 u28 28),Z2484,Z2484⟩,⟨Z3441,Z7701,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3503,(R Z7762 u28 28),(R u1 Z7 1)⟩,⟨(R u85 (R u65 Z849 65) 85),(R Z5090 u84 84),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨(R u98 Z1760 98),(R (R Z5649 u63 63) u127 127),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨(R u57 Z2512 57),(R Z6751 u75 75),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z288,Z3754,Z288,Z288⟩,⟨Z1089,(R Z5195 u90 90),Z1089,Z1089⟩,⟨(R (R Z1945 u34 34) u46 46),(R (R Z5842 u63 63) u127 127),(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,⟨(R Z2743 u21 21),(R Z6884 u75 75),(R Z2743 u21 21),(R Z2743 u21 21)⟩⟩,⟨⟨Z459,Z4430,Z459,Z459⟩,⟨(R u121 Z1279 121),(R Z5369 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2117 121),Z6120,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2947 57),Z7141,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z679,Z4972,Z679,Z679⟩,⟨Z1580,Z5513,Z1580,Z1580⟩,⟨Z2332,Z6436,Z2332,Z2332⟩,⟨(R u126 Z3302 126),(R Z7448 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,Z7843,(R u65 Z32 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5115 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u107 Z1808 107),(R (R Z5701 u63 63) u127 127),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u98 Z2592 98),Z6780,(R u98 Z2592 98),(R u98 Z2592 98)⟩⟩,⟨⟨(R u7 Z315 7),Z3806,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1116,Z5261,Z1116,Z1116⟩,⟨Z1974,Z5930,Z1974,Z1974⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6918,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4689 u63 63) u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1365 u28 28),(R (R (R Z5411 u63 63) u90 90) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2185,(R Z6232 u75 75),Z2185,Z2185⟩,⟨(R u121 Z2963 121),(R Z7211 u75 75),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4997,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5543,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u126 Z2393 126),(R Z6560 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3341,Z7518,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3620,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z964 u84 84),(R Z5141 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1849,Z5743,Z1849,Z1849⟩,⟨Z2657,(R Z6808 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z336 7),Z3868,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u85 (R u71 Z1169 71) 85),(R (R Z5309 u63 63) u127 127),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R u71 Z2016 71),Z6012,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u56 Z2831 56),(R Z6994 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z599,(R Z4911 u84 84),Z599,Z599⟩,⟨(R u76 Z1430 76),Z5437,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2259,(R Z6311 u28 28),Z2259,Z2259⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7289 u75 75),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z768,Z5040,Z768,Z768⟩,⟨Z1654,(R (R Z5580 u63 63) u127 127),Z1654,Z1654⟩,⟨(R Z2451 u127 127),Z6656,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3386,Z7612,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3708,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u85 Z1051 85),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z1898,Z5779,Z1898,Z1898⟩,⟨(R u52 Z2675 52),(R Z6843 u28 28),(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u71 Z368 71),Z4114,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u56 Z1200 56),(R Z5340 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2052,(R Z6063 u28 28),Z2052,Z2052⟩,⟨(R u56 Z2888 56),Z7059,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z644,(R (R (R Z4951 u63 63) u90 90) u127 127),Z644,Z644⟩,⟨(R u126 Z1535 126),(R (R Z5472 u63 63) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u76 Z2283 76),Z6368,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7378,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z796 76),(R Z5071 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u98 Z1739 98),Z5610,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2488,Z6726,Z2488,Z2488⟩,⟨Z3449,Z7719,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3531,Z7783,(R u1 Z15 1)⟩,⟨(R u85 (R u65 Z856 65) 85),(R Z5096 u84 84),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨(R u98 Z1764 98),(R (R Z5662 u63 63) u127 127),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨(R u121 Z2538 121),(R Z6757 u75 75),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z293,Z3760,Z293,Z293⟩,⟨(R (R Z1100 u21 21) u30 30),(R (R (R Z5207 u63 63) u90 90) u127 127),(R (R Z1100 u21 21) u30 30),(R (R Z1100 u21 21) u30 30)⟩,⟨(R u98 Z1951 98),Z5855,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u85 Z2755 85),Z6888,(R u85 Z2755 85),(R u85 Z2755 85)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4510 u63 63) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5380 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6151,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2951 121),Z7155,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z684,(R (R Z4978 u63 63) u127 127),Z684,Z684⟩,⟨Z1590,Z5519,Z1590,Z1590⟩,⟨Z2344,(R Z6496 u28 28),Z2344,Z2344⟩,⟨Z3318,Z7469,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,(R Z5121 u84 84),Z917,Z917⟩,⟨(R u52 Z1824 52),Z5711,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2613,Z6788,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z320 71),Z3829,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1129,(R (R Z5267 u63 63) u127 127),Z1129,Z1129⟩,⟨(R u7 Z1986 7),(R Z5964 u75 75),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2792 62),(R Z6936 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4706 u63 63) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1374,Z5418,Z1374,Z1374⟩,⟨(R u107 Z2226 107),Z6252,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7244 u75 75),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z720 7),Z5006,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1635,Z5549,Z1635,Z1635⟩,⟨Z2405,Z6580,Z2405,Z2405⟩,⟨Z3355,(R Z7578 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z88,Z3647,Z88,Z88⟩,⟨Z969,(R (R (R Z5147 u63 63) u84 84) u127 127),Z969,Z969⟩,⟨(R u98 Z1857 98),(R (R Z5749 u63 63) u127 127),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R Z2661 u116 116),Z6814,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z340 7),Z3876,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),(R Z5317 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2022 71),Z6029,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2863,Z7005,Z2863,Z2863⟩⟩,⟨⟨Z615,(R Z4919 u84 84),Z615,Z615⟩,⟨Z1459,Z5447,Z1459,Z1459⟩,⟨(R u107 Z2269 107),Z6321,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7309,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5046 u63 63) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1658,Z5587,Z1658,Z1658⟩,⟨Z2463,Z6675,Z2463,Z2463⟩,⟨Z3413,Z7619,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3715,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u85 Z1058 85),(R Z5176 u84 84),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z1905,Z5819,Z1905,Z1905⟩,⟨(R u52 Z2680 52),Z6852,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨Z387,(R Z4171 u84 84),Z387,Z387⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5346 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2071,Z6075,Z2071,Z2071⟩,⟨(R (R u56 Z2902 56) u64 64),Z7067,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R Z650 u69 69),Z4955,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u126 Z1546 126),Z5486,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u76 Z2288 76),Z6392,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3197 126),Z7398,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z800,(R (R Z5075 u84 84) u90 90),Z800,Z800⟩,⟨(R u98 Z1744 98),(R (R Z5616 u63 63) u127 127),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2495,Z6733,Z2495,Z2495⟩,⟨Z3456,(R Z7734 u28 28),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3548,Z7793,(R u65 Z19 65)⟩,⟨Z877,(R (R (R Z5101 u63 63) u84 84) u127 127),Z877,Z877⟩,⟨(R Z1789 u43 43),(R (R Z5686 u63 63) u127 127),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2547 121),Z6768,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z298 u69 69),Z3778,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1104 85),Z5240,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u98 Z1956 98),(R (R Z5862 u63 63) u127 127),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u85 Z2764 85),Z6894,(R u85 Z2764 85),(R u85 Z2764 85)⟩⟩,⟨⟨(R u76 Z479 76),Z4582,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1341,(R Z5395 u90 90),Z1341,Z1341⟩,⟨Z2140,(R Z6184 u75 75),Z2140,Z2140⟩,⟨(R u121 Z2955 121),(R Z7179 u75 75),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z695,Z4983,Z695,Z695⟩,⟨(R Z1602 u127 127),Z5526,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u126 Z2377 126),Z6516,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3323,Z7494,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3610,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z926,(R Z5128 u84 84),Z926,Z926⟩,⟨(R u52 Z1828 52),(R (R Z5731 u63 63) u127 127),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2623 52),(R Z6796 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u71 Z328 71),Z3837,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),(R (R Z5291 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1993 7),Z5980,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2815 126),(R Z6949 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4730 u63 63) u127 127),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1388 u75 75),Z5425,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u107 (R Z2238 u75 75) 107),Z6272,(R u107 (R Z2238 u75 75) 107),(R u107 (R Z2238 u75 75) 107)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7254 u28 28) u75 75),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z733 71),Z5016,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1640,(R (R Z5565 u63 63) u127 127),Z1640,Z1640⟩,⟨(R (R Z2427 u43 43) u63 63),Z6588,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3373,(R Z7588 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3670,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z976,(R Z5152 u84 84),Z976,Z976⟩,⟨Z1871,(R (R Z5767 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2665,Z6830,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z344 7),Z3881,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1187,(R (R (R Z5326 u63 63) u90 90) u127 127),Z1187,Z1187⟩,⟨(R u56 Z2036 56),(R Z6036 u75 75),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R Z2874 u120 120),Z7021,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z626,Z4935,Z626,Z626⟩,⟨(R u85 Z1475 85),(R (R Z5453 u63 63) u127 127),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u107 Z2273 107),Z6328,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3120,Z7328,Z3120,Z3120⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z5053 u63 63) u127 127),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5596,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6708,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3425,Z7629,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3732,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u85 Z1067 85),(R Z5181 u84 84),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨(R Z1919 u69 69),(R (R Z5827 u63 63) u127 127),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u56 (R u52 Z2685 52) 56),Z6865,(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4287 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5353 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2079 u120 120),Z6083,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2939 57),(R Z7097 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z654,Z4960,Z654,Z654⟩,⟨Z1555,(R (R Z5498 u63 63) u127 127),Z1555,Z1555⟩,⟨Z2313,(R Z6410 u28 28),Z2313,Z2313⟩,⟨(R u126 Z3201 126),(R Z7413 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z811,(R (R Z5080 u84 84) u90 90),Z811,Z811⟩,⟨(R u98 Z1752 98),(R (R Z5631 u63 63) u127 127),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2501,Z6739,Z2501,Z2501⟩,⟨Z3471,(R Z7749 u28 28),Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,(R Z7756 u28 28),(R u1 Z4 1)⟩,⟨(R u85 (R u65 Z843 65) 85),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨(R u98 Z1757 98),(R (R Z5642 u63 63) u127 127),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2506,Z6745,Z2506,Z2506⟩⟩,⟨⟨Z270,Z3739,Z270,Z270⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z5188 u84 84),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1924,(R (R Z5837 u63 63) u127 127),Z1924,Z1924⟩,⟨Z2731,Z6877,Z2731,Z2731⟩⟩,⟨⟨(R Z436 u75 75),Z4370,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u121 Z1274 121),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2089 57),(R Z6104 u75 75),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2944 57),(R Z7132 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4966,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1577 u63 63),Z5509,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2323,Z6428,Z2323,Z2323⟩,⟨(R u126 Z3208 126),(R Z7444 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3568,Z7826,(R u65 Z26 65)⟩,⟨Z897,(R Z5111 u84 84),Z897,Z897⟩,⟨Z1797,Z5696,Z1797,Z1797⟩,⟨Z2560,Z6775,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z309 7),Z3795,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1113,Z5254,Z1113,Z1113⟩,⟨Z1966,Z5902,Z1966,Z1966⟩,⟨(R u62 Z2780 62),Z6900,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4667,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1360,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1360,Z1360⟩,⟨(R u98 Z2171 98),(R Z6212 u75 75),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u121 Z2960 121),(R Z7198 u75 75),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z705,(R (R Z4990 u63 63) u127 127),Z705,Z705⟩,⟨Z1614,Z5536,Z1614,Z1614⟩,⟨(R u126 Z2388 126),(R Z6544 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3333,(R Z7512 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3616,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z943,(R Z5136 u84 84),Z943,Z943⟩,⟨(R u98 Z1845 98),Z5739,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2652,Z6803,Z2652,Z2652⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3863,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5302 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2010 71),Z6002,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u56 Z2826 56),Z6970,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u76 (R Z595 u75 75) 76),(R Z4908 u84 84),(R u76 (R Z595 u75 75) 76),(R u76 (R Z595 u75 75) 76)⟩,⟨(R Z1393 u75 75),Z5431,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2253,Z6296,Z2253,Z2253⟩,⟨(R u121 Z3046 121),(R Z7279 u75 75),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z751 71),Z5036,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1650,Z5575,Z1650,Z1650⟩,⟨(R u107 Z2434 107),Z6638,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3382,(R Z7594 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3691,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u52 Z986 52),(R Z5166 u84 84),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1893,Z5775,Z1893,Z1893⟩,⟨(R u56 (R u52 Z2671 52) 56),(R Z6839 u28 28),(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩⟩,⟨⟨(R u71 Z365 71),Z4069,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1196,(R Z5334 u90 90),Z1196,Z1196⟩,⟨(R u56 Z2047 56),Z6052,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 Z2882 56),(R Z7038 u75 75),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z635,(R Z4947 u90 90),Z635,Z635⟩,⟨(R u85 Z1490 85),(R (R Z5463 u63 63) u127 127),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6359,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7359 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z791 76),(R Z5066 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1701 65),Z5604,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2485,Z6722,Z2485,Z2485⟩,⟨Z3443,Z7713,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3505,(R Z7763 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R Z5091 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u98 Z1761 98),(R (R Z5652 u63 63) u127 127),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨(R u57 Z2518 57),(R Z6753 u75 75),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z289,Z3756,Z289,Z289⟩,⟨Z1092,(R Z5197 u90 90),Z1092,Z1092⟩,⟨(R Z1948 u46 46),Z5845,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2744 u21 21),Z6885,(R Z2744 u21 21),(R Z2744 u21 21)⟩⟩,⟨⟨Z460,(R (R Z4467 u63 63) u127 127),Z460,Z460⟩,⟨(R u121 Z1280 121),(R Z5371 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2119 121),Z6127,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2948 57),Z7152,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z680,Z4973,Z680,Z680⟩,⟨Z1581,Z5515,Z1581,Z1581⟩,⟨Z2334,Z6440,Z2334,Z2334⟩,⟨(R u126 Z3303 126),(R Z7449 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3574,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5116 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1814,Z5703,Z1814,Z1814⟩,⟨(R u98 Z2596 98),Z6782,(R u98 Z2596 98),(R u98 Z2596 98)⟩⟩,⟨⟨(R u7 Z316 7),Z3808,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1118,Z5262,Z1118,Z1118⟩,⟨Z1977,Z5942,Z1977,Z1977⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6923,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4690 u63 63) u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1368,(R Z5413 u90 90),Z1368,Z1368⟩,⟨(R u107 Z2217 107),Z6236,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u121 Z2964 121),(R (R Z7217 u28 28) u75 75),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4998,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5544,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2394 126),(R Z6568 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3351,Z7521,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z966 u84 84),(R Z5142 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1851,Z5745,Z1851,Z1851⟩,⟨Z2658,Z6809,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z337 7),Z3873,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R (R Z5312 u63 63) u127 127),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R u71 Z2018 71),Z6016,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u56 Z2832 56),(R Z6996 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z603,(R Z4914 u84 84),Z603,Z603⟩,⟨(R u76 Z1439 76),(R (R Z5442 u63 63) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z6312 u28 28),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨(R u121 Z3059 121),Z7298,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z772,(R (R Z5041 u63 63) u127 127),Z772,Z772⟩,⟨Z1655,Z5582,Z1655,Z1655⟩,⟨Z2454,Z6660,Z2454,Z2454⟩,⟨Z3388,Z7613,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3710,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u85 Z1053 85),(R Z5172 u84 84),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨Z1899,(R (R Z5782 u63 63) u127 127),Z1899,Z1899⟩,⟨(R u56 (R u52 Z2677 52) 56),(R Z6844 u28 28),(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4118 u63 63) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1203,(R Z5341 u90 90),Z1203,Z1203⟩,⟨Z2058,(R Z6064 u28 28),Z2058,Z2058⟩,⟨(R u56 (R u52 Z2891 52) 56),Z7061,(R u56 (R u52 Z2891 52) 56),(R u56 (R u52 Z2891 52) 56)⟩⟩,⟨⟨(R Z646 u69 69),Z4952,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u126 Z1536 126),Z5481,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u76 Z2284 76),Z6376,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u62 Z3181 62),Z7384,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z797 76),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u98 Z1740 98),Z5611,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2489,Z6727,Z2489,Z2489⟩,⟨Z3451,Z7723,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3534,Z7787,(R u1 Z16 1)⟩,⟨Z864,(R Z5097 u84 84),Z864,Z864⟩,⟨Z1765,Z5670,Z1765,Z1765⟩,⟨(R u121 Z2541 121),(R Z6759 u75 75),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z294 u69 69),Z3762,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1101 u21 21) u30 30),(R (R Z5221 u63 63) u127 127),(R (R Z1101 u21 21) u30 30),(R (R Z1101 u21 21) u30 30)⟩,⟨Z1952,(R (R Z5856 u63 63) u127 127),Z1952,Z1952⟩,⟨Z2757,Z6890,Z2757,Z2757⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4511 u63 63) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5381 u63 63) u90 90) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2126 121),(R Z6172 u75 75),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2952 121),Z7163,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z689,Z4979,Z689,Z689⟩,⟨Z1591,(R (R Z5520 u63 63) u127 127),Z1591,Z1591⟩,⟨Z2345,Z6500,Z2345,Z2345⟩,⟨Z3319,Z7470,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z919,(R Z5122 u84 84),Z919,Z919⟩,⟨Z1825,Z5713,Z1825,Z1825⟩,⟨(R u52 Z2614 52),Z6789,(R u52 Z2614 52),(R u52 Z2614 52)⟩⟩,⟨⟨(R u71 Z321 71),Z3830,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),Z5273,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),Z5968,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2803 126),Z6937,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4707 u63 63) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1376,Z5419,Z1376,Z1376⟩,⟨(R u107 Z2232 107),(R Z6256 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z7250 u28 28) u75 75),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z722 7),Z5010,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1637,(R (R Z5550 u63 63) u127 127),Z1637,Z1637⟩,⟨(R Z2423 u43 43),Z6581,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3357,Z7579,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3649,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z971,(R Z5149 u84 84),Z971,Z971⟩,⟨(R u98 Z1859 98),(R (R Z5752 u63 63) u127 127),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R Z2662 u116 116),Z6815,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z341 7),Z3877,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,(R Z5319 u90 90),Z1182,Z1182⟩,⟨(R u71 Z2023 71),Z6030,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2864,Z7016,Z2864,Z2864⟩⟩,⟨⟨Z620,(R (R (R Z4920 u63 63) u84 84) u127 127),Z620,Z620⟩,⟨(R (R Z1469 u21 21) u30 30),Z5449,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R u107 Z2270 107),Z6322,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3103,Z7313,Z3103,Z3103⟩⟩,⟨⟨(R Z780 u12 12),Z5049,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1659,Z5588,Z1659,Z1659⟩,⟨Z2472,Z6680,Z2472,Z2472⟩,⟨Z3420,Z7622,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3725,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u85 Z1060 85),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1911,Z5821,Z1911,Z1911⟩,⟨(R u52 Z2681 52),Z6855,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5348 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2074,Z6076,Z2074,Z2074⟩,⟨(R u57 Z2935 57),Z7073,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z651 u69 69),Z4956,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1547 u90 90),(R (R Z5487 u63 63) u127 127),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2295,Z6400,Z2295,Z2295⟩,⟨(R u126 Z3198 126),Z7400,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z802 76),(R (R Z5076 u84 84) u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u98 Z1746 98),Z5625,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2497,Z6735,Z2497,Z2497⟩,⟨Z3458,(R Z7735 u28 28),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3550,Z7819,(R u65 Z21 65)⟩,⟨Z879,(R Z5102 u84 84),Z879,Z879⟩,⟨(R Z1790 u43 43),Z5691,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2548 121),(R Z6769 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3780,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u85 Z1105 85),Z5241,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u98 Z1957 98),(R (R Z5865 u63 63) u127 127),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2766,Z6895,Z2766,Z2766⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4585 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1352,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1352,Z1352⟩,⟨(R (R Z2157 u34 34) u46 46),(R Z6192 u75 75),(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,⟨(R u121 Z2956 121),(R Z7181 u75 75),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z701,Z4984,Z701,Z701⟩,⟨(R Z1603 u127 127),Z5527,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u126 Z2380 126),Z6524,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3324,Z7496,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3611,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z935,(R Z5131 u84 84),Z935,Z935⟩,⟨(R u52 Z1835 52),Z5734,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2626,Z6797,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z329 71),Z3854,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),Z5294,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1995 7),Z5988,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2816 126),Z6955,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4904 u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1389,Z5426,Z1389,Z1389⟩,⟨(R u107 (R Z2239 u75 75) 107),Z6276,(R u107 (R Z2239 u75 75) 107),(R u107 (R Z2239 u75 75) 107)⟩,⟨Z3018,(R Z7258 u75 75),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z739 71),Z5019,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1642,Z5566,Z1642,Z1642⟩,⟨(R u107 Z2428 107),Z6592,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3375,(R Z7590 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3675,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u52 Z977 52),(R Z5153 u84 84),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1876,Z5768,Z1876,Z1876⟩,⟨(R u56 (R u52 Z2667 52) 56),Z6832,(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩⟩,⟨⟨(R u71 Z361 71),(R Z3903 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u56 Z1189 56),(R Z5327 u90 90),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u56 Z2038 56),Z6039,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R Z2875 u120 120) u127 127),Z7023,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z628,(R Z4937 u90 90),Z628,Z628⟩,⟨Z1476,Z5456,Z1476,Z1476⟩,⟨(R u107 Z2274 107),Z6332,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3121 u116 116),Z7346,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z5056 u63 63) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5597 u63 63) u127 127),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6713,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3427,(R Z7692 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z247,Z3733,Z247,Z247⟩,⟨(R u85 (R Z1070 u69 69) 85),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨(R Z1920 u69 69),Z5830,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u52 Z2686 52),Z6866,(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4310 u63 63) u90 90) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,(R Z5355 u90 90),Z1235,Z1235⟩,⟨(R Z2080 u120 120),Z6084,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2940 57),Z7100,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z657,Z4961,Z657,Z657⟩,⟨Z1556,Z5499,Z1556,Z1556⟩,⟨(R Z2316 u46 46),(R Z6411 u28 28),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u126 Z3202 126),Z7416,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5081 u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 Z1753 98),Z5636,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2502,Z6741,Z2502,Z2502⟩,⟨Z3472,(R Z7750 u28 28),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3498,(R Z7759 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R Z5088 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u98 Z1758 98),Z5645,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2507,(R Z6748 u75 75),Z2507,Z2507⟩⟩,⟨⟨Z272,Z3750,Z272,Z272⟩,⟨Z1076,(R (R (R Z5189 u63 63) u84 84) u127 127),Z1076,Z1076⟩,⟨Z1928,Z5839,Z1928,Z1928⟩,⟨Z2740,Z6878,Z2740,Z2740⟩⟩,⟨⟨Z440,Z4382,Z440,Z440⟩,⟨(R u121 Z1276 121),(R Z5366 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6108,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z2945 57),(R Z7133 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4968,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1578 u63 63),Z5510,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2325,Z6431,Z2325,Z2325⟩,⟨(R u126 Z3209 126),(R Z7446 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3569,Z7827,(R u65 Z27 65)⟩,⟨Z909,(R Z5113 u84 84),Z909,Z909⟩,⟨(R u107 Z1799 107),(R (R Z5697 u63 63) u127 127),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u52 Z2573 52),Z6778,(R u52 Z2573 52),(R u52 Z2573 52)⟩⟩,⟨⟨(R u7 Z312 7),Z3801,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1114,(R (R Z5257 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u98 Z1968 98),Z5910,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u62 Z2781 62),(R Z6908 u75 75),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R (R Z4669 u63 63) u127 127),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R Z1363 u28 28),(R Z5406 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u98 Z2177 98),(R Z6216 u75 75),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u121 Z2961 121),(R Z7204 u75 75),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4992,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5540,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2390 126),(R Z6548 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3335,Z7513,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z958,(R (R (R Z5137 u63 63) u84 84) u127 127),Z958,Z958⟩,⟨(R u98 Z1846 98),Z5741,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2655,Z6805,Z2655,Z2655⟩⟩,⟨⟨Z334,Z3864,Z334,Z334⟩,⟨(R u71 Z1165 71),(R (R Z5306 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2012 71),Z6004,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u56 Z2828 56),Z6988,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u76 (R Z596 u75 75) 76),(R Z4909 u84 84),(R u76 (R Z596 u75 75) 76),(R u76 (R Z596 u75 75) 76)⟩,⟨(R u76 Z1426 76),Z5432,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2254,Z6300,Z2254,Z2254⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7283 u75 75),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z754 u75 75),Z5037,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1651,(R (R Z5576 u63 63) u127 127),Z1651,Z1651⟩,⟨(R u107 Z2438 107),Z6644,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3384,(R Z7596 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3696,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u52 Z989 52),(R Z5167 u84 84),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1894,Z5777,Z1894,Z1894⟩,⟨(R u56 (R u52 Z2672 52) 56),(R Z6841 u28 28),(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩⟩,⟨⟨(R u71 Z366 71),Z4074,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u56 Z1197 56),(R Z5338 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2048,Z6059,Z2048,Z2048⟩,⟨(R u56 (R u52 Z2884 52) 56),(R Z7046 u75 75),(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩⟩,⟨⟨Z638,(R Z4948 u90 90),Z638,Z638⟩,⟨Z1496,Z5466,Z1496,Z1496⟩,⟨Z2280,Z6360,Z2280,Z2280⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7363,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z794,(R Z5067 u84 84),Z794,Z794⟩,⟨(R u65 Z1703 65),Z5606,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2486,Z6724,Z2486,Z2486⟩,⟨Z3445,Z7714,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3528,Z7777,(R u1 Z13 1)⟩,⟨(R u65 Z853 65),(R Z5092 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u98 Z1762 98),Z5658,(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨(R u57 Z2524 57),(R (R Z6754 u28 28) u75 75),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z290,Z3757,Z290,Z290⟩,⟨Z1095,(R Z5204 u90 90),Z1095,Z1095⟩,⟨(R (R Z1949 u34 34) u46 46),(R (R Z5849 u63 63) u127 127),(R (R Z1949 u34 34) u46 46),(R (R Z1949 u34 34) u46 46)⟩,⟨Z2746,Z6886,Z2746,Z2746⟩⟩,⟨⟨(R Z461 u12 12),Z4474,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1282 u90 90),(R (R (R Z5372 u63 63) u90 90) u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6136,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2949 121),Z7153,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z681,Z4975,Z681,Z681⟩,⟨Z1582,Z5516,Z1582,Z1582⟩,⟨Z2336,Z6448,Z2336,Z2336⟩,⟨(R u126 Z3306 126),(R Z7450 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3579,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z915 u90 90),(R Z5117 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1818,(R (R Z5704 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u98 Z2605 98),(R Z6783 u28 28),(R u98 Z2605 98),(R u98 Z2605 98)⟩⟩,⟨⟨(R u7 Z317 7),Z3823,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1121,Z5264,Z1121,Z1121⟩,⟨(R u7 Z1981 7),Z5956,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2789 62),Z6925,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4691 u63 63) u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1369,(R (R (R Z5414 u63 63) u90 90) u127 127),Z1369,Z1369⟩,⟨(R u107 Z2220 107),Z6240,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7218 u75 75),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z716 7),Z5000,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1633,Z5545,Z1633,Z1633⟩,⟨Z2401,Z6573,Z2401,Z2401⟩,⟨Z3352,Z7535,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3644,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z967 u84 84),(R Z5144 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1853,(R (R Z5746 u63 63) u127 127),Z1853,Z1853⟩,⟨Z2659,Z6811,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z338 7),Z3874,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R Z5315 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2019 71),Z6020,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2837,(R Z6997 u28 28),Z2837,Z2837⟩⟩,⟨⟨Z606,(R Z4915 u84 84),Z606,Z606⟩,⟨(R (R Z1442 u84 84) u90 90),Z5443,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2267 u12 12) u43 43),Z6315,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7300,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z774,Z5043,Z774,Z774⟩,⟨Z1656,(R (R Z5583 u63 63) u127 127),Z1656,Z1656⟩,⟨Z2459,Z6664,Z2459,Z2459⟩,⟨Z3390,Z7614,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3712,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u85 Z1054 85),(R Z5173 u84 84),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨Z1900,(R (R Z5785 u63 63) u127 127),Z1900,Z1900⟩,⟨(R u56 (R u52 Z2678 52) 56),(R Z6845 u28 28),(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4146 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1222,(R Z5344 u90 90),Z1222,Z1222⟩,⟨Z2061,Z6067,Z2061,Z2061⟩,⟨(R u56 Z2894 56),Z7063,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R Z647 u69 69),Z4953,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u126 Z1541 126),Z5483,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u76 Z2286 76),Z6380,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7392,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z798,(R (R Z5073 u84 84) u90 90),Z798,Z798⟩,⟨(R u98 Z1741 98),Z5613,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2490,(R Z6731 u75 75),Z2490,Z2490⟩,⟨Z3454,Z7727,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3545,Z7790,(R u1 Z17 1)⟩,⟨Z869,(R Z5098 u84 84),Z869,Z869⟩,⟨(R Z1787 u43 43),(R (R Z5671 u63 63) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2542 121),(R Z6760 u75 75),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z295 u69 69),Z3763,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1102 u30 30),Z5233,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1954,Z5858,Z1954,Z1954⟩,⟨(R u85 Z2758 85),(R Z6891 u28 28),(R u85 Z2758 85),(R u85 Z2758 85)⟩⟩,⟨⟨Z473,Z4558,Z473,Z473⟩,⟨(R Z1312 u28 28),(R Z5390 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 Z2128 121),(R Z6176 u75 75),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2953 121),Z7169,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z692,Z4980,Z692,Z692⟩,⟨Z1600,Z5522,Z1600,Z1600⟩,⟨Z2346,Z6508,Z2346,Z2346⟩,⟨Z3321,Z7490,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3596,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z922,(R Z5125 u84 84),Z922,Z922⟩,⟨(R u52 Z1826 52),Z5715,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 Z2619 52),Z6793,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u71 Z322 71),Z3833,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),Z5275,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),Z5972,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2806 126),Z6939,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4717 u63 63) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1378,Z5421,Z1378,Z1378⟩,⟨(R u107 Z2236 107),Z6260,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7252 u28 28) u75 75),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5011 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1638,Z5559,Z1638,Z1638⟩,⟨(R Z2425 u63 63),Z6584,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3359,Z7581,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3651,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z973,(R Z5150 u84 84),Z973,Z973⟩,⟨Z1862,Z5762,Z1862,Z1862⟩,⟨(R Z2663 u116 116),Z6817,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),Z3878,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1183,(R Z5320 u90 90),Z1183,Z1183⟩,⟨Z2024,Z6031,Z2024,Z2024⟩,⟨(R (R Z2872 u120 120) u127 127),Z7017,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z621,(R Z4921 u90 90),Z621,Z621⟩,⟨(R Z1470 u30 30),Z5450,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 Z2271 107),Z6323,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3118 u116 116),(R Z7322 u28 28),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z782,(R (R Z5050 u63 63) u127 127),Z782,Z782⟩,⟨(R u1 Z1672 1),Z5591,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6688,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3422,Z7626,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3727,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u85 Z1062 85),(R Z5178 u84 84),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1914,(R (R Z5822 u63 63) u127 127),Z1914,Z1914⟩,⟨(R u56 (R u52 Z2683 52) 56),Z6863,(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩⟩,⟨⟨(R u1 Z392 1),Z4214,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1232 u120 120),(R Z5350 u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2077 u120 120),Z6080,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2936 57),Z7075,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z652,Z4958,Z652,Z652⟩,⟨Z1553,Z5492,Z1553,Z1553⟩,⟨Z2308,Z6408,Z2308,Z2308⟩,⟨(R u126 Z3199 126),Z7404,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z5077 u84 84) u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u98 Z1749 98),Z5626,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2498,Z6737,Z2498,Z2498⟩,⟨Z3469,(R Z7736 u28 28),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,Z7822,(R u65 Z22 65)⟩,⟨Z882,(R Z5104 u84 84),Z882,Z882⟩,⟨(R Z1791 u43 43),(R (R Z5692 u63 63) u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2550 121),Z6770,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3782,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u85 Z1107 85),Z5245,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u98 Z1961 98),(R (R Z5868 u63 63) u127 127),(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨Z2772,Z6896,Z2772,Z2772⟩⟩,⟨⟨Z484,(R (R Z4586 u63 63) u127 127),Z484,Z484⟩,⟨Z1353,(R Z5397 u90 90),Z1353,Z1353⟩,⟨(R Z2159 u46 46),(R (R Z6196 u28 28) u75 75),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2957 121),(R Z7184 u75 75),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z702,Z4985,Z702,Z702⟩,⟨(R Z1604 u127 127),Z5530,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2382 126),Z6532,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3326,Z7497,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z938,(R Z5132 u84 84),Z938,Z938⟩,⟨Z1836,Z5736,Z1836,Z1836⟩,⟨Z2631,Z6799,Z2631,Z2631⟩⟩,⟨⟨(R u71 Z330 71),Z3859,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),(R (R Z5297 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1996 7),(R Z5990 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2818 126),Z6960,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4905 u84 84) u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1390 u75 75),Z5427,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u107 (R Z2240 u75 75) 107),Z6280,(R u107 (R Z2240 u75 75) 107),(R u107 (R Z2240 u75 75) 107)⟩,⟨(R u57 Z3020 57),(R Z7261 u75 75),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5020 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1643,Z5570,Z1643,Z1643⟩,⟨Z2429,Z6600,Z2429,Z2429⟩,⟨Z3376,(R Z7591 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3677,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u52 Z980 52),(R Z5155 u84 84),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1877,Z5769,Z1877,Z1877⟩,⟨(R u52 Z2668 52),Z6834,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 Z362 71),Z3931,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u56 Z1191 56),(R Z5328 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2041,Z6040,Z2041,Z2041⟩,⟨(R (R Z2876 u120 120) u127 127),Z7031,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z629,(R Z4938 u90 90),Z629,Z629⟩,⟨(R u85 Z1484 85),Z5457,(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6340,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3124,Z7349,Z3124,Z3124⟩⟩,⟨⟨Z787,(R (R Z5057 u84 84) u90 90),Z787,Z787⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5598,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2481,Z6718,Z2481,Z2481⟩,⟨Z3428,(R Z7694 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z267,Z3735,Z267,Z267⟩,⟨(R u85 (R Z1072 u69 69) 85),(R Z5183 u84 84),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R Z1921 u69 69),(R (R Z5831 u63 63) u127 127),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u52 Z2690 52),Z6869,(R u52 Z2690 52),(R u52 Z2690 52)⟩⟩,⟨⟨(R u65 Z422 65),Z4319,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),(R Z5356 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2081 u120 120),Z6092,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2941 57),Z7121,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z663,Z4962,Z663,Z663⟩,⟨Z1558,(R (R Z5502 u63 63) u127 127),Z1558,Z1558⟩,⟨(R Z2318 u46 46),(R Z6412 u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 Z3203 126),(R Z7434 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5082 u84 84) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u98 Z1754 98),(R (R Z5637 u63 63) u127 127),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2503,Z6742,Z2503,Z2503⟩,⟨Z3473,(R Z7751 u28 28),Z3473,Z3473⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3501,(R Z7760 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R Z5089 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u98 Z1759 98),(R (R Z5646 u63 63) u127 127),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨(R u57 Z2509 57),(R Z6750 u75 75),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z287,Z3753,Z287,Z287⟩,⟨Z1088,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1088,Z1088⟩,⟨Z1934,Z5841,Z1934,Z1934⟩,⟨(R Z2741 u21 21),Z6880,(R Z2741 u21 21),(R Z2741 u21 21)⟩⟩,⟨⟨Z457,Z4422,Z457,Z457⟩,⟨(R u121 Z1277 121),(R Z5367 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2115 121),Z6112,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2946 57),Z7138,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4969,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1579 u63 63),Z5511,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2330,Z6432,Z2330,Z2330⟩,⟨(R u126 Z3210 126),(R Z7447 u28 28),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3570,Z7829,(R u65 Z31 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5114 u63 63) u84 84) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u107 Z1805 107),Z5700,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2585 u34 34),Z6779,(R Z2585 u34 34),(R Z2585 u34 34)⟩⟩,⟨⟨(R u7 Z314 7),Z3805,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1115,Z5258,Z1115,Z1115⟩,⟨(R u98 Z1969 98),Z5926,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6913 u75 75),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R (R Z4670 u63 63) u127 127),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R Z1364 u28 28),(R (R (R Z5407 u63 63) u90 90) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u98 Z2180 98),(R Z6224 u75 75),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u121 Z2962 121),(R Z7208 u75 75),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4995,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5541 u63 63) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2391 126),(R Z6552 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3339,Z7515,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z961,(R Z5138 u84 84),Z961,Z961⟩,⟨(R u98 Z1848 98),(R (R Z5742 u63 63) u127 127),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2656,Z6807,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z335 7),Z3866,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u85 (R u71 Z1167 71) 85),Z5308,(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u71 Z2013 71),Z6008,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u56 Z2829 56),(R Z6992 u28 28),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u76 (R Z597 u75 75) 76),(R Z4910 u84 84),(R u76 (R Z597 u75 75) 76),(R u76 (R Z597 u75 75) 76)⟩,⟨Z1427,Z5433,Z1427,Z1427⟩,⟨Z2256,Z6308,Z2256,Z2256⟩,⟨(R u121 Z3048 121),(R Z7287 u75 75),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z758,Z5038,Z758,Z758⟩,⟨Z1653,Z5577,Z1653,Z1653⟩,⟨(R u107 Z2440 107),Z6652,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3385,Z7601,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z164,Z3707,Z164,Z164⟩,⟨(R u85 Z1050 85),(R Z5170 u84 84),(R u85 Z1050 85),(R u85 Z1050 85)⟩,⟨Z1897,(R (R Z5778 u63 63) u127 127),Z1897,Z1897⟩,⟨(R u56 (R u52 Z2673 52) 56),(R Z6842 u28 28),(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩⟩,⟨⟨(R u71 Z367 71),Z4082,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1199,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1199,Z1199⟩,⟨(R u56 Z2049 56),Z6060,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u56 (R u52 Z2885 52) 56),(R Z7049 u75 75),(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩⟩,⟨⟨Z641,(R Z4950 u90 90),Z641,Z641⟩,⟨(R u126 Z1530 126),Z5471,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u76 Z2281 76),(R Z6364 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7366,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z795 76),(R Z5069 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1704 65),(R (R Z5607 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2487,Z6725,Z2487,Z2487⟩,⟨Z3446,Z7715,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3530,Z7778,(R u1 Z14 1)⟩,⟨(R u85 (R u65 Z854 65) 85),(R Z5095 u84 84),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨(R u98 Z1763 98),Z5661,(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨(R u121 Z2535 121),(R Z6755 u75 75),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z291,Z3759,Z291,Z291⟩,⟨(R (R Z1098 u21 21) u30 30),(R Z5206 u90 90),(R (R Z1098 u21 21) u30 30),(R (R Z1098 u21 21) u30 30)⟩,⟨(R (R Z1950 u34 34) u46 46),(R (R Z5852 u63 63) u127 127),(R (R Z1950 u34 34) u46 46),(R (R Z1950 u34 34) u46 46)⟩,⟨(R u85 Z2749 85),Z6887,(R u85 Z2749 85),(R u85 Z2749 85)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4509 u63 63) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1296,(R Z5375 u90 90),Z1296,Z1296⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6148,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2950 121),Z7154,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z683,Z4977,Z683,Z683⟩,⟨Z1584,Z5517,Z1584,Z1584⟩,⟨Z2342,(R Z6495 u28 28),Z2342,Z2342⟩,⟨(R (R Z3315 u120 120) u127 127),Z7454,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨Z35,Z3589,Z35,Z35⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5119 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1823,(R (R Z5707 u63 63) u127 127),Z1823,Z1823⟩,⟨(R Z2608 u116 116),Z6786,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),Z3827,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1128,Z5266,Z1128,Z1128⟩,⟨(R u7 Z1984 7),Z5960,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2790 62),Z6928,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u76 Z585 76),Z4702,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1372,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1372,Z1372⟩,⟨(R u107 Z2223 107),Z6244,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7241 u75 75),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5001 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1634,Z5546,Z1634,Z1634⟩,⟨Z2403,Z6576,Z2403,Z2403⟩,⟨Z3353,Z7557,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3645,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z968 u84 84),(R Z5146 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u98 Z1855 98),Z5748,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R Z2660 u116 116),Z6813,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z339 7),Z3875,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),(R Z5316 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2021 71),Z6028,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2838,(R Z6998 u28 28),Z2838,Z2838⟩⟩,⟨⟨Z609,(R Z4916 u84 84),Z609,Z609⟩,⟨Z1447,Z5444,Z1447,Z1447⟩,⟨(R Z2268 u12 12),Z6316,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3071,Z7303,Z3071,Z3071⟩⟩,⟨⟨Z778,Z5045,Z778,Z778⟩,⟨Z1657,(R (R Z5586 u63 63) u127 127),Z1657,Z1657⟩,⟨Z2461,Z6672,Z2461,Z2461⟩,⟨Z3412,Z7615,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3713,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u85 Z1056 85),(R Z5174 u84 84),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨Z1902,(R (R Z5788 u63 63) u127 127),Z1902,Z1902⟩,⟨(R u56 (R u52 Z2679 52) 56),Z6849,(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩⟩,⟨⟨Z386,(R Z4162 u84 84),Z386,Z386⟩,⟨(R Z1229 u84 84),(R Z5345 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2067,Z6068,Z2067,Z2067⟩,⟨(R u56 (R u52 Z2897 52) 56),Z7064,(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩⟩,⟨⟨(R Z649 u69 69),Z4954,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u126 Z1542 126),Z5484,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u76 Z2287 76),Z6384,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3195 126),Z7394,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z799,(R (R Z5074 u84 84) u90 90),Z799,Z799⟩,⟨(R u98 Z1743 98),Z5615,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2491,Z6732,Z2491,Z2491⟩,⟨Z3455,Z7729,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,Z7791,(R u1 Z18 1)⟩,⟨Z875,(R Z5100 u84 84),Z875,Z875⟩,⟨Z1788,Z5680,Z1788,Z1788⟩,⟨(R u121 Z2544 121),Z6765,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R Z296 u69 69),Z3764,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1103 85),(R (R Z5234 u63 63) u127 127),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u98 Z1955 98),(R (R Z5859 u63 63) u127 127),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u85 Z2761 85),Z6892,(R u85 Z2761 85),(R u85 Z2761 85)⟩⟩,⟨⟨(R u76 Z477 76),Z4562,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5393 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2136,(R Z6180 u75 75),Z2136,Z2136⟩,⟨(R u121 Z2954 121),(R (R Z7178 u28 28) u75 75),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z693,Z4981,Z693,Z693⟩,⟨(R Z1601 u127 127),Z5525,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2347,Z6512,Z2347,Z2347⟩,⟨Z3322,(R Z7491 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3609,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z924,(R (R (R Z5126 u63 63) u84 84) u127 127),Z924,Z924⟩,⟨Z1827,(R (R Z5716 u63 63) u127 127),Z1827,Z1827⟩,⟨(R u52 Z2620 52),Z6795,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u71 Z327 71),Z3835,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),(R (R Z5276 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),Z5976,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2807 126),Z6942,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z4718 u63 63) u127 127),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1385,Z5424,Z1385,Z1385⟩,⟨(R u107 (R Z2237 u75 75) 107),Z6268,(R u107 (R Z2237 u75 75) 107),(R u107 (R Z2237 u75 75) 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7253 u28 28) u75 75),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z725 7),Z5015,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1639,Z5564,Z1639,Z1639⟩,⟨(R (R Z2426 u43 43) u63 63),Z6585,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3372,Z7584,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3663,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u52 Z974 52),(R Z5151 u84 84),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R Z1869 u116 116),Z5764,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2664 u116 116),(R Z6829 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z343 7),Z3879,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1184,(R Z5323 u90 90),Z1184,Z1184⟩,⟨Z2030,Z6032,Z2030,Z2030⟩,⟨(R (R Z2873 u120 120) u127 127),Z7018,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z625,Z4931,Z625,Z625⟩,⟨(R (R Z1472 u21 21) u30 30),Z5452,(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6324,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R Z3119 u116 116),Z7325,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z783 u12 12),Z5052,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5592,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6700,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3424,Z7627,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3729,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u85 Z1064 85),(R Z5179 u84 84),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1918,Z5826,Z1918,Z1918⟩,⟨(R u56 (R u52 Z2684 52) 56),Z6864,(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4274 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5351 u63 63) u90 90) u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2078,Z6081,Z2078,Z2078⟩,⟨(R u57 Z2938 57),Z7078,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z653,Z4959,Z653,Z653⟩,⟨Z1554,(R (R Z5493 u63 63) u127 127),Z1554,Z1554⟩,⟨Z2310,(R Z6409 u28 28),Z2310,Z2310⟩,⟨(R u126 Z3200 126),Z7412,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z808,(R (R Z5078 u84 84) u90 90),Z808,Z808⟩,⟨(R u98 Z1750 98),Z5630,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2500,(R Z6738 u28 28),Z2500,Z2500⟩,⟨Z3470,(R Z7737 u28 28),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,Z7823,(R u65 Z23 65)⟩,⟨Z885,(R Z5105 u84 84),Z885,Z885⟩,⟨(R u107 Z1793 107),Z5693,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 Z2551 121),Z6772,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3783,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u85 Z1108 85),(R (R Z5246 u63 63) u127 127),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u98 Z1962 98),(R (R Z5871 u63 63) u127 127),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6897,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4646 u63 63) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1358,(R Z5398 u90 90),Z1358,Z1358⟩,⟨(R (R Z2161 u34 34) u46 46),(R Z6200 u75 75),(R (R Z2161 u34 34) u46 46),(R (R Z2161 u34 34) u46 46)⟩,⟨(R u121 Z2958 121),(R Z7195 u75 75),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z703,Z4987,Z703,Z703⟩,⟨(R Z1605 u127 127),(R (R Z5531 u63 63) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 Z2384 126),(R Z6535 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3328,Z7498,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z940,(R Z5133 u84 84),Z940,Z940⟩,⟨(R u52 Z1837 52),(R (R Z5737 u63 63) u127 127),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2632,Z6801,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z331 71),Z3860,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u85 (R u71 Z1158 71) 85),Z5299,(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R u7 Z1997 7),(R Z5992 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2821 u120 120),(R Z6961 u28 28),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u76 (R Z593 u75 75) 76),(R Z4906 u84 84),(R u76 (R Z593 u75 75) 76),(R u76 (R Z593 u75 75) 76)⟩,⟨(R Z1391 u75 75),Z5429,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u107 (R Z2241 u75 75) 107),Z6284,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨(R u57 Z3022 57),(R Z7273 u75 75),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z745 71),Z5034,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1644,(R (R Z5571 u63 63) u127 127),Z1644,Z1644⟩,⟨Z2431,Z6632,Z2431,Z2431⟩,⟨Z3378,(R Z7592 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3689,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,(R (R (R Z5156 u63 63) u84 84) u127 127),Z982,Z982⟩,⟨Z1879,Z5772,Z1879,Z1879⟩,⟨(R u52 Z2669 52),Z6835,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u71 Z363 71),Z3947,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1193,(R Z5330 u90 90),Z1193,Z1193⟩,⟨(R u56 Z2042 56),Z6044,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z2877 u127 127),Z7033,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z631,(R Z4940 u90 90),Z631,Z631⟩,⟨Z1485,Z5459,Z1485,Z1485⟩,⟨(R u107 Z2276 107),Z6348,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7353 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z788,(R Z5060 u84 84),Z788,Z788⟩,⟨(R u65 Z1698 65),Z5602,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2482,Z6720,Z2482,Z2482⟩,⟨Z3430,Z7698,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z268,Z3737,Z268,Z268⟩,⟨(R u85 (R Z1073 u69 69) 85),(R Z5185 u84 84),(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨(R Z1922 u69 69),Z5833,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2719,Z6870,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z430 65),Z4330,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R Z5358 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2082 u120 120),Z6099,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2942 57),Z7124,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z673 u30 30),Z4964,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1564,(R (R Z5505 u63 63) u127 127),Z1564,Z1564⟩,⟨(R Z2319 u46 46),Z6416,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u126 Z3206 126),Z7437,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5083 u84 84) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u98 Z1755 98),Z5639,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2504,Z6743,Z2504,Z2504⟩,⟨Z3475,(R Z7753 u28 28),Z3475,Z3475⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39384 ok39384)
