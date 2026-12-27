import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s35014 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244399) (lf 90117) (lf 90117)) (node (lf 56628540203047) (lf 109962706092076) (lf 56628540203047) (lf 56628540203047)) (node (lf 99739700883462732043010058) (lf 134702523875376) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500509225) (lf 7453250300183650320406) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 900799099506311300) (lf 109960491499560) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719399) (lf 139651667968076) (lf 3288719399) (lf 3288719399)) (node (lf 53331750395977) (lf 666607518621007880) (lf 53331750395977) (lf 53331750395977)) (node (lf 1108019663920054450) (lf 7674737337554715590692) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1204243) (lf 139647037456448) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 1117015860944044096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2040009) (lf 7674701293364533772296) (lf 2040009) (lf 2040009)) (node (lf 17249067233) (lf 999907981276201030) (lf 17249067233) (lf 17249067233))) (node (node (lf 981886983952621706) (lf 1116976278525181976) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 13624729795) (lf 1103492968776024076) (lf 13624729795) (lf 13624729795)) (node (lf 140202699612319) (lf 855760901994168332) (lf 140202699612319) (lf 140202699612319)) (lf 3326257))) (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (node (lf 26940786663433) (lf 918828887084367916) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928551710789) (lf 1103489673596534846) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826438291535) (lf 7453367393773962166294) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112709673787525) (lf 12483387450) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819226791) (lf 126459138850916) (lf 12819226791) (lf 12819226791)) (node (lf 15101206729) (lf 7010456377123196321800) (lf 15101206729) (lf 15101206729)) (node (lf 2040055) (lf 101166210678822) (lf 2040055) (lf 2040055))) (node (node (lf 117108257235077) (lf 1026943869403299936) (lf 117108257235077) (lf 117108257235077)) (node (lf 11585104749883086422042) (lf 9371954905720602493000) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825608357357961290) (lf 909801898499457032) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260681) (lf 7674737355146901635140) (lf 3260681) (lf 3260681))) (node (node (lf 6375596055) (lf 1116987273641295912) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182403) (lf 134700107366420) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859683) (lf 6125012668180596998164) (lf 1859683) (lf 1859683)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 83571943735320) (lf 2483134469) (lf 2483134469)) (node (lf 12550791339) (lf 126456051843126) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301381) (lf 1103512763877933126) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718439) (lf 6493992588950267789338) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187975) (lf 15033524320) (lf 1187975) (lf 1187975)) (node (lf 3691405331) (lf 7822320307239519846454) (lf 3691405331) (lf 3691405331)) (node (lf 12544308438262509879364) (lf 6494001586253917896712) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1040507) (lf 855777394668585002) (lf 1040507) (lf 1040507))) (node (node (lf 10671562903) (lf 83567179005976) (lf 10671562903) (lf 10671562903)) (node (lf 35738356244535) (lf 9150621013826612281444) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321755) (lf 8191020978444014092300) (lf 6510321755) (lf 6510321755)) (node (lf 3277079) (lf 1071965570348154950) (lf 3277079) (lf 3277079))) (node (node (lf 10625756967207314849808) (lf 1144014369366392872) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 98531217785703672605851654) (lf 1103489671180615706) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 125909316706469) (lf 855785094202769428) (lf 125909316706469) (lf 125909316706469)) (lf 3490125))) (node (node (node (lf 188423) (lf 1008889888475185176) (lf 188423) (lf 188423)) (node (lf 103915728511147) (lf 15301640256) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449731147) (lf 7231754255613330292744) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 7305658340891777351716) (lf 974931) (lf 974931))) (node (node (lf 139277) (lf 1144014370239397942) (lf 139277) (lf 139277)) (node (lf 105015777091763) (lf 9371864826031473524794) (lf 105015777091763) (lf 105015777091763)) (node (lf 1630359) (lf 828759097586614280) (lf 1630359) (lf 1630359)) (node (lf 14093884496544902529086) (lf 8781541988576371720240) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10268893321) (lf 109961363914776) (lf 10268893321) (lf 10268893321)) (node (lf 860289795624386718) (lf 1103503963624030216) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 69825498701915) (lf 7305649320498383061004) (lf 69825498701915) (lf 69825498701915)) (lf 3227943)) (node (node (lf 55528357437477) (lf 1008918473160097832) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729796874309) (lf 1103475378334548006) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407143297191) (lf 828747003898052630) (lf 131407143297191) (lf 131407143297191)) (lf 3211615)))) (node (node (node (node (lf 155659) (lf 3482023) (lf 155659) (lf 155659)) (node (lf 88859811120685952419553286) (lf 123156845821996) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 120410416455883) (lf 1103496269726875696) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040878251) (lf 7453277321781414592534) (lf 16040878251) (lf 16040878251))) (node (node (lf 106507) (lf 126453166161960) (lf 106507) (lf 106507)) (node (lf 4228243499) (lf 126458065109076) (lf 4228243499) (lf 4228243499)) (node (lf 12396644407632502292496) (lf 828744803935240200) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 958549) (lf 8781587017975575740452) (lf 958549) (lf 958549))) (node (node (lf 10403094675) (lf 981894679258415176) (lf 10403094675) (lf 10403094675)) (node (lf 136901614297241) (lf 1117019159478976576) (lf 136901614297241) (lf 136901614297241)) (node (lf 16711950549) (lf 7453367386077380771848) (lf 16711950549) (lf 16711950549)) (node (lf 3195139) (lf 114361558171728) (lf 3195139) (lf 3195139))) (node (node (lf 1812111373) (lf 8043681219631762702360) (lf 1812111373) (lf 1812111373)) (node (lf 15235375299) (lf 1103512759985618956) (lf 15235375299) (lf 15235375299)) (node (lf 1843297) (lf 7674737324360576057356) (lf 1843297) (lf 1843297)) (lf 3359035))) (node (node (node (lf 1204363) (lf 3506557) (lf 1204363) (lf 1204363)) (node (lf 57727649128485) (lf 1144008871808335916) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928820162573) (lf 134702925938750) (lf 59928820162573) (lf 59928820162573)) (node (lf 1648386740299874350) (lf 7453376400973216923670) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 918813498284261508) (lf 13422878792) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1450033) (lf 139654620758136) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 7674539163777948139528) (lf 1728595) (lf 1728595)) (node (lf 17114783927) (lf 882796793409601574) (lf 17114783927) (lf 17114783927))) (node (node (lf 954846693886673028) (lf 1035953267681312868) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015911276715) (lf 9371981927318366765128) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610379350219) (lf 5534689831825006821388) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195149) (lf 909834883848290372) (lf 3195149) (lf 3195149))) (node (node (lf 14966579355) (lf 13422362664) (lf 14966579355) (lf 14966579355)) (node (lf 125908377247941) (lf 1103473178237517846) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789635) (lf 7231817312605183361044) (lf 15369789635) (lf 15369789635)) (lf 3227975))) (node (node (node (lf 9463472261) (lf 774702708119928856) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 112162668904506) (lf 26941055131685) (lf 26941055131685)) (node (lf 990906280989769924) (lf 134704133898320) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140203773452495) (lf 7305676349792728727578) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1302667) (lf 15435874315) (lf 1302667) (lf 1302667)) (node (lf 12282388643) (lf 9371954895824997842998) (lf 12282388643) (lf 12282388643)) (node (lf 14295916741) (lf 7305658325498614562824) (lf 14295916741) (lf 14295916741)) (node (lf 893021) (lf 8781541985277836836906) (lf 893021) (lf 893021))) (node (node (lf 12282159251) (lf 1035911484024356888) (lf 12282159251) (lf 12282159251)) (node (lf 69823216705591) (lf 1103464381204840456) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321749) (lf 7305586270103599759372) (lf 6510321749) (lf 6510321749)) (lf 3244315)) (node (node (lf 2886000675) (lf 123151745286184) (lf 2886000675) (lf 2886000675)) (node (lf 127007486189767) (lf 1103473179177041956) (lf 127007486189767) (lf 127007486189767)) (node (lf 134155788124324) (lf 7305793440084505690132) (lf 134155788124324) (lf 134155788124324)) (lf 3260753))) (node (node (node (lf 1237127) (lf 1143997877296545816) (lf 1237127) (lf 1237127)) (node (lf 103915460059277) (lf 112163608428616) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448523) (lf 8190984947447971807240) (lf 14027448523) (lf 14027448523)) (node (lf 811059) (lf 6494019616045590200356) (lf 811059) (lf 811059))) (node (node (lf 3288473609) (lf 1026922976333217803) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091735) (lf 9150620990736868098106) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577716423) (lf 7674638242969750470664) (lf 16577716423) (lf 16577716423)) (node (lf 141304358887647) (lf 891817192172601406) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12416393365) (lf 123155503644696) (lf 12416393365) (lf 12416393365)) (node (lf 1144019320927797406) (lf 1103463281961631756) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 12913153249393756454942) (lf 7010510422517748121612) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3457321)) (node (node (lf 125905692565637) (lf 1026937269984591912) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455614661) (lf 1103490771497566246) (lf 114912455614661) (lf 114912455614661)) (node (lf 1108012517094375590) (lf 8781343815899115896854) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3342687)))) (node (node (node (node (lf 548883) (lf 3424633) (lf 548883) (lf 548883)) (node (lf 819750800901554310) (lf 139649520484396) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698520779) (lf 134703329247300) (lf 14698520779) (lf 14698520779)) (node (lf 15973761194) (lf 855785094336987158) (lf 15973761194) (lf 15973761194))) (node (node (lf 1155211) (lf 139647305891880) (lf 1155211) (lf 1155211)) (node (lf 7449600047) (lf 125358956118106) (lf 7449600047) (lf 7449600047)) (node (lf 14027448525) (lf 7674521149379438624776) (lf 14027448525) (lf 14027448525)) (node (lf 2023543) (lf 7305703377987562766374) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 1026932874287022156) (lf 12013723795) (lf 12013723795)) (node (lf 136351858475160) (lf 8043699260418551283784) (lf 136351858475160) (lf 136351858475160)) (node (lf 16711852185) (lf 8781532959386884407304) (lf 16711852185) (lf 16711852185)) (node (lf 3350935) (lf 7305793463174249873470) (lf 3350935) (lf 3350935))) (node (node (lf 253979) (lf 9150485864056349065240) (lf 253979) (lf 253979)) (node (lf 55530505183301) (lf 1103473178103300116) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457348688) (lf 5682272796012252938260) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3211583))) (node (node (node (lf 1597587) (lf 3408255) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 8265123224305089069100) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 107759992111172) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2089199) (lf 8781541974282720559126) (lf 2089199) (lf 2089199))) (node (node (lf 385041) (lf 14228185172) (lf 385041) (lf 385041)) (node (lf 91880723694654925561987088) (lf 8486340043499488362550) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14295916739) (lf 828752500516749320) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 936839988938145830) (lf 2039929) (lf 2039929))) (node (node (lf 84022336846697872777953286) (lf 1144039659006836836) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 855787295844221098) (lf 9371981929517390020684) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610245001371) (lf 6272559594774731063308) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211535) (lf 7674755370644922777670) (lf 3211535) (lf 3211535))) (node (node (lf 999903581552459926) (lf 15033172008) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8412670172896167502018) (lf 1103489670912180246) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1859779) (lf 693635713455046676) (lf 1859779) (lf 1859779)) (lf 3162443))) (node (node (node (lf 10000375941) (lf 10201686040) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 125356808634426) (lf 26941055082509) (lf 26941055082509)) (node (lf 990906280989720716) (lf 5460866824533992112136) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 17248690353) (lf 7305793443383040573466) (lf 17248690353) (lf 17248690353))) (node (node (lf 1433735) (lf 17046683659) (lf 1433735) (lf 1433735)) (node (lf 837769598262853778) (lf 900822184887844922) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9003002017000365523092) (lf 747672311913824264) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105533) (lf 101166881767472) (lf 2105533) (lf 2105533))) (node (node (lf 1677910037) (lf 774702703086764056) (lf 1677910037) (lf 1677910037)) (node (lf 96114251522628260181950494) (lf 1103475376321282056) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 761941) (lf 8781325796003048243212) (lf 761941) (lf 761941)) (lf 3391773)) (node (node (lf 15235063971) (lf 139646432968744) (lf 15235063971) (lf 15235063971)) (node (lf 8486430125394151096454) (lf 1103486373316771876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273252903) (lf 8191246162823429537812) (lf 57731273252903) (lf 57731273252903)) (lf 3391829))) (node (node (node (lf 40134926082057) (lf 1105960) (lf 40134926082057) (lf 40134926082057)) (node (lf 103915460010125) (lf 126457259802696) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198023) (lf 6493920521460625080328) (lf 13893198023) (lf 13893198023)) (node (lf 2007251) (lf 7305703376888051138596) (lf 2007251) (lf 2007251))) (node (node (lf 5436219409) (lf 109960223064128) (lf 5436219409) (lf 5436219409)) (node (lf 105015642841255) (lf 981894675969933376) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108007568218308758) (lf 891813890416492552) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 140203773386943) (lf 104465953521726) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3959644179) (lf 139648178307096) (lf 3959644179) (lf 3959644179)) (node (lf 1597507) (lf 1103472078054785036) (lf 1597507) (lf 1597507)) (node (lf 140202833862875) (lf 7305703363693911605260) (lf 140202833862875) (lf 140202833862875)) (lf 3309867)) (node (node (lf 125355399856260) (lf 1035951066443415592) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912455614601) (lf 1103478677137915946) (lf 114912455614601) (lf 114912455614601)) (node (lf 57731273498697) (lf 7674584207470803320854) (lf 57731273498697) (lf 57731273498697)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 9371765739143089799212) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 134705074077790) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 1071957876451164182) (lf 7315693645) (lf 7315693645))) (node (node (lf 1155085) (lf 1026915282369413164) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 125359358771296) (lf 16040468655) (lf 16040468655)) (node (lf 114912724066449) (lf 6125012661583527231496) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523800679) (lf 891813892429758502) (lf 8523800679) (lf 8523800679))) (node (node (lf 7748434236364146507923) (lf 1035944471588290644) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576050203) (lf 8412670170690432434248) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711753881) (lf 891787499989942280) (lf 16711753881) (lf 16711753881)) (node (lf 3383707) (lf 891817186803892286) (lf 3383707) (lf 3383707))) (node (node (lf 2080595991) (lf 9150593950447406153752) (lf 2080595991) (lf 2080595991)) (node (lf 97926681079912863791333380) (lf 1103489670777962516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345490641) (lf 7674521155976508391444) (lf 141302345490641) (lf 141302345490641)) (lf 3350935))) (node (node (node (lf 872488965) (lf 9060220939) (lf 872488965) (lf 872488965)) (node (lf 11745468587) (lf 112162400469046) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301387) (lf 1103496271203270726) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040911055) (lf 8781559988681230073878) (lf 16040911055) (lf 16040911055))) (node (node (lf 647199) (lf 14630871130) (lf 647199) (lf 647199)) (node (lf 11879686289) (lf 1026920777310011446) (lf 11879686289) (lf 11879686289)) (node (lf 1728659) (lf 7674584199774221926408) (lf 1728659) (lf 1728659)) (node (lf 206716307144808) (lf 792726999885283370) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 87421443301523) (lf 1144050654123114616) (lf 87421443301523) (lf 87421443301523)) (node (lf 855786745484361882) (lf 8486529217773582450784) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999920078253801626) (lf 7231790286609372577804) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326223) (lf 936857581124190278) (lf 3326223) (lf 3326223))) (node (node (lf 532497) (lf 17046683688) (lf 532497) (lf 532497)) (node (lf 8412670172895966150788) (lf 134700241584150) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 107598678076773038304280644) (lf 7305658332095684329492) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3293515))) (node (node (node (lf 13221666949) (lf 918817895927611416) (lf 13221666949) (lf 13221666949)) (node (lf 11068532859376786292748) (lf 13690830912) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6376005711) (lf 6272523563778688778248) (lf 6376005711) (lf 6376005711)) (node (lf 140753461969072) (lf 8781541976481743814682) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1695919) (lf 100064886784054) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578662) (lf 1116994970222854202) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1827015) (lf 7305676339897124077576) (lf 1827015) (lf 1827015)) (node (lf 140753864720572) (lf 882802290967740464) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 84122774184073) (lf 8412490000317058220056) (lf 84122774184073) (lf 84122774184073)) (node (lf 140200551866543) (lf 1103489669972656136) (lf 140200551866543) (lf 140200551866543)) (node (lf 14832853197) (lf 7010456379322219577356) (lf 14832853197) (lf 14832853197)) (lf 3326241)) (node (node (lf 12013887651) (lf 1035937872303685672) (lf 12013887651) (lf 12013887651)) (node (lf 40136939708425) (lf 1103496268921569316) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143526567) (lf 909808495569223700) (lf 131407143526567) (lf 131407143526567)) (lf 3359067))) (node (node (node (lf 79791760605869319544422404) (lf 100064886702120) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 846771849111306380) (lf 119860458373196) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040714439) (lf 7305577260705321746440) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 891813892295540772) (lf 2023603) (lf 2023603))) (node (node (lf 11879456905) (lf 126452897726528) (lf 11879456905) (lf 11879456905)) (node (lf 135802505322663) (lf 1117004865827602496) (lf 135802505322663) (lf 135802505322663)) (node (lf 1745049) (lf 101164197412872) (lf 1745049) (lf 1745049)) (node (lf 1153061708313116862) (lf 107764488405060) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 120409073901723) (lf 9371765728147973521432) (lf 120409073901723) (lf 120409073901723)) (node (lf 13356277955) (lf 1103486371706159116) (lf 13356277955) (lf 13356277955)) (node (lf 140202833862815) (lf 999900281742016524) (lf 140202833862815) (lf 140202833862815)) (lf 3211569)) (node (node (lf 30239321546787) (lf 1117019159478976552) (lf 30239321546787) (lf 30239321546787)) (node (lf 13490495625) (lf 1103490771766001706) (lf 13490495625) (lf 13490495625)) (node (lf 57731273269289) (lf 828753600967917590) (lf 57731273269289) (lf 57731273269289)) (lf 3359079))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 88858040197222780681601030) (lf 112161729380396) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12175202411205714526218) (lf 1103486374122078256) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 13282128667113555558440) (lf 7674611229068567592982) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 900803497552822404) (lf 123154362794024) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4228259887) (lf 119860995244116) (lf 4228259887) (lf 4228259887)) (node (lf 53331750363153) (lf 5682272789415183171592) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007157) (lf 891802893152731172) (lf 2007157) (lf 2007157))) (node (node (lf 1543675923) (lf 139647305891904) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 1144037459110920256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1646745) (lf 8191210127429340741640) (lf 1646745) (lf 1646745)) (node (lf 2105593) (lf 108864000032838) (lf 2105593) (lf 2105593))) (node (node (lf 981886983751221386) (lf 1143997876692058136) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14161600707) (lf 1103496267310956556) (lf 14161600707) (lf 14161600707)) (node (lf 17114587343) (lf 7305793435686459179020) (lf 17114587343) (lf 17114587343)) (lf 3359031))) (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 57727649128487) (lf 954857684640202796) (lf 57727649128487) (lf 57727649128487)) (node (lf 42336231399437) (lf 1103490773108179006) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438291503) (lf 7674728322658879438870) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 112711552868493) (lf 524299) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452263) (lf 136354743648356) (lf 16040452263) (lf 16040452263)) (node (lf 14027399313) (lf 7231817306008113594376) (lf 14027399313) (lf 14027399313)) (node (lf 16712130743) (lf 1071957877524906022) (lf 16712130743) (lf 16712130743))) (node (node (lf 83572884127876) (lf 1035951068658057312) (lf 83572884127876) (lf 83572884127876)) (node (lf 105016045559963) (lf 8486529204579442917448) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584825608357357961242) (lf 936823496263729160) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293449) (lf 8191246189211708604484) (lf 3293449) (lf 3293449))) (node (node (lf 6375858207) (lf 12214255656) (lf 6375858207) (lf 6375858207)) (node (lf 125907840344261) (lf 1103512760522489876) (lf 125907840344261) (lf 125907840344261)) (node (lf 6913040483) (lf 6272586620770541846548) (lf 6913040483) (lf 6913040483)) (lf 3195205))) (node (node (node (lf 4630618117) (lf 83565568262155) (lf 4630618117) (lf 4630618117)) (node (lf 12550758563) (lf 139650191573046) (lf 12550758563) (lf 12550758563)) (node (lf 114912724033677) (lf 1103496271471706186) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911055) (lf 7305649328194964455450) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302673) (lf 15301640203) (lf 1302673) (lf 1302673)) (node (lf 3959840803) (lf 8265042165009354391606) (lf 3959840803) (lf 3959840803)) (node (lf 12544308438262509879316) (lf 828753600028393480) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1007707) (lf 7453376411968333201450) (lf 1007707) (lf 1007707))) (node (node (lf 12282175639) (lf 900803493189976088) (lf 12282175639) (lf 12282175639)) (node (lf 69823350956091) (lf 16442679400) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241869909) (lf 666609717644263436) (lf 6241869909) (lf 6241869909)) (node (lf 3293463) (lf 8191291228506517274698) (lf 3293463) (lf 3293463))) (node (node (lf 1335331) (lf 102258876825640) (lf 1335331) (lf 1335331)) (node (lf 12027736542807803314182) (lf 1103490770692259866) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 134155788370116) (lf 891813891221798932) (lf 134155788370116) (lf 134155788370116)) (lf 3178833))) (node (node (node (lf 319495) (lf 1026904286984699928) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 15435874368) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 7305541231908302716936) (lf 6375989319) (lf 6375989319)) (node (lf 974899) (lf 7674593222366639472676) (lf 974899) (lf 974899))) (node (node (lf 3288473613) (lf 102263910039610) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957927) (lf 8265096210403906191418) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023575) (lf 7010555456314998652936) (lf 2023575) (lf 2023575)) (node (lf 14093884496544902398014) (lf 936845486496284720) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12416393367) (lf 112160387203096) (lf 12416393367) (lf 12416393367)) (node (lf 1144019321196298414) (lf 134699302060040) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 69825498701855) (lf 738667311682322444) (lf 69825498701855) (lf 69825498701855)) (lf 3260711)) (node (node (lf 10773096719422698307588) (lf 1026932871938015272) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 44535120437257) (lf 1103478676869480486) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805189808295) (lf 7010456384819777716246) (lf 135805189808295) (lf 135805189808295)) (lf 3244383)))) (node (node (node (node (lf 286731) (lf 3252619) (lf 286731) (lf 286731)) (node (lf 88859811120685952352403462) (lf 125355869110316) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893214411) (lf 1103503966308384816) (lf 13893214411) (lf 13893214411)) (node (lf 16040681643) (lf 7674638250666331865110) (lf 16040681643) (lf 16040681643))) (node (node (lf 221195) (lf 136348502523944) (lf 221195) (lf 221195)) (node (lf 7449468971) (lf 136353669906516) (lf 7449468971) (lf 7449468971)) (node (lf 12396644407632502259728) (lf 7231799291609604079624) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2040053) (lf 1071946878650482724) (lf 2040053) (lf 2040053))) (node (node (lf 12013707411) (lf 1026930675263766600) (lf 12013707411) (lf 12013707411)) (node (lf 12416630936) (lf 1144040757645852736) (lf 12416630936) (lf 12416630936)) (node (lf 15101239449) (lf 7674728314962298044424) (lf 15101239449) (lf 15101239449)) (node (lf 3227907) (lf 1071971072872398928) (lf 3227907) (lf 3227907))) (node (node (lf 172045) (lf 8265042148516679974936) (lf 172045) (lf 172045)) (node (lf 8338874188302428700867) (lf 1103464382010146836) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510338141) (lf 891789699013197836) (lf 6510338141) (lf 6510338141)) (lf 3391803))) (node (node (node (lf 1335435) (lf 3539325) (lf 1335435) (lf 1335435)) (node (lf 57727112224777) (lf 9371846803936382615596) (lf 57727112224777) (lf 57727112224777)) (node (lf 51132458639373) (lf 1103490773510832196) (lf 51132458639373) (lf 51132458639373)) (node (lf 13503584176538181550126) (lf 7674737329858134196246) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7527046280383705464964) (lf 13422362635) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737416622121) (lf 7379535399074901999670) (lf 35737416622121) (lf 35737416622121)) (node (lf 6107603027) (lf 693629116385280008) (lf 6107603027) (lf 6107603027)) (node (lf 2023655) (lf 7674737338654227218470) (lf 2023655) (lf 2023655))) (node (node (lf 116558232961156) (lf 1035953267949748324) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015911276699) (lf 8486511192379956658252) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610379350171) (lf 5682263784414951669772) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244301) (lf 936856481612562500) (lf 3244301) (lf 3244301))) (node (node (lf 12819095703) (lf 13690830888) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289221) (lf 1103475377260806166) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789603) (lf 7305604288900155785236) (lf 15369789603) (lf 15369789603)) (lf 3260743))) (node (node (node (lf 10000343173) (lf 10200743943) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 116560715481146) (lf 26941055131661) (lf 26941055131661)) (node (lf 936861435992506508) (lf 1103512764549021776) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17248936145) (lf 855785094605422618) (lf 17248936145) (lf 17248936145))) (node (node (lf 1433739) (lf 15436177510) (lf 1433739) (lf 1433739)) (node (lf 12282388627) (lf 9371972910223507357750) (lf 12282388627) (lf 12282388627)) (node (lf 14295916693) (lf 7453232278088559411208) (lf 14295916693) (lf 14295916693)) (node (lf 1711434936395595868) (lf 936842187961401386) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 12282224791) (lf 1116976278524985368) (lf 12282224791) (lf 12282224791)) (node (lf 69823216705567) (lf 1103466580228128776) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321741) (lf 7453160222693544607756) (lf 6510321741) (lf 6510321741)) (lf 3277083)) (node (node (lf 11208532131) (lf 125351036977192) (lf 11208532131) (lf 11208532131)) (node (lf 15503794375) (lf 1103475378200330276) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 882786897804951572) (lf 1892455) (lf 1892455)) (lf 3293521))) (node (node (node (lf 1368199) (lf 94560953106443) (lf 1368199) (lf 1368199)) (node (lf 103915728511141) (lf 116561655005256) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448519) (lf 630578721601978376) (lf 14027448519) (lf 14027448519)) (node (lf 679987) (lf 765702103586127908) (lf 679987) (lf 679987))) (node (node (lf 5435957257) (lf 1026922978950807610) (lf 5435957257) (lf 5435957257)) (node (lf 135802505339063) (lf 9371981919621785370682) (lf 135802505339063) (lf 135802505339063)) (node (lf 14966907031) (lf 792708308187611144) (lf 14966907031) (lf 14966907031)) (node (lf 141304358887615) (lf 909831590682116158) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12416393353) (lf 125354526933016) (lf 12416393353) (lf 12416393353)) (node (lf 9371806279240076607646) (lf 666609718919331852) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 12913288357932668928030) (lf 7305658327697637818380) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3162411)) (node (node (lf 94569074278532) (lf 1035944469373550632) (lf 94569074278532) (lf 94569074278532)) (node (lf 13490512069) (lf 1103492970520854566) (lf 13490512069) (lf 13490512069)) (node (lf 1108016365720617126) (lf 6493992586751244533782) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3408225)))) (node (node (node (node (lf 548899) (lf 3449251) (lf 548899) (lf 548899)) (node (lf 1035923583015338118) (lf 6863008545114027376684) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698537163) (lf 134703463465030) (lf 14698537163) (lf 14698537163)) (node (lf 15973564586) (lf 882806692101259286) (lf 15973564586) (lf 15973564586))) (node (node (lf 1269899) (lf 11543085067) (lf 1269899) (lf 1269899)) (node (lf 11879702699) (lf 126458467762266) (lf 11879702699) (lf 11879702699)) (node (lf 14027448521) (lf 8191029983444245594120) (lf 14027448521) (lf 14027448521)) (node (lf 8523817079) (lf 792724800862027814) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161207443) (lf 1026932871938015243) (lf 14161207443) (lf 14161207443)) (node (lf 136351858475160) (lf 8412634141893413404744) (lf 136351858475160) (lf 136351858475160)) (node (lf 16711950537) (lf 7453376393276635529224) (lf 16711950537) (lf 16711950537)) (node (lf 3449251) (lf 882809987549134910) (lf 3449251) (lf 3449251))) (node (node (lf 253975) (lf 9371846792941266337816) (lf 253975) (lf 253975)) (node (lf 55531042054213) (lf 1103475377126588436) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321437) (lf 6124994653782087483412) (lf 15101321437) (lf 15101321437)) (lf 3244351))) (node (node (node (lf 1597603) (lf 3441023) (lf 1597603) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 102266795671606) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939107644646129676) (lf 134703328591940) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958095) (lf 7674755344256643710998) (lf 1958095) (lf 1958095))) (node (node (lf 647185) (lf 14227767307) (lf 647185) (lf 647185)) (node (lf 11215841098488869093392) (lf 9150422830154240180278) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14295916691) (lf 7010501413119470108680) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583272) (lf 8781587019075087368230) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10256524826167014998022) (lf 1117019160485757030) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 855787295844221082) (lf 8265123246295321624660) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 120410684874907) (lf 6493920523659648335884) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244303) (lf 8191264204709729747014) (lf 3244303) (lf 3244303))) (node (node (lf 532511) (lf 15301640232) (lf 532511) (lf 532511)) (node (lf 7822338331541218279556) (lf 1103492969447112726) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859747) (lf 6493992585651732906004) (lf 1859747) (lf 1859747)) (lf 3195211))) (node (node (node (lf 11074117765) (lf 837753102903230488) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416781) (lf 126456320278586) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695823) (lf 5534653800828964536328) (lf 1695823) (lf 1695823)) (node (lf 17181819088) (lf 7453376403172240179226) (lf 17181819088) (lf 17181819088))) (node (node (lf 1695879) (lf 17046790270) (lf 1695879) (lf 1695879)) (node (lf 1499191) (lf 1008908577555349562) (lf 1499191) (lf 1499191)) (node (lf 1827027) (lf 8781397851398063046664) (lf 1827027) (lf 1827027)) (node (lf 2007261) (lf 7305766433879904206896) (lf 2007261) (lf 2007261))) (node (node (lf 13745439023113) (lf 7527046284777389129752) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911309487) (lf 1103478674856214536) (lf 105015911309487) (lf 105015911309487)) (node (lf 761933) (lf 6125012663782550487052) (lf 761933) (lf 761933)) (lf 3178785)) (node (node (lf 11476983971) (lf 918844280247222312) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 1103489671851704356) (lf 1646665) (lf 1646665)) (node (lf 61029808136231) (lf 891794097059708948) (lf 61029808136231) (lf 61029808136231)) (lf 3424597))) (node (node (node (lf 79790579942186610048679940) (lf 327691) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 846773498580123812) (lf 136352864600136) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14966972619) (lf 828743704423596040) (lf 14966972619) (lf 14966972619)) (node (lf 2007219) (lf 7453277329477995986980) (lf 2007219) (lf 2007219))) (node (node (lf 9731940489) (lf 119856096297024) (lf 9731940489) (lf 9731940489)) (node (lf 105015642841239) (lf 1026930672914726976) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843413) (lf 909828288926007304) (lf 1843413) (lf 1843413)) (node (lf 1153061708850118878) (lf 891820490707484740) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 6107389979) (lf 6863008534118911098904) (lf 6107389979) (lf 6107389979)) (node (lf 4765294659) (lf 747674512212148236) (lf 4765294659) (lf 4765294659)) (node (lf 15101321423) (lf 792710507210866700) (lf 15101321423) (lf 15101321423)) (lf 3391789)) (node (node (lf 1026915284114751620) (lf 1117015860944044072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512009) (lf 134702523826218) (lf 13490512009) (lf 13490512009)) (node (lf 57731273498665) (lf 738672809240461334) (lf 57731273498665) (lf 57731273498665)) (lf 3391845)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 837764092986343468) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921925) (lf 16443179112) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315693613) (lf 7305766419586253045782) (lf 7315693613) (lf 7315693613))) (node (node (lf 3020038157) (lf 12214255627) (lf 3020038157) (lf 3020038157)) (node (lf 11745452199) (lf 126458870415456) (lf 11745452199) (lf 11745452199)) (node (lf 15101206733) (lf 6272586614173472079880) (lf 15101206733) (lf 15101206733)) (node (lf 8523800631) (lf 909828290939273254) (lf 8523800631) (lf 8523800631))) (node (node (lf 1220629) (lf 1026940568519524363) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909034) (lf 8265123239698251857992) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1117015867118911640) (lf 8781541966586139164680) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3178761) (lf 8781541996272953114686) (lf 3178761) (lf 3178761))) (node (node (lf 4228112411) (lf 9371954879332323426328) (lf 4228112411) (lf 4228112411)) (node (lf 125907571876035) (lf 1103492969312894996) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101305041) (lf 8191029990041315360788) (lf 15101305041) (lf 15101305041)) (lf 3408193))) (node (node (node (lf 1409359877) (lf 112159246352395) (lf 1409359877) (lf 1409359877)) (node (lf 102815948431523) (lf 116560447045686) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724082829) (lf 1103503967784779846) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911023) (lf 936831192845123606) (lf 16040911023) (lf 16040911023))) (node (node (lf 647215) (lf 15033171975) (lf 647215) (lf 647215)) (node (lf 97318457409680) (lf 1035927976698970166) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698569923) (lf 738665112659066888) (lf 14698569923) (lf 14698569923)) (node (lf 16712130745) (lf 891813892698193962) (lf 16712130745) (lf 16712130745))) (node (node (lf 100615582834835) (lf 10200875032) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685107373) (lf 9150621011627589025888) (lf 12685107373) (lf 12685107373)) (node (lf 990912328639266970) (lf 7305577262904345001996) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162391) (lf 8781587036667273412678) (lf 3162391) (lf 3162391))) (node (node (lf 794689) (lf 837769590141796392) (lf 794689) (lf 794689)) (node (lf 8412670172896167501956) (lf 1103512760656707606) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 107598678076773038304280612) (lf 747678908983590932) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3342667))) (node (node (node (lf 13221798021) (lf 954846692946640920) (lf 13221798021) (lf 13221798021)) (node (lf 11068532857727317475340) (lf 14227767360) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449747535) (lf 6493884492663606050824) (lf 7449747535) (lf 7449747535)) (node (lf 17181573296) (lf 936833391868379162) (lf 17181573296) (lf 17181573296))) (node (node (lf 7600842271574581133446) (lf 981884783653765174) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503578646) (lf 7527172404258653405242) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2023647) (lf 7453250292487068925960) (lf 2023647) (lf 2023647)) (node (lf 2089087) (lf 7453376415266868084784) (lf 2089087) (lf 2089087))) (node (node (lf 101715094462613) (lf 100065759117336) (lf 101715094462613) (lf 101715094462613)) (node (lf 140200551866527) (lf 1103490769484300296) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101305037) (lf 7231817308207136849932) (lf 15101305037) (lf 15101305037)) (lf 3195173)) (node (node (lf 15235113123) (lf 1117002666804314152) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874311) (lf 1103503965503078436) (lf 57729796874311) (lf 57729796874311)) (node (lf 127008828350631) (lf 936830093333495828) (lf 127008828350631) (lf 127008828350631)) (lf 3391835))) (node (node (node (lf 79791760605869320014209030) (lf 102263909990440) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 846773498580074636) (lf 123158993305676) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040845519) (lf 7453151213295266594824) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 101166076461092) (lf 1859795) (lf 1859795))) (node (node (lf 14026940553) (lf 126453166161984) (lf 14026940553) (lf 14026940553)) (node (lf 135802505322647) (lf 1144026463994478656) (lf 135802505322647) (lf 135802505322647)) (node (lf 1843401) (lf 7231979435594699227144) (lf 1843401) (lf 1843401)) (node (lf 1148553160883421374) (lf 1071964475802632260) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 120409073868947) (lf 837753097870065688) (lf 120409073868947) (lf 120409073868947)) (node (lf 13624713411) (lf 855760903269236748) (lf 13624713411) (lf 13624713411)) (node (lf 14967070927) (lf 101164465848332) (lf 14967070927) (lf 14967070927)) (lf 3244337)) (node (node (lf 30239724216359) (lf 1144040757645852712) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027399305) (lf 1103503965905731626) (lf 14027399305) (lf 14027399305)) (node (lf 66527500738633) (lf 7674593214670058078230) (lf 66527500738633) (lf 66527500738633)) (lf 3309929))))) (node (node (node (node (node (lf 286725) (lf 3309935) (lf 286725) (lf 286725)) (node (lf 88859811084653856798556166) (lf 116559775957036) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175256455500821782538) (lf 1103489672657010736) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 13282196222757233557544) (lf 8781415873493153955862) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 900803498022609030) (lf 125353654517800) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7449485359) (lf 123159530176596) (lf 7449485359) (lf 7449485359)) (node (lf 101553310987325458780586000) (lf 6124994647185017716744) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 991349) (lf 8781541981979301953572) (lf 991349) (lf 991349))) (node (node (lf 1812127763) (lf 918844284206678088) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651826838) (lf 1035953265466703936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2039961) (lf 855758702970912776) (lf 2039961) (lf 2039961)) (node (lf 2105569) (lf 1071965575314260038) (lf 2105569) (lf 2105569))) (node (node (lf 221205) (lf 7527172385566955733016) (lf 221205) (lf 221205)) (node (lf 15235342531) (lf 1103503963892465676) (lf 15235342531) (lf 15235342531)) (node (lf 17114587295) (lf 882782499758440460) (lf 17114587295) (lf 17114587295)) (lf 3408183))) (node (node (node (lf 1335431) (lf 3441021) (lf 1335431) (lf 1335431)) (node (lf 57727112241161) (lf 981879282807078956) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710733) (lf 1103496270666399806) (lf 59928551710733) (lf 59928551710733)) (node (lf 1648386740300070958) (lf 882787997316579350) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 112711552835717) (lf 1138752) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040583343) (lf 139653278580836) (lf 16040583343) (lf 16040583343)) (node (lf 15101206673) (lf 7305604282303086018568) (lf 15101206673) (lf 15101206673)) (node (lf 17114783975) (lf 855775195645329446) (lf 17114783975) (lf 17114783975))) (node (node (lf 954846693886673028) (lf 1117015861950873696) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103916399648939) (lf 9150611991234194735176) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584816600607743361050) (lf 999873891047030792) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326217) (lf 891820485338775620) (lf 3326217) (lf 3326217))) (node (node (lf 10671579287) (lf 12482723880) (lf 10671579287) (lf 10671579287)) (node (lf 125908377215173) (lf 1103466581167652886) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504023779) (lf 828747003763834900) (lf 15504023779) (lf 15504023779)) (lf 3162439))) (node (node (node (lf 2483200005) (lf 83572212170776) (lf 2483200005) (lf 2483200005)) (node (lf 6862972516324592599178) (lf 12482773050) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510062301325) (lf 134703731245130) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718415) (lf 828753601236353050) (lf 17114718415) (lf 17114718415))) (node (node (lf 1433745) (lf 15301959780) (lf 1433745) (lf 1433745)) (node (lf 3959840787) (lf 8412616117599299239990) (lf 3959840787) (lf 3959840787)) (node (lf 102762974726246480931749908) (lf 7010510420318724866056) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007675) (lf 7674737340853250474026) (lf 1007675) (lf 1007675))) (node (node (lf 100615985488019) (lf 1008889885857480728) (lf 100615985488019) (lf 100615985488019)) (node (lf 69823350956087) (lf 1103458883646619656) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241869901) (lf 8781316788803793485836) (lf 6241869901) (lf 6241869901)) (node (lf 3326231) (lf 1071971067906293840) (lf 3326231) (lf 3326231))) (node (node (lf 2617548835) (lf 1144016568389681192) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106405347334) (lf 1103496268250480666) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 134155788370084) (lf 936849887495585812) (lf 134155788370084) (lf 134155788370084)) (lf 3211601))) (node (node (node (lf 581639) (lf 1035911486239457304) (lf 581639) (lf 581639)) (node (lf 103915460059301) (lf 16643981376) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449731143) (lf 7453115184498247565320) (lf 7449731143) (lf 7449731143)) (node (lf 1007715) (lf 747687705076613156) (lf 1007715) (lf 1007715))) (node (node (lf 5435957261) (lf 900822189384204346) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957911) (lf 9371954898024021098554) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967005383) (lf 7231916385199915925512) (lf 14967005383) (lf 14967005383)) (node (lf 14093884496544365527102) (lf 1071953475720249392) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 101715094446217) (lf 116558433779736) (lf 101715094446217) (lf 101715094446217)) (node (lf 1144019321196298398) (lf 1103512759717183496) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 69825364451407) (lf 6494001588452941152268) (lf 69825364451407) (lf 69825364451407)) (lf 3309863)) (node (node (lf 88255274378863047984037892) (lf 1035940071326973992) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259970569) (lf 134702523793446) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108016365720846534) (lf 7305604289999667413014) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3277151)))) (node (node (node (node (lf 548875) (lf 3375481) (lf 548875) (lf 548875)) (node (lf 127005875298467) (lf 126455380754476) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410282221763) (lf 134701986414640) (lf 120410282221763) (lf 120410282221763)) (node (lf 15235375275) (lf 792716004769005590) (lf 15235375275) (lf 15235375275))) (node (node (lf 352267) (lf 136348770959400) (lf 352267) (lf 352267)) (node (lf 4228243495) (lf 139652204838996) (lf 4228243495) (lf 4228243495)) (node (lf 12396644407632368042000) (lf 7305586267904576503816) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007269) (lf 828755801064947750) (lf 2007269) (lf 2007269))) (node (node (lf 14161191059) (lf 1117002668079775816) (lf 14161191059) (lf 14161191059)) (node (lf 16644513974) (lf 1144050653250650176) (lf 16644513974) (lf 16644513974)) (node (lf 16711852233) (lf 8191237149027105013768) (lf 16711852233) (lf 16711852233)) (node (lf 3252619) (lf 122058139566174) (lf 3252619) (lf 3252619))) (node (node (lf 1279072873453092876) (lf 8412616101106624823320) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1613893) (lf 1103466581033435156) (lf 1613893) (lf 1613893)) (node (lf 6510338129) (lf 8781541968785162420236) (lf 6510338129) (lf 6510338129)) (lf 3522875))) (node (node (node (lf 1597579) (lf 3359103) (lf 1597579) (lf 1597579)) (node (lf 57727649128457) (lf 9371864818334892130348) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928551661581) (lf 1103496271069052996) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503584176538181550126) (lf 8191246163922941165590) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 918828891447050372) (lf 13690830855) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737416605737) (lf 8264979114614571089974) (lf 35737416605737) (lf 35737416605737)) (node (lf 1745107) (lf 6125057697579801018376) (lf 1745107) (lf 1745107)) (node (lf 16577781943) (lf 891803992664358950) (lf 16577781943) (lf 16577781943))) (node (node (lf 116558434312324) (lf 1117018061242564708) (lf 116558434312324) (lf 116558434312324)) (node (lf 105015911211163) (lf 9150593979034708475980) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510733373595) (lf 6051198665889813790732) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326221) (lf 999906876395864132) (lf 3326221) (lf 3326221))) (node (node (lf 14966579351) (lf 14227767336) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311429) (lf 134702523662358) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892579) (lf 7453178241490100633620) (lf 1892579) (lf 1892579)) (lf 3293511))) (node (node (node (lf 11074084997) (lf 10201653272) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416811) (lf 119859250413626) (lf 59926672416811) (lf 59926672416811)) (node (lf 990906280989769868) (lf 134705073422430) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17248936113) (lf 101165405372442) (lf 17248936113) (lf 17248936113))) (node (node (lf 1695883) (lf 16643981323) (lf 1695883) (lf 1695883)) (node (lf 12550824099) (lf 9371981917422762115126) (lf 12550824099) (lf 12550824099)) (node (lf 14832804037) (lf 7674593206973476683784) (lf 14832804037) (lf 14832804037)) (node (lf 2105589) (lf 855785096081817648) (lf 2105589) (lf 2105589))) (node (node (lf 6715326495144419672198) (lf 1143997876691861528) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 96111964126363120197550110) (lf 1103472077786349576) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 794717) (lf 7674521151578461880332) (lf 794717) (lf 794717)) (lf 3293467)) (node (node (lf 11476967587) (lf 126450682822696) (lf 11476967587) (lf 11476967587)) (node (lf 15503777987) (lf 1103478676735262756) (lf 15503777987) (lf 15503777987)) (node (lf 61029942616135) (lf 7453376399873705295892) (lf 61029942616135) (lf 61029942616135)) (lf 3342673))) (node (node (node (lf 1630343) (lf 94567328481320) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 123158724870216) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 5682263782215928414216) (lf 14966989007) (lf 14966989007)) (node (lf 2023669) (lf 828759099465662500) (lf 2023669) (lf 2023669))) (node (node (lf 401425) (lf 1035930178205564986) (lf 401425) (lf 401425)) (node (lf 101717107859607) (lf 9372062984415078187066) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577716375) (lf 855785093397463048) (lf 16577716375) (lf 16577716375)) (node (lf 140204310388959) (lf 936853188446388286) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 828746454143238280) (lf 126454038577176) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362592305) (lf 1103464381473275916) (lf 4362592305) (lf 4362592305)) (node (lf 12913288357382577569822) (lf 747674510937079820) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3195179)) (node (node (lf 125355869642914) (lf 1035947767908483112) (lf 125355869642914) (lf 125355869642914)) (node (lf 110514274869385) (lf 134701315325990) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870067985174806694) (lf 7305649325995941199894) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440993)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 819749694476828716) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698504387) (lf 134703731900490) (lf 14698504387) (lf 14698504387)) (node (lf 15168258218) (lf 936849887629803542) (lf 15168258218) (lf 15168258218))) (node (node (lf 1400971) (lf 900814492802809900) (lf 1400971) (lf 1400971)) (node (lf 11879702695) (lf 136354072559706) (lf 11879702695) (lf 11879702695)) (node (lf 15101206735) (lf 675614717875765256) (lf 15101206735) (lf 15101206735)) (node (lf 8121147495) (lf 855785095410728998) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013756563) (lf 1026937272333533268) (lf 12013756563) (lf 12013756563)) (node (lf 16644513944) (lf 9371864833728054919240) (lf 16644513944) (lf 16644513944)) (node (lf 15101141145) (lf 7674737322161552801800) (lf 15101141145) (lf 15101141145)) (node (lf 3514795) (lf 7453376422963449479230) (lf 3514795) (lf 3514795))) (node (node (lf 516127) (lf 7822338305145354944536) (lf 516127) (lf 516127)) (node (lf 55531042086981) (lf 134702523645972) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025212113) (lf 828744804740546580) (lf 123710025212113) (lf 123710025212113)) (lf 3277119))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994466657705893576714) (lf 12214337590) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 100344827939109294114897932) (lf 1103512763743715396) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958063) (lf 8191264178321450680342) (lf 1958063) (lf 1958063))) (node (node (lf 385035) (lf 14228217940) (lf 385035) (lf 385035)) (node (lf 11215908654132681310224) (lf 900819985864589366) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1794259) (lf 7305649318299359805448) (lf 1794259) (lf 1794259)) (node (lf 1693419988264583272) (lf 1071947978162110502) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10256632915856673923078) (lf 1117019160754192486) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 855787295844155546) (lf 9371927890719907987540) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 999920078253867210) (lf 828743704692031500) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260687) (lf 909835983359918150) (lf 3260687) (lf 3260687))) (node (node (lf 532505) (lf 15435874344) (lf 532505) (lf 532505)) (node (lf 8412634141899923931268) (lf 1103496267982045206) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 6494001592850987663380) (lf 1876069) (lf 1876069)) (lf 3244363))) (node (node (node (lf 13221601413) (lf 83571943931928) (lf 13221601413) (lf 13221601413)) (node (lf 11068262641749675245580) (lf 139650460008506) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436465227) (lf 5682227753418909384712) (lf 5436465227) (lf 5436465227)) (node (lf 17181819056) (lf 7674737332057157451802) (lf 17181819056) (lf 17181819056))) (node (node (lf 1433759) (lf 837769595577647158) (lf 1433759) (lf 1433759)) (node (lf 34638307581975) (lf 1026922976333267002) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728711) (lf 6494019600652427411464) (lf 1728711) (lf 1728711)) (node (lf 2007229) (lf 855780693203468336) (lf 2007229) (lf 2007229))) (node (node (lf 1677910025) (lf 7822194189957278826520) (lf 1677910025) (lf 1677910025)) (node (lf 105015911309471) (lf 134702523547656) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305051) (lf 6272586616372495335436) (lf 15101305051) (lf 15101305051)) (lf 3244321)) (node (node (lf 12013854883) (lf 954873077803057192) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453701) (lf 1103490771363348516) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214755541699262988326) (lf 8781541973183208931348) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3473749))) (node (node (node (lf 79791760533807327459983364) (lf 1138728) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 792728653582860428) (lf 139651399532616) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714443) (lf 7010429355525432049672) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 792723701350400036) (lf 2023651) (lf 2023651))) (node (node (lf 11879456909) (lf 123154362794048) (lf 11879456909) (lf 11879456909)) (node (lf 100617327796375) (lf 1035937872303685696) (lf 100617327796375) (lf 100617327796375)) (node (lf 1745097) (lf 936849886690279432) (lf 1745097) (lf 1745097)) (node (lf 1153061708850118846) (lf 936856486981271620) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 85232590957989897410068490) (lf 819738699360550936) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033730115) (lf 1103478675124649996) (lf 5033730115) (lf 5033730115)) (node (lf 17114603743) (lf 855785093665898508) (lf 17114603743) (lf 17114603743)) (lf 3457325)) (node (node (lf 125355869642884) (lf 1035953265466703912) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027399365) (lf 101166479269930) (lf 14027399365) (lf 14027399365)) (node (lf 66527500755017) (lf 8781388851895389683734) (lf 66527500755017) (lf 66527500755017)) (lf 3424613)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 9371783753541599313964) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162635) (lf 12349038696) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315497005) (lf 8191210135125922136086) (lf 7315497005) (lf 7315497005))) (node (node (lf 5167751181) (lf 12214951990) (lf 5167751181) (lf 5167751181)) (node (lf 12819226795) (lf 136354475212896) (lf 12819226795) (lf 12819226795)) (node (lf 123709085556881) (lf 6493947543058389352456) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114800375) (lf 936849888703545382) (lf 17114800375) (lf 17114800375))) (node (node (lf 5704458261) (lf 1117012563684425818) (lf 5704458261) (lf 5704458261)) (node (lf 11585104751532957909018) (lf 8412724213885960978504) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1794139) (lf 7674755336560062316552) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 936853183077679166) (lf 3211529) (lf 3211529))) (node (node (lf 6375596059) (lf 8486529178191163850776) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289283) (lf 1103496267847827476) (lf 117111747289283) (lf 117111747289283)) (node (lf 17248821457) (lf 675621314945531924) (lf 17248821457) (lf 17248821457)) (lf 3440961))) (node (node (node (lf 2483101701) (lf 116557292929035) (lf 2483101701) (lf 2483101701)) (node (lf 11611234467) (lf 123157516910646) (lf 11611234467) (lf 11611234467)) (node (lf 121509793849541) (lf 108859503738950) (lf 121509793849541) (lf 121509793849541)) (node (lf 17114718415) (lf 8781587010278994346006) (lf 17114718415) (lf 17114718415))) (node (node (lf 81605370723245044590002182) (lf 15033491552) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 1116992771199598646) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 8781388844198808289288) (lf 14698569875) (lf 14698569875)) (node (lf 17249018041) (lf 101166479114282) (lf 17249018041) (lf 17249018041))) (node (node (lf 10268893331) (lf 819738698689347608) (lf 10268893331) (lf 10268893331)) (node (lf 12685099180) (lf 9371981940512506298464) (lf 12685099180) (lf 12685099180)) (node (lf 999919527894007962) (lf 7453151215494289850380) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211543) (lf 999907975907491910) (lf 3211543) (lf 3211543))) (node (node (lf 6510092313) (lf 100059853537320) (lf 6510092313) (lf 6510092313)) (node (lf 56630151028807) (lf 1103472078994309146) (lf 56630151028807) (lf 56630151028807)) (node (lf 107598678058756990325784612) (lf 7305703368091958116372) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3391821))) (node (node (node (lf 1105927) (lf 981868290710913048) (lf 1105927) (lf 1105927)) (node (lf 11068532859376786243596) (lf 14630469696) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5302214727) (lf 828739306377019400) (lf 5302214727) (lf 5302214727)) (node (lf 1007735) (lf 6494001601647080685604) (lf 1007735) (lf 1007735))) (node (node (lf 1187857) (lf 1035927979182309430) (lf 1187857) (lf 1187857)) (node (lf 11437512780695877238806) (lf 8265042167208377647162) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826967) (lf 7674611221371986198536) (lf 1826967) (lf 1826967)) (node (lf 69826438225983) (lf 7674737344151785357360) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10268893333) (lf 102264782405656) (lf 10268893333) (lf 10268893333)) (node (lf 140200551833775) (lf 1103492968507588616) (lf 140200551833775) (lf 140200551833775)) (node (lf 14832804045) (lf 7305604284502109274124) (lf 14832804045) (lf 14832804045)) (lf 3162407)) (node (node (lf 8338730055520019054755) (lf 1144024264971190312) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453641) (lf 134701181108260) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805726941383) (lf 999880488116797460) (lf 135805726941383) (lf 135805726941383)) (lf 3440987))) (node (node (node (lf 684626317392527492) (lf 9060220968) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1433647) (lf 125358016593996) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 7674512142180183867400) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 7305766427282834440228) (lf 1859763) (lf 1859763))) (node (node (lf 14027202705) (lf 136348502523968) (lf 14027202705) (lf 14027202705)) (node (lf 7010591510958326464662) (lf 1008922871206674496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2040033) (lf 7305766411889671651336) (lf 2040033) (lf 2040033)) (node (lf 17249067257) (lf 909835988728627270) (lf 17249067257) (lf 17249067257))) (node (node (lf 837756402512576650) (lf 7379535382582227583000) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 14161584323) (lf 1103489670241091596) (lf 14161584323) (lf 14161584323)) (node (lf 17114587355) (lf 7305766414088694906892) (lf 17114587355) (lf 17114587355)) (lf 3260721)) (node (node (lf 56628003282983) (lf 100067101294636) (lf 56628003282983) (lf 56628003282983)) (node (lf 936859236700815496) (lf 134701583761450) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 66527500738601) (lf 8781397859094644441110) (lf 66527500738601) (lf 66527500738601)) (lf 3342697))))) (node (node (node (node (node (lf 548869) (lf 3342703) (lf 548869) (lf 548869)) (node (lf 88859811120682653817520134) (lf 119858310889516) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12175256455500754599946) (lf 1103490772168654896) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040878283) (lf 7305703369191469744150) (lf 16040878283) (lf 16040878283))) (node (node (lf 1138699) (lf 126452897726504) (lf 1138699) (lf 1138699)) (node (lf 3154468903) (lf 125358553464916) (lf 3154468903) (lf 3154468903)) (node (lf 12396576851988690042896) (lf 6272568599774962565128) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958565) (lf 936838889426518052) (lf 958565) (lf 958565))) (node (node (lf 10134659219) (lf 918844284475113544) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 1144039658134208576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101239497) (lf 7305793433487435923464) (lf 15101239497) (lf 15101239497)) (node (lf 3187075) (lf 111063023288394) (lf 3187075) (lf 3187075))) (node (node (lf 221197) (lf 7822320290746845429784) (lf 221197) (lf 221197)) (node (lf 14161633475) (lf 134699570495500) (lf 14161633475) (lf 14161633475)) (node (lf 9371954918371161129118) (lf 7453376395475658784780) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3522871))) (node (node (node (lf 1597575) (lf 3473789) (lf 1597575) (lf 1597575)) (node (lf 26940786647049) (lf 1008900880973955116) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388872717) (lf 1103503967247908926) (lf 44535388872717) (lf 44535388872717)) (node (lf 1648378493358686254) (lf 8781532967083465801750) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 774698310208405636) (lf 13422362631) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959783715651750) (lf 139653412798566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8265082710607389065360) (lf 7453178234893030866952) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2089207) (lf 7305793449980110340134) (lf 2089207) (lf 2089207))) (node (node (lf 116558434312338) (lf 1117015862219309152) (lf 116558434312338) (lf 116558434312338)) (node (lf 103916399583387) (lf 9150620998433449492552) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610379350227) (lf 1071931485487693832) (lf 122610379350227) (lf 122610379350227)) (node (lf 3178765) (lf 8781541999571487998020) (lf 3178765) (lf 3178765))) (node (node (lf 12819095707) (lf 524328) (lf 12819095707) (lf 12819095707)) (node (lf 125907571875973) (lf 1103472078725873686) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876195) (lf 7010456383720266088468) (lf 1876195) (lf 1876195)) (lf 3211591))) (node (node (node (lf 4630683653) (lf 774702707851493400) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 109963645616186) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 1103503968455868496) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718383) (lf 7305658335394219212826) (lf 17114718383) (lf 17114718383))) (node (node (lf 1695889) (lf 15435874311) (lf 1695889) (lf 1695889)) (node (lf 12550856883) (lf 9371846809433940754486) (lf 12550856883) (lf 12550856883)) (node (lf 12544308438262509764628) (lf 7231871349203642138632) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1007725) (lf 891806191687614506) (lf 1007725) (lf 1007725))) (node (node (lf 10671546515) (lf 1026904284635398168) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956063) (lf 1103463281693196296) (lf 69823350956063) (lf 69823350956063)) (node (lf 761947) (lf 828744804203675660) (lf 761947) (lf 761947)) (lf 3195163)) (node (node (lf 2885984291) (lf 109955995140136) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106338197510) (lf 134700510019610) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1099004218327990436) (lf 101165002719252) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3244369))) (node (node (node (lf 1122439) (lf 1116976279532273688) (lf 1122439) (lf 1122439)) (node (lf 95119232770189) (lf 17046683712) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 7674476113383164837896) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 8781397866791225835556) (lf 811091) (lf 811091))) (node (node (lf 139273) (lf 1008908580441292858) (lf 139273) (lf 139273)) (node (lf 105015777091751) (lf 9371972912422530613306) (lf 105015777091751) (lf 105015777091751)) (node (lf 14161600663) (lf 7305703361494888349704) (lf 14161600663) (lf 14161600663)) (node (lf 141304358953199) (lf 882809992917844030) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10268876937) (lf 119856968712216) (lf 10268876937) (lf 10268876937)) (node (lf 1144019321196232862) (lf 666609718516678668) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 69825364451359) (lf 828753600296828940) (lf 69825364451359) (lf 69825364451359)) (lf 3326247)) (node (node (lf 125905692565667) (lf 1117004865827602472) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874249) (lf 1103489671985922086) (lf 57729796874249) (lf 57729796874249)) (node (lf 1108016365720846502) (lf 8191048005539336503318) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3318163)))) (node (node (node (node (lf 286739) (lf 3408249) (lf 286739) (lf 286739)) (node (lf 127005875364007) (lf 136350985551916) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758980291) (lf 134702926594110) (lf 13758980291) (lf 13758980291)) (node (lf 15973761226) (lf 8781442895090918227990) (lf 15973761226) (lf 15973761226))) (node (node (lf 614411) (lf 139646432772107) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 123159932829786) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573325) (lf 7453160220494521352200) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007253) (lf 828759099599880230) (lf 2007253) (lf 2007253))) (node (node (lf 10403111059) (lf 954875280248963148) (lf 10403111059) (lf 10403111059)) (node (lf 136351858475160) (lf 7822338331533634011208) (lf 136351858475160) (lf 136351858475160)) (node (lf 14295834777) (lf 882780300735184904) (lf 14295834777) (lf 14295834777)) (node (lf 3318163) (lf 130854232637544) (lf 3318163) (lf 3318163))) (node (node (lf 1302559) (lf 8486403077401597247512) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 1103472078591655956) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510321745) (lf 936825695286984716) (lf 6510321745) (lf 6510321745)) (lf 3162431))) (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 10920940892388331929636) (lf 8265096202707324796972) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 100344237589254090412032012) (lf 1103503967650562116) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1958119) (lf 891795196571336726) (lf 1958119) (lf 1958119))) (node (node (lf 253969) (lf 13690830859) (lf 253969) (lf 253969)) (node (lf 35737416572945) (lf 8412553067204515938358) (lf 35737416572945) (lf 35737416572945)) (node (lf 14698586323) (lf 6493992579054663139336) (lf 14698586323) (lf 14698586323)) (node (lf 2023607) (lf 8781541983078813581350) (lf 2023607) (lf 2023607))) (node (node (lf 1237015) (lf 1144039658134208523) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 9371954907919625748556) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066955) (lf 6124985642184786214924) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162383) (lf 1071964470836527172) (lf 3162383) (lf 3162383))) (node (node (lf 14966841503) (lf 14630469672) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182341) (lf 1103486372377247766) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007363) (lf 7674539170375017906196) (lf 15504007363) (lf 15504007363)) (lf 3342663))) (node (node (node (lf 13221568645) (lf 10200743947) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 123157785346106) (lf 24741897609229) (lf 24741897609229)) (node (lf 990904631520952460) (lf 134706147213416) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040730801) (lf 8191210137324945391642) (lf 16040730801) (lf 16040730801))) (node (node (lf 1302663) (lf 16644137080) (lf 1302663) (lf 1302663)) (node (lf 12550824083) (lf 9372062982216054931510) (lf 12550824083) (lf 12550824083)) (node (lf 14295802005) (lf 8191102041038283653128) (lf 14295802005) (lf 14295802005)) (node (lf 2105565) (lf 891813893100847152) (lf 2105565) (lf 2105565))) (node (node (lf 1253401) (lf 94568200896536) (lf 1253401) (lf 1253401)) (node (lf 96114251527134608588390430) (lf 1103473177297993736) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6241820749) (lf 675616916899020812) (lf 6241820749) (lf 6241820749)) (lf 3326235)) (node (node (lf 12013838499) (lf 136347495432232) (lf 12013838499) (lf 12013838499)) (node (lf 15503843527) (lf 134702523777060) (lf 15503843527) (lf 15503843527)) (node (lf 61029942616103) (lf 7674737328758622568468) (lf 61029942616103) (lf 61029942616103)) (lf 3375445))) (node (node (node (lf 1122313) (lf 327687) (lf 1122313) (lf 1122313)) (node (lf 103915728511117) (lf 125357748158536) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040730831) (lf 6124985639985762959368) (lf 16040730831) (lf 16040730831)) (node (lf 2007267) (lf 7010555471708161441828) (lf 2007267) (lf 2007267))) (node (node (lf 663569) (lf 1144016569262653498) (lf 663569) (lf 663569)) (node (lf 135802102669479) (lf 918844280247222336) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577519767) (lf 882806691161735176) (lf 16577519767) (lf 16577519767)) (node (lf 140204310388927) (lf 999903583229689918) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1269787) (lf 136349643374616) (lf 1269787) (lf 1269787)) (node (lf 175926223028272) (lf 1103466580496564236) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321435) (lf 765688909446594572) (lf 15101321435) (lf 15101321435)) (lf 3244331)) (node (node (lf 1026915284114751620) (lf 1026943867054456872) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027399367) (lf 1103512761730449446) (lf 14027399367) (lf 14027399367)) (node (lf 66527500755045) (lf 7453223278585886048278) (lf 66527500755045) (lf 66527500755045)) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 1106053) (lf 1106053)) (node (lf 1035927981531652230) (lf 7379517379178834346028) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8043708269824413548682) (lf 134704134553680) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130857051963562) (lf 101165136936982) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1663115) (lf 1026915279751708683) (lf 1663115) (lf 1663115)) (node (lf 12819243183) (lf 139652607492186) (lf 12819243183) (lf 12819243183)) (node (lf 14027432137) (lf 8781325793804024987656) (lf 14027432137) (lf 14027432137)) (node (lf 8121147447) (lf 882806693175001126) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 1026937269984591883) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 8043735289215570313288) (lf 1531963) (lf 1531963)) (node (lf 16711950489) (lf 8191246156226359771144) (lf 16711950489) (lf 16711950489)) (node (lf 3547567) (lf 7674737351848366751806) (lf 3547567) (lf 3547567))) (node (node (lf 778271) (lf 8412634115505134338072) (lf 778271) (lf 778271)) (node (lf 97926090784102505085681668) (lf 1103486372243030036) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321425) (lf 7305586274501646270484) (lf 15101321425) (lf 15101321425)) (lf 3309887))) (node (node (node (lf 1089541) (lf 83571943604235) (lf 1089541) (lf 1089541)) (node (lf 10994520702000933650442) (lf 109963377180726) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912724082885) (lf 1103492972668338246) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718439) (lf 909809595080851478) (lf 17114718439) (lf 17114718439))) (node (node (lf 385055) (lf 14630469643) (lf 385055) (lf 385055)) (node (lf 11879702701) (lf 1008906378532094006) (lf 11879702701) (lf 11879702701)) (node (lf 1728707) (lf 7453223270889304653832) (lf 1728707) (lf 1728707)) (node (lf 206716307161204) (lf 7305703380186586021930) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10256632915856606773254) (lf 1144040758518464614) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 846779546229620890) (lf 9150611997831264501844) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 999920078253867162) (lf 7010429357724455305228) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293455) (lf 8781560015069509140550) (lf 3293455) (lf 3293455))) (node (node (lf 794649) (lf 16643981352) (lf 794649) (lf 794649)) (node (lf 8412670170696942895236) (lf 1103503964563554326) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731139018789) (lf 828753600833699860) (lf 57731139018789) (lf 57731139018789)) (lf 3260747))) (node (node (node (lf 11074183301) (lf 900803497686532120) (lf 11074183301) (lf 11074183301)) (node (lf 11068532859376786292772) (lf 13422362688) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436465223) (lf 6124949611188743929864) (lf 5436465223) (lf 5436465223)) (node (lf 15973613744) (lf 891797395594592282) (lf 15973613744) (lf 15973613744))) (node (node (lf 1695903) (lf 100064618348598) (lf 1695903) (lf 1695903)) (node (lf 11437260579116744491030) (lf 1035930175722225722) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1728663) (lf 7231889363602151653384) (lf 1728663) (lf 1728663)) (node (lf 1810621) (lf 7305793455477668479024) (lf 1810621) (lf 1810621))) (node (node (lf 1677893641) (lf 8264916047727113371672) (lf 1677893641) (lf 1677893641)) (node (lf 140200551866551) (lf 1103486371437723656) (lf 140200551866551) (lf 140200551866551)) (node (lf 14832853205) (lf 828747003226963980) (lf 14832853205) (lf 14832853205)) (lf 3277089)) (node (node (lf 15235080355) (lf 1026930672914726952) (lf 15235080355) (lf 15235080355)) (node (lf 57729259987013) (lf 1103492970386636836) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143526599) (lf 7674755343157132083220) (lf 131407143526599) (lf 131407143526599)) (lf 3490133))) (node (node (node (lf 79791760605864921497911300) (lf 100059182333963) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 846773498580123788) (lf 116561923440716) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14966972615) (lf 7231790284410349322248) (lf 14966972615) (lf 14966972615)) (node (lf 2023635) (lf 855785095276511268) (lf 2023635) (lf 2023635))) (node (node (lf 14026940557) (lf 125353654517824) (lf 14026940557) (lf 14026940557)) (node (lf 105015642742935) (lf 1144024264971190336) (lf 105015642742935) (lf 105015642742935)) (node (lf 2040021) (lf 999900281473581064) (lf 2040021) (lf 2040021)) (node (lf 1153061708849987774) (lf 999906881764573252) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 120407194820755) (lf 7379517368183718068248) (lf 120407194820755) (lf 120407194820755)) (node (lf 5033746499) (lf 134702523580428) (lf 5033746499) (lf 5033746499)) (node (lf 15101321375) (lf 891813890684928012) (lf 15101321375) (lf 15101321375)) (lf 3178801)) (node (node (lf 1368103) (lf 1117018059967332392) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 1103489672254357546) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500754985) (lf 6494001593950499291158) (lf 66527500754985) (lf 66527500754985)) (lf 3457381)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (node (lf 57727112241189) (lf 900814488306450476) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388921869) (lf 134706147819630) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 7305793441184017317910) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017446539126980612) (lf 12482723851) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452267) (lf 139653010145376) (lf 16040452267) (lf 16040452267)) (node (lf 14027432081) (lf 828747002958528520) (lf 14027432081) (lf 14027432081)) (node (lf 16712130791) (lf 999900283486847014) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108257235091) (lf 1026943867054456839) (lf 117108257235091) (lf 117108257235091)) (node (lf 11585104751532957843482) (lf 9150593976835685220424) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 52232909840411) (lf 8191264170624869285896) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 7453376426261984362564) (lf 3227913) (lf 3227913))) (node (node (lf 4228112407) (lf 9150620972045170425880) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311491) (lf 1103503964429336596) (lf 125907840311491) (lf 125907840311491)) (node (lf 1153045214564942032) (lf 8781325800401094754324) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3522881))) (node (node (node (lf 4630585349) (lf 123154362793995) (lf 4630585349) (lf 4630585349)) (node (lf 12550774955) (lf 125356540198966) (lf 12550774955) (lf 12550774955)) (node (lf 112713566560397) (lf 134703462809670) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718383) (lf 1071939182069088278) (lf 17114718383) (lf 17114718383))) (node (node (lf 1187979) (lf 15033171979) (lf 1187979) (lf 1187979)) (node (lf 3959873587) (lf 7527172402059630149686) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 6272640657369000624136) (lf 1744981) (lf 1744981)) (node (lf 1153058410315284664) (lf 7305766430581369323562) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 100615985504407) (lf 837753097467265048) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564735) (lf 9372063005305799114848) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 7674512144379207122956) (lf 1810525) (lf 1810525)) (node (lf 3227927) (lf 8781650087062056714310) (lf 3227927) (lf 3227927))) (node (node (lf 6510092305) (lf 1035927976698888232) (lf 6510092305) (lf 6510092305)) (node (lf 12027628456416746422278) (lf 134702523695130) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 107598678076773038304034852) (lf 792714905257377812) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3457357))) (node (node (node (lf 73735) (lf 1008889885857349639) (lf 73735) (lf 73735)) (node (lf 97318390292645) (lf 15033172032) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 7010393326728413020168) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 828753601907441700) (lf 974947) (lf 974947))) (node (node (lf 1140957193) (lf 1116992772475125814) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503480342) (lf 9371846811632964010042) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2023623) (lf 8191120055436793167880) (lf 2023623) (lf 2023623)) (node (lf 14093884496544902529118) (lf 891809490222497840) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 101715094462601) (lf 10201071640) (lf 101715094462601) (lf 101715094462601)) (node (lf 140200551833759) (lf 1103496267042521096) (lf 140200551833759) (lf 140200551833759)) (node (lf 1826911) (lf 6493992581253686394892) (lf 1826911) (lf 1826911)) (lf 3211559)) (node (node (lf 1351717) (lf 954875276826345512) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 1103512761596231716) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805726941351) (lf 1071938082557460500) (lf 135805726941351) (lf 135805726941351)) (lf 3162463))) (node (node (node (lf 7379382255801213173892) (lf 9328656424) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288719403) (lf 126457528238156) (lf 3288719403) (lf 3288719403)) (node (lf 53331750412361) (lf 8191020976244990836744) (lf 53331750412361) (lf 53331750412361)) (node (lf 1728691) (lf 7453376408669798318116) (lf 1728691) (lf 1728691))) (node (node (lf 936845489248239752) (lf 136348770959424) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 9076653869361651925158) (lf 1035951066443415616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843353) (lf 7453340364479616499720) (lf 1843353) (lf 1843353)) (node (lf 2105599) (lf 936857586492899398) (lf 2105599) (lf 2105599))) (node (node (lf 981871590588432522) (lf 9371783742546483036184) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235326147) (lf 1103490769752735756) (lf 15235326147) (lf 15235326147)) (node (lf 14967070879) (lf 7674701295563557027852) (lf 14967070879) (lf 14967070879)) (lf 3309873)) (node (node (lf 56628540153895) (lf 11543248940) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663051) (lf 1103512761998884906) (lf 1663051) (lf 1663051)) (node (lf 57731139051561) (lf 7305676347593705472022) (lf 57731139051561) (lf 57731139051561)) (lf 3162479))))))
set_option maxRecDepth 524288 in
private def p35014 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27a0acc31911aa23bc1a288e280fb056403e473380be02f402f873310161cfc8338130a14711e427850a1811a3ff283bcfe90e351cbe05e90770e5d427e3a387a6a13b0a941b34fc580b23f1284dc377080d3fee7fd80bc9fa30a1c7e8509981fa425284bc7a70f6720743d95095812a0a4c06d509380be02f4397881b0e3601dc00281f4a1230ae406d47a9817a1cbc399881b10161c6c3d48075000e0efa3d2c7a510361f0c245508f80d60a5406d508d87c61212845c49b0cb542160cd808b2109422606380d90575421e16a8764a10b0414841c2d51ff9420601c809e8e6f02f439b87e7100a18aa83fc71f0edd418e074845d20c541ee22a805f06ee41ea83ec05f20f70f741e0507981d2118c2e89062a0df41bc05e507790361f0c243507581ea196a839c05f07ba0f12838c49f01b541be399871f00ed1ce639c80bca0db1b742b6506b8dba0d42099c05f02aa04ca834c0c301aa0aea833c2d304213db62c68f6ca0cb1c7c3e35063845a0f7c386c05f0e19418638783c4a0bf1cbc05e41f583ea08124ddc343137541760b48122a0b7017c10e803d00e5416638f877aa0af0554073822105021d9282ac05f007e0f9403a505386da0ad2828c58d09153f6636e862a8ecb017c80487e70eca080c00780051fb1402602f87230e8640227fdcffb0411413e02f815502691e5640187948ea702f43a981c0a09b40143a447718fce1dc2825c1cd04ed1ebe3cc87ae8ebb1d7405e504980a6099c823c1cd03d51cc639880bc9edb02f42458f6d0e5d411614c8652a08703d415d4ff583963fd2820c71f0e5508ce18c82329f8f01ac7e3503f834e3f8281ec08d046540c63429030a0770d0c1b7478b90461e2a81cd0050ea91cb63e687990e5940de07a826d05753f6e04880f504da3f6a81ac29504211ad635a90338d96203c41188208ed320243b446b78d0a1ada38ac7150fad3f1e14a8fc6a0631a4c35a47db90461f6a817d0050edd40b6154902b8c3e1952408c813102140a639b80bca04f1a1434986b78d6e12ac2a1880f09861f4641187d0a04b126c32c502387ea196a810c5ef1eb9407e15f8349063920b6417882d1f69407623780daa03711ec2c3471181e61c4280cc06903560ba40a64fe3846a1db605e8fe30ed91dae40d876a8ec3202c3b0471f90161c7a80ac0630442405280bc06102653ff60308ffc8f1320bc3c447798eda1de41595015807601ca394c81d0e511c667e782b28dc71c64371500d8d0a1c647da5001903a1db27fdd0010ec13fe6031900c8ebb1cbc40d87268e2302447fc470f8f5e02f438887388e0f1d743b287070e1e1c6c3d68ffaa0271ccc05e470d817a1cbc39987070e1a1c6c3d48ffb9ff601da808c0bd07821ccc807c80b0f5140360e48204a0170ddc1e3500980e6000c0984779903a1de2803c09708d2036a801d00301793ffe7ff80bca00b202c39f50038e7e400640587329fff1cd47c081309ffb02f4399870d0e7e04da3bfc70f0efd3fee00383c08e77206c39d4ff98092029a7efc0611fbd3fde030803d01ce05547e6c073017a3f3438d4ff5854201ac17382108e97200c3a54ff3853a0d9a7eacfd50eb93fc60cc81309fdf0a841814fed90361d727f5c06700f91d1e40e87469fd3206c3d24fe7817a1ccc38687a9077d3f9605e87471fc720743984fe1852e0d9a3a9cfcd0ea53f7e0828fdd817a1ccc386873f02653f6e02980a68e831d0440187629fb304c40398fd78e763f5640d871a9fa71c3c3b241f58eca02f4387873683db07b400e81f48303024c0c04fd18392080a7e7c0bd0eee3f3640d872e9f97030c062836a9f9301ac1508fc783960842041c06701053f1626781289f8701ac15081cb04253f0606180c506cd3efe34986e11f7b3d4c3594fbb803e00cc0f54f69809e3da27aac6e10e3320b438c881f903e1b2a1b2c6931ea90d8e1b280d506c51e1e37f86370de91c5e38b87869f7307540eb86808e2b1c5440b4fb78d2a17d43594fb58d263eb27d0cfa10f111c4e40887130f3a0dba7d9c2a906dd3ec67bd80349f5f1a6c3714783905e1e0a7d6c6c10dc53eae23e86529f531a1435b4fa78ab21b623e9c8130fa53e9634e86f49f471f3c3ecc82f0fb13e86417880c9f3f0a741224f9d8ab210442244f9b8b22204440987ec9f331bf435f4f978d360d1416c4f95803600c41d94f93839e073419b4f91839a09941224f8f89d6139408c4f8d80ce03e403e4f8b8216048a2ccc3810b313e26091802f03e13e1e19d83368f1f206c3c74f8580da1aac1e84f838f563e0640187409eff033406980349efb1b2c3fa881310493dee0e781d10d013de6329865b05323dde23d80da9eeb156c2264f7388aa12223efc81b0fbd3dc62ad84509edf019c07c80809edb206c3e14599812e11c420b45958b32165436c4f63812e0dec7b14f6b88d601b41f4837907a13da603380fb07ee02027b3c06708d60fc41e84f6580ce03ec1fb807e9ec710dc23484169ec31b2c1b7882110461e6a7afc1d304893d7634286b50b76203c3f9c8230fe51dd636587751012209a7adc55b0db13d662f08f469eaf15042914f558d6a1b847a9c80d1ea320bc4164f4f822e05fa7a6c6850c021ae27a5c6850d2e1ada259c4b1096600d27a4c6c5057e0d0418d4f4783a60a6c10c422f83fe08ba359c6850d65) (ReplayFast.packedGroup 6 0x45e6030882b1f0604da393c73b0e4d45de141836d069945d634681f0a2e700fc074822d07ca01da8b8c5ad0c1d45be141836d20521e5c1a6516d81c6108c021873ea2d700fc1ec83c122d341dc03a5167809202a28b2c02302fd458e2bd84b50a6945860d2810f02f9457e0cf82d50261457625a85550ade14d28adc0e50086109c04f50d18492434283ec28703920c6416a907ca18f0fec0424f438b66431a798cf4308b2118c7984f439e86115c79951598bae1774340476d811a0a2418c876ca2af156c224515587be174403c91539faa08128a8d0b30765453e23583d0a0fb41f411b514d838a416c8a5cfd5040545261f9807ea28f11643f85145852e0aea8a1c6a70e0215d437b507980ae41e28a0c6450de5441607c9104a27f057c80c801b1fd544f62d385c2a27718c4309510580964412880c2870392023403191009f1b057c7c6513988b61cba89bc6510db144d606c84a6a26706bc1b051318aba1b62897c1d10b4e07c2896c297035e419a7bbc1af1eed44ae2d68614a2530dcc1df51278c66036a892c05b0765432e0d580692195448e85983b685f7081400983c085e70bec1798680a2430a042e786269eef0a947bb511f8b4e185277ec4e11df9447686b8072a2370fe4041511988d6129a88bc71b2029445613886d8a1af435c38d511386f20eca888c7f10e721c6c3d78077000e0efa887c6d10cb540e681c9016a21b1d9c3d783c2a217436411b51098de20da2880d0291fa61dc48805107859e048a882c1651fd543c68788360a20700940f5477984961de2880c203046e0b4c86c50ff8efe0ad287ecf7b03e543ee03b90f99faa3f4287bc71f00ed43d623c837907a142360cc908ca1e71a2c187507da0fa1dba878c2a50de543be2e890ed86e60f02875c6a70de543a6083814ca1cf06640829016a1cb128432d50e388f2036a870c4970cb5437e37882a506d11de613f8778a1bb3f443a08ff0a1b71cec7f850d9862e0d8286bc73b0265435607b84430155434e1bc83b6a1a309fc0e387798ef208d2859c37f06fa1a02852c0731fae3fc2375c2a50dd60da284dc7010d4e15d4379508d8e361cec80b508580963faa840c7631f0204da83ec7611fa141e6083815b024541b60aa8ff0a0c703dc053505f8d5e0c1a3c8d0010f21415e35782fe860b401409b42fd85fa19e41825053820a04da399c06b0e653f662338fd8a0a306747ef473f81121cfa0fac06303e93fee0318ffa8dc71b04371501f811e418a806c28120f11c1e03287069fef064c7fb4233811a08ca805c0eb21193efe22c90509f5f0a0c8294f89811e426a7abc46720d920be14690849057117c80548298d8240321b2c6c106c9208e02b8f889043064c859481d80da4292099c1930265206e0c990569027115c83e480b81124202404c6c5203d201e3608fbe900b1b047d7407780be01da039c05f00e501e602f807880eb017c03a407b80be01ea290c6c30a4116f634385bc8407018c101409f8112027a11ac08d046905d60458174878701941e143c180ca0f02201c08f08050efe03283be878f01941e343c580ca0f12103c063040d082e031820a840b018c102420980c6082209bc061026d04d60308134826301840984401811e1002202c08f0809131e34484c6898b1a2426244c38d12130a11bc08d046d101e04784068dbf1b0436f431b8d8a0c6a292c6c30a49148e361852290071b0c7ab43218d8a0c8218fc6c5063d0c76362831c8d731a1435c44c18d121302370c6c10dc11b9636086e48b7f1a1c2df45b98d0e16e22ddc6870b7501f6034807c8feb204c3fa47ff904620823dec8230f791dce41187728ea3208c3a84015901600523f8c81b20bd1ec640d87fe8f43206c3d8479f8f421e7a3c6c7a10f191fbe3f887ee8faf1fc43eb47c18fe21f023dfc8090f7d1fde40487f68ff320bc3fc47998f32201a3fec7990ff91fa63cc87e88f9b1e643e647e78fce20123fdc7e70ff51f9640187e48eaf200c3ab4709903a1c223d1c81d0f451d6e40e875a8d9720ac365482790521b2a410c8210d95209641386ca8e17209436540158e160052384c7090029433e18c819b05120d327e8c0631fa13fc608280611fe1433607980491fd540d603590349f3f02547cf4f998d163e627c5c0571f153e4604a8f90882f025c20b40ad812202b2055c0910155171634685c49eb301ac7ac421180d6084210cc06b043108560358214842701ac109421780d6085a122c09504893d7e04a8f5e87a301b41e8414d80d2053203fc06700fd021603380848153024405440a78122029a2e1c68d0b85172634685c88b8f1a342e344d18d1e1342040c06701011afe34586be9e9f024c7a7417f812605fa0bec09302f9060e04981829edf01347b74f4780d63d1a865c2a52039432663d818918c9431e2d88034a18b0884829501581d24052861c28301da0db415850c184360aca85fc7c3091142f62c390bb896a14ea85cc6310df31bfc37c50b7a0121e5e3f387968f771e643dd4f8d809a3e3203ec04b00f942d6237844ca167040c0a88130a16300c41dc50af812606a483350ad82d63e32855c033077140460e581f08e6b0f6c80840bd817a1cd440187e50ad11db63b682369ecb013c7b250a980ce013404050a78e6a02f2852c0fd08d6036a833c0fd0ebb11b406d473f8eba)) (q (ReplayFast.packedGroup 6 0x3e9c25352a78fde15342c8483586de1e7c41a52a5843633aa6c9c06d00d601a40aa81571b26365c2e88d9ca54705540ab8d988bd701b403586370bd523d61ef8e3a90ab141442a81b50376218242ac8f5036e2152950c223195d4a7e12f82ba916322c44264c719b7e31c41128db49cc701ac033929f2542398c1128cb8a54301ac033821f0456333294fc06b00ce348c758821d1d0d3e6634e8f98a53b088410e8e6ca53707d494cc013078d4a5e036806b252b16942f449038daa240a949c7210f560f741df800700e94a46305860d0bc945de0ca9176a51f3f5c09a528d850207d2383c70704094a2e0e29289851e081287bd0f70f8d4a1e02480f300fd446e027911a9eff3dfc1e8528588f20f428a0c6ff22814a0e2d685e4a50310fc93fc37b082d49f635486f4a4f70a140719012a4f33ee410852778806189c3f387b8a4eb147c0ba506b83460a4483550538332414a939c061034240a2938c4b707121a02937c5310b3149b6143820aa4d7067c09b52698ab210248b1526781e60202932c7990c4d489e9138626a4c70ebc02b85c6a4c325ac08e8a8691630474458525f901e1fcc2dc525d8c6e1a94379525b8d2a1aca92cc4ad24af1abc34052518c32494292ac04b0105494e25a8535077613c2928c3910bf616e28e2c3932389473e2d3911f239e183a927c411089d49362d285c2a39317142e1805b2391492e2d382390c21492630e809d086b20943df84348a4315042b08520a48f0e6c1d38034a163006c858425d8c360784156825ca48b0154056512b812e0254895524399863a5c1ec8e98a48307fc750523f8b4a0f2c2f45153a2a601da91ec6850a9a462291dcebd1af6092c76852398d421afa3c3c6a50f0d48de0659235805608426d1c55b1b4548ce30f86e0a46318bc32a4da59b4a061c69a522fa0720702916c0910032025401581f104f148ae048809504ed48a62308736a44f1f9c814492b925622142f78888925717dc2fe892aa44b236c18c91429c9721d40f088c49b47025c048849b0899236e46d818711b6024404a81851a61355625584c291bf025c049855711bd354e428811d1169237e257853a91b300e403948d59c96236446a80290192053428288de91ff02440498da10316354a46fc8df068223fa481d17504f1238641287f70b71236e0488095012635540c58da291b3392c46a88db120623841a188d892070d041a4890291b7236c725833f0d9e1a9c26e86f6a2ff11748bf52238b4a1a02910c279243b006401581f0a4371b143ff520f812e025489d4e4b8192032c1b08029029a02448a1815b241e024c72551438122024c6acd1431ab1236e46a8029019205340ae8163243a00a4064814d02ba485c46d48f38d2e486a46dc8d511b61a5c15f812f01960324048836111e60d0416d9143063a1e2c3c2521f8e2e0b6a90ec1730122024c6ab818b1b49486e16d8fa90e2f1c5c40c52198ac2148a90bc097012642ea90ac03900ea410440548d591de2352909d1c70981484631886589ab3369c0c58d58a28706140c38d3691df00a406481630299235647188d50192032c1b08091228623bc907c1871ae9450e0498e4b11df06ec1a0834511ce450c477520d8536074c109520b87ca08ac2db89d6a41341544f4cfd70261277e14a920293ab27a44ef839113a9481e0ec81db0d014816046827f2051480e0e58212a40311741bb83c7212e101a8ffc46106ee174c1e351fd8ba60f128fdc08f08be1fc28fcc22d1d4147de14681a3202547d60d391f3865a05f28f8c29304be24460e682449217013403f482d905a2032482c90b120a0e4c488490b872a0e3c485517b883e106c69c5169a2d20efa331c45707ba0b7e8bd83c485af0b5c33182dea3df13641c286f30bae0f428f6c057025147ae2f08218a3d3025414e80daa3cf3d8c69e51e5820604146954fdd80c23f7283fd07f2079478e0e4903ca3c3016c01a51df838e093c81e51dd8e021bca8edc4650b9a0f028ecc0d9018e084c00e8080877711c41dd4d9b9b3613646cb50038326400c09a47ed834e0cb414e83608fd70cb47cf46618a9216443f587ed0fa2204426384c307ae198435951d789e613ec1d940ab81ea02aa7d6c3491e963d4c7d651d58b4616ea8e9c7030d7d04b6084817c824f04b400d8126a3a30a741b451cf853e3e421ddc38107a10ec61d8801f0775473638186d8a39703dc05551c986f60eca8e3c7d7104d47163e887f30b72199c26051c38a9e0e5421951c1895e13428dfc343063d46f61d484d0a377050c8dcc6af09e146de357830086fb19ec2e285c300b60df41d951b5882245728d9c7050db146c611f8f86a35f169c30751ad8ab2104429a51ab8b52170a8d4c5ab0069469e3688652a34b1f5c40b8fa8a3471a4c7d451a18b5616a401a519f8cc63ea28cec4af0a69466e25a8536a1230adc848519986761b62292c5430a49465e31f80daa32b20447a551938cde18428c8c23f0c21463e11f8330a31b18c4329518b8c621bd28c4d0331f51461e4088fa8a30b11b425280da8a4b12ac292518380c61eb48078fd32026002c1025181811e11843f84e4f803607aa70ec5590a75379e02a80a886a30c641a84de39bc6066470e4de39bce378c0d08e4e9bcf067c0cd81a31bcd38760ce819b1c3945fe1bb83df22fb0f048bdd07700ed) (ReplayFast.packedGroup 6 0x86c946490f804e005c347868d076d2416482890f07222452330c5431aa90d961b28f2d0cc13cf626792aa9bbf133c6ef4f2d89e634926efc16925553776267816902490d961b288bc9ba333e41eb8cee9117373c03680671ba231e2330c66100da019c63c888b1b9e37461f38dd29b7f01b46c9cdab030e34ea445c3650cc201b46e88dd30b2e215449285f5111519861b283d301a6030403580690cc20f741ec83df1bb6372c6dd8d9d1bba165c41f84a7083210dc2218dd91a861174968803901be248c2e98c7f9bbe193c6df82210502364a490c22111051986330891989fa2152330c06700d631bc63f83650cc213fc4928c810ba2222e2fd892325aa2482330c0671116165c330488b80ce222c330d2bd18f90d96033858908fe0d9442a891918fa31fc445806700d631bc63f806d18f2162442a83d3004e005c27c84db19020f5c2e88c77076e4a5c33049338f56403c7c090130012405a445c3d301a60304253841900ce146c2ae91bd095a134421b8c7b00ce01ac637806d18f2320496885d1111624ca48cc58906ca01b4033891910c633c2789c61f00da01ac2e685ed126618044434d1187ae342a61ecd2707ae3442618d00f078d2466966836500ce05a467c83d300ce0d9423f806b19862154013801707ae174467784cf076e4b54330c9330cc22462494c5a50b89222e2fa85fb1251219e9528cd090cb05a418a486382d24b3241bd1810e350ef6146908686cb222c96e847f077a20dc035806d0bda187c1e9885500d24b5c0b4886307b24ba47548f2b1862193c2f583651db1218e42a806b00da17b430f80691e7230f47568e2f0c9e17ac76f836581d2088414081550326421c433836510d120de03683d310aa01a41f283df25ae05a47918e1f09b6055494b8862877b222c96e847f077a20dc1f283d310aa01b403492d702d2387c0aa88670bea219241bc06d00d238bc0358ead1e7a215402e816901ce05544328867106e496c34a880d102e3d443f785910a8221742be88691f6a1b7c3108d1a877b222c96e847f07a62154035806900ba0f641ef92e925d63aa46188f2d02d2039c0aa92a710ce20dc2e983bd1a363cbc78983650de221a2975c88b25ba0f4c42a92d6a54f4a9c49952e9a5ae3892445c47f07a6034c060806b11160f641ef8ddb1b7637746e584a7086e110c20c8dd91a86023c22e83770072037c96892e91bbe49de14785d324ed4ba60348d9d00d636ec3278dbf04420a044438d9380ba364c0c98fcca5a30ddc22e80d3019e172c2f585870a3a4b441e3488b87a62154036806b00d2009c00b8db91b2e374c1f282251b92222c44392d5076e13e40aa886390ce17ec431488b8bea222a973c06d1ba601ac6dc861f0b9e17b444352e5832634a296ec06d25ba4b8e6e192e187be371a96ec3d310aa01b496e851b099e4b7a953c6b9254e205a96fd2df07ca0f6478152df9de60f7c77c52dd89f2349296dc26b03d534960118017025511fe03680671a4a11fc67883e71e05357675d824b1d9d345e0c581851ab9120e39d813088ff345c1f18d2507a62154036806908fe120c96b81551c3d366e34686d8890711fc68b8d2500d2055c0aa8d9a88ff345c6928481090611fc1f3806d00d601a400b80251d5a38bc6e9810302661cf47c087290e42416c80a8e831dbe07ac123826d1016362a8dec4ad0aba46f296ac6ab252d216e34986de8bdb1aac2d685ec8b1f1044307447f9a2e0f8c1f38d2508fe1204241885502d2219c42c86b9101e20343e88f51106e046c23e80d1018201b4035806900ba163c263885b0d1e15742678f231c3e11447538d1b1e223ed443486ff0de21b6432c92c184de0aea68dc2d5051a400a68bcd2500ce01b468b92d508fe120c960814f02d231e4033806d00d232340c9810300d6332406880cf1fba0a3c143828d1a36336467e86f106ce0cb496cc18519494b56033806d011e022c6898ca50a624592960c3d310aa01b469280670a3601a464684811a320f8468392d718f2054443388590bf60ea44314d2587ba0f6c23f8481090611f41e9885501a6033c03580671a4a33e495d8cd12582146c0a792d50b0e1bfc32991650de232ac4178d04a5830f6c1ee806710aa0f4c1ea8d0f25ae320469292bb01a6033c96086ff0b0e054496a52c190aa349403383db07ba0f5468783d325764b5c640810300d6334423e80d3019e194c0c9815125824b5414685870de2341296ac3db07ba019c42a83d307aa343c96b8c8125764b5469252d782d2133c28d52d5832614740818185202e32ac39e85310f664b2c69045eb8d4a17aa969c1bb11f14b4684b8400a59f0d0c7da52cd8046005c09152cb86ee10027efc1991fbd45960679164a5930b547ff52c7a5864b16628818718d94b0e0c5818518a94b067ee84f9106d4afe036806719e20f6c67c52bd80da019c64083db18f145f6009800522f94aee036806900ce32541ed8c8ca5731c0c91c52b788320ee295ac06d256a0f741f18dc8a56b01b40338c7907aa31da957c06900ce4aba959c71b1fd20efa692c06d00ce349479e83e71a2d34961ee83db1a4945ae1b9916a9cc301b40358067199239841138e90a563416415952af9b2a31cc0348067191305446444d9582aa055c6ca5081a102082a956cc9102a231f2955c023002e04a2954c0d30182))) (q (q (ReplayFast.packedGroup 6 0xd9403686d10dae1aec2cf8c7d030a24841f388831cad33661438ff6924301b46c48bc31ca9220e2b791648d7720dc490836500da345c49086d70daa1b4463c83650d76336423f88831b96370a66cc06d030a3952490cc7900da01ac5e18c7d1b1235ac23f8cd9124235c26b0c0d1019e0c8c1b04cd980d601b46b580d10182220c15d821d04d6358263ec18b06c92f0e06780c10046005c79680a6906f033c0368069004620dc0c98191032a379470d8847106e064c63c836519b201a403683d301a603042538e2f07ca387c221818b1a9120de63c836507a6034c06780c100da008c5e184a718fa372441b8dd91b0615640bf8d16802b4014081882103f200526c1c15701ce00ec036805d0db244dc3258ddf07ca0894039871b031635c46c68d83050210dc8c08d869bbf062c6c54dd980da062c5bf483781a603041e984a700da110c21d8445106e30ac1f28c3e906f055c073803b00da017436c91370c9637641478ddf07ca089478f883700e5377e147815701ce01b402e8f351dbe460488b4dc981a603041e984a718f201b41b2806b031635ac2218ea707ca3ab263ecc7d06ca01b40358dc9031635aa6e4cc7d18f20d946ef806d044208741128dc91dbe09ac7414dc980da37246e28e709bbf055c073803b00da01a4039871b0e76062c6a48ddd820604ca63ec0d301820f4c5e184a718f20d94221843b18f9376679383e51e81372e06880c12581370e968806d1cc208747384bc38182005c5e1888b1b85365e2cd8d969b8731e41b2815701ce00ec3aa871f00e6062c6e14dc9802e440a6e2c0d101820aea6e1c06d00d635ac1128d8a9787162463c836502ae039c06880cf018201b401181c103162f0c68b817d19b20cec1918d7d06da0aec6b84cd9819e008c036836518f22f0c68b817f0aaa062c0368b7f1b2d2f0e0c280cf0182008c00b80a90ab6110c21d8c7d178645740bf4bc380da2f0c6cb4c7d8182005c053818502ae039c01d80cf00da01ac034805d004609a4138833b02fa394c7218e491ca2391c6f2837520b6040c61e871c98f3019c0368365031631e4631447f8b1a11fa63cc06700da01a464681930206054480b87430efe030400b80a7048e31f463c8cd898fb019c0368069191a064c0818151202e1cf4800806b1992033c0118287039240f418b817d25b131e60608017014e091c035806d00ce332463b8263196a339c10d828101da0aca63bc0c1002e099c0534c3d811a072438448638db60da2423c32302f91aee00b8025222a07aa1b2c06d00ce0d9435d884710c631f463c806b00d2019c2318dc318ee331c6458d0f02d206846e28ce50c9e4aac61e84f71e2537162e88223050203b48c183c7001a004c9464dc380ce008c00b83d720ba32026dfc55d095a134263ec8470d7601b40338dd119e1218e42386bb00da019c4318cf119de0f5467a48638d76211c4318c7c9b7b01b40338dbd1a0e34541f08d189b7b344468783d51a4536e61ea8ccc9b3b319c1ea8c6099d333941ea8ce898f3218c63c4d978b3a1b62688c3db1a2124161e9890498fb019c95a8c7c9a4b322c1eb8c949117126c054484791160f9442386bb00da4b7c03688631ba5327e16a881a98ff1aac2784c7b84a2027a445c06d0d76211c77988631b91211e35d806d25be1aec1ec83df108e05a46e548478d760f641ef92cd1b951aee1e980d30182009c00b86bb108e0ecc267888b07ba0f7c4308dda9117019c1e98027002e0ecc26780d301824af463e8861a3ae129a423cc9f0046005c6ee884706ca1aec43083df10c21064231806b00d2376c6dd8d9d086e110c6ec8d43011e0ddc01c80df11160f1c8ff8c7e91171e9c434c7b308052186033841908c6033c035805d004631f4637843718f60ddc64085d110561e9c3d984010a3a147c0bf8c6c908f1aec03383dd07b6320235dc06d0d76211c445485d8e721f3424448598fd215a2423cddf193d1c5638a86b88d77327c1e986bb1bbe166c0368067121e167436c80cf018201a40138023002e31e46cb8155093602a41d98d3b0a1636fc42c817d013a0cec42346bb87a601b464f83650abe034c0608069094e110421b8ddf1b2e37340d0845f0d76132429a84f900da01a46cb806718f2157c27881550d4e2174430856110d11aee03680d30182129c6ef84431a7601a42208027002e0edc69286bb252e494c8b28dbe9a4b019c0368c79011201a46cb806b1b72017428d814f25d636f43278dd31baa08949734c9f80da370c9788d2507a6370c1b28dc500ce009c00b83b3086e33cc20c8cf906ee019c0358cc308c6033c02e80230ba220ac3d387b30802147428f817f193d37161b284631a4a0f4c01380171b860ecc221843700d601a402e83df25c23c1c70b8ea11af6023c0d080df1b8a3b44975814f1e7937160358ea100d2385c0138017076610dc783805d0c9e3c3c955828f23fe053c4994dc380ce01b426792e318e5349603680671a4a133c6398dc307ba3712692c06725e6349467a83df1e113496979806707ba349463952f380da4bc66928dc2a5df19fc33c84f0a5db0344067870106d14bae074822105024ba63f88fdd0e36000c03952dd98720f8c61552d7839207d27fcc2871ff1453610e914ca5a30aa41108e60a54f0b4c1b452a5905a40c2796c33b02f935562118400922b) (ReplayFast.packedGroup 6 0x211e081806b00ce062c62b8c7718d10bae060801701520baa41ec19300d6019c6638ce51a1a0a0407684631fb90bae0698027082e1b544828d830b4e358429982eb05c21a023f5c10307a61fac1b983d7107a02e40599039202e1d0c3cb8869108e019c675484780d6019c4238cd090d3019c682484781a6033c060806700460db416a917703820c5c2c4818b030a05f4253843b18a91fae08183d301a603040338ce519f6064c076836d207207042c4818b1ae2129a2cdc1f9110620e441d8dbd029e0d94081806b00ce01742cd87eb08ba0ddc41e8cc719ca33ec140819301da4b2241ec047020601ac033805d032620f46718cc122be0b54146873d1ffe1c2461e80e1038a335462d9049195d20f6081806b00ce20f46628283106d20f608188608fd7019c41e459b83f2220c41c883b029e0d94081806b00ce0174012859b199634240c98373008e37243848c3d038a336c65b88470fd60614653484784ce062c632459b83f2220c1b280d1019e030402e801708ba0ddc2cd8847015210645e1836105a621a439e88209787030400b833b014d21860c98860906f064c41b4847819e008c4238d828b3b07ac2e3459b83f2220c41c883b1b7a053c1b283d301a603040338bc30b36129c227855922ca4b0a2cdc59b0b3a142c65c86d898c3062c6304cb980ce1a345ac844f12092f0e22e810300d6019c5e185971b2e2d845a78b5318ef06844304bc388ba0f4c06980c100ce129c2228bc3032632e463b80ed19d532e6035806719d60a046684c7788ba3f725e1c0d1019e01ac03383d71b0a331c67286d90ba2064c076822305021bfc9538ffa907731dc0478067107610ec41ecd0907ae348241dcbc307a6034c0608067094e20ec2858d97107a0e3c5ac4c778112019c63083d718d52f0e0458089011a033c03380231786315462c832702f92f0e045808f0182019c00b8bc3015210ec653483983f2220c6dc80671b7a33a40c9814f06ca040c02e8dc51a160dcc0238dc31072372461e8709031633740e28d9d18ee32e26e1c06706da34040338d0b008e0dcc0c98db9020601746e48c3d1b8633726e4c73d202d37160fc88831b72019c6de8ce9050203b40c9814f06ca040c060805d0046005c1ea845708fe37141b68cfb030a328c8fa8cd7011a062c42e8d9d083202a26e2c0ed032648ba6e1c067004606148fa8ca89b7b07e444183651b8636f2431c8630c5536e603580671b72331a6e1c3d301a603040338d850ca2370c36b859b2552129c8b284452585370e0338d85226e37140678067004609bc19d817d258536165b183d716b1222e06980c1004e005c253850b0765220e6e181f907be0f641b283d301a60304441859b094e11042228d849107370c0fc83df07b20d940a783d301a603046e488831116129c20c8dd118fa10ec6ec864f1e523cbc22e837724ed376663e8ed89ba30f7c1ec8d8507a6220c07383df121e37747c087210316416c6b991371b8a09ac6b1488b804e005c285888b1b0a126c1d94d8583163612445c0c1002e222a6e4cdc303f20f7c1ec836507a613fc0358dc91b97062c6b64d65831635926e4c0d30182129c03584431d51370e0fc83df07ba0d940a7806b1b863ac46e480e707ba00ec0818e632239372644183dd07be3b8c1368dc49b870f741ef818b1b1d360e03392c29ae310ec6304861850220de0768fdc83f71bfc36c401586ca046c9578067002a07ec95f8cf483f707e403381fb002a37420fdc36500ce005463e818b18b9005607381f907be0f74784806d25be0f4c0fc83df01a603040138017002a3c1c21b8860802b07e41ef883706ca01ac75090151da2416c73d80691c2e040c01d807300ba023c22e83771ae21cf44108193002a07ec8094d7180d63a8406880c100ba30f494f8ebc906f01b496f883706ca01a438d873b03f20f7470a8d6b8326351e0819016906f0d9403483d3121e034c0608d6b094e110c41b818b1a8d35ae1b280690b3a166c36c8837031606146a38bc31bc133660d09016906f20dc1b24c7d8182005c22180a898f331e41f183e51e7131e679083e71e4924861f28c2a9107040c63e447f8b1211fa41bc10321ad07e641b8c7906ca055c07380cf018201b403580690046005c0c5818503f23aac7158d891caa064c053817d048e0c5c4418fdb04c63a04762905b038a0a1c83f48838046033c0be831700d201b4715806b1d563b7449090150442421c38d8f170ed647d48f18ec483f331e4036806907ce38bc63c83e700da01ac756836518f20f9c441818b00da07e46c54c7da1ae405235dc559089907e6067802302fe1aec41b8c7906ca030400b80a9014e07e47ed826307ce0f8c0368d6b1ae210fc63e8e831d8e023c10e8cd89ae30f9c1f1806d1e4935ae036845908aa31f421f85311e4531f60368f3483f3064c01180cf02fa0c5c1f3815701ce01b44908d6b18fa07e422a8f349ad7248406080170152033c011817f0ab2064c0be831707c6055c073806d087e14c496e8ed71e461b64110881b0b1a116484382d303f23c44976883e98fb02340478ec31db60cb411090871e292486036802305020a341438ed323ea3ada0fcc0c1002e029c12381930206055c073803b00da01743f887311ffe1c6c8008073202a370c0fc8c77207a3ada441c18500da395a35dc83718f2)) (q (ReplayFast.packedGroup 6 0x95a99cc3090d7d4cde0f0893aa66b0e4c01350e380da438a999c7d326294cc60288128a65f0a8c93c532d8b864cae02d81eaa6533ea47a986e0a64f035c2535325896e47da7afc6851ebd1f7625b86808fa71f743e98026a64714641855321a48e170a8e8c33723a20cca98cc5a526314c7e31e84930ca54c761518210a63716942e35319879623d298bc38f004d3e6e7cd8fa8a62b12ac40153138286417a988c01d00660eca911c68d244548662559218a61f1a54553530d855a0dba985c2cd06614c2634986970d2a2b32983c6851ead4c161998335012a0b32981c093012a0cd2166c2cd059e00d2980c3310c121a0297fc68d03f54bf634682cd0b561a0241ac8350dc14a2637e9288a5f70a5432a52f981ea029a97bc54d0a8e2a3a97ac5fb138d4bce35683688d6b1a1435a52f18cfa0cc2976c2c71d6d4bae57d809d14512cc6349869516614b9e2d581e70b894b8e2a68553165d4b862a6855314f54b7e2a98a7ca5bb155c257805b00ae134296cc68b058e1a8c3404b338a8e153459947138e261aca969c61f05521962968c2c706714b3630d87fea5931f9c3d652c180b60eda95fc11d12e14af633c867d0bc94aee3fd87ac8ff31fe440650218b461a5481052b58d2a29028d4c5c90b8a0eb48d44fb3867e3eca57ec54d15f94116822865aa4471abc91152138d12484a957c49b0b3d4aae0dd92a9836a25a294bc4970ca54a4e24d8652a5131a74379527b8d0a462293bc61f24eb0aa432b43898066007c1c4526d8e06194a933c0fd05751f0625086528eeb1dd412d459d813a209c3e0843287130e241bd859ca4bf014c054525b8bde496a92ec46908ea196292cc4bd02f614da8e3d1c7098d37466e886f6a49f3e1c19881a702fd3df67be85baa4931694920c6ab0d0148be30085f513e947f61308658a3ef1a9c34051878d26461a7d2c6fd1f4923c600a88f0a3df069c1b351eb81f602028f1c315179d473634d83450dc145f61c4837b0b8545e60ed81cd0b89459e0d2810f02fd45962828126a2bb1a7c2f2515594ae0d1451b511d8956148288bc035059e445625c8680a20719ec27850f7897205248dc50e58cf6052408c50d78292430e25c8118a10f1584952507f80b607c282ec68b23991ade08e86b6a09b007c0f850398e0a167a819d1a5098d20b64168fa8a0070eb40f485c69f7f1a143448a8a9f7b01848014faf8d821ffc4079030915300544544fad87f205b27d2c69d0ded3d7e360869323113d5e81986b89e7b1a4c34b8a429e6b154c9244f2f89be47ba796c69b1f593ca611291548edb066c3b6447f8bde11fa792c0eb25253c8e044927a9e4317dc9204f1f81e20ad2789c06323ed198e0758662997306848bc435185120d4263dc47d197101060208c7a9a230f7c6884f11833a49d276cc559249d3ade34792589d5311948fe4ea78e0a4392119c2890465398e0778fbe9cc303b47d74e5188ba3e22724c1a31ead20ae032882a9b3b07546ce492588aa2492491c1a91245166e0d4859a9c8f0a8c8f54e43868a2012712c1af21bd208603088209017037c4054e1f8dfe497270dc04924cd379637e8fa49bc30a6c7af4ddf8ba61c1a6eed0f71f7d376623d829f01b5374633c83309b93072c1084dc5858e0bfa6e1c5f303c2186c8ea4dbd852a085a6dcc02f003607c23d4c7a9000200348b44d9d85c608526c2c1cb0429360e3f88d71801a0efa103d17d040d358633e85e89a9f169c2e24d2582aa0ef2690c0e90e0d343633f83029a173f5c03a4ceb8492430a383d17d0e0d33a623d81af0de2161a672c1c924d9338e2be919a99ab015c0954cb987ba31e2657c6ad0b4a179263ecc6b18ef062c64049d3872a0e4c4e94c6782c20fec9434c6181e6459a0f7c1cd03dd316e2578536987b06a40964bc38d263ef436f492586ea106c200492388e614c42c34915821e4062482c01f024523d635585e4911706ac1b4488383960862430c23f04e5211e14a8212907f41340ba483d80aa029a41dd00f077d1d5630c85b888ff1a542d1925f0d6510be2a5842e86cb18647ae41f98ba64a2200ac01503f20d943aa83df08fe01a441d447f87b20f7c034847f18fa38923aac01506ca01a4033883d00ce005403481f90eaa019c0348c7d1a4920f60c58c529077062c6a74755a576324223fc06907ba23d2175c55d09a1009e2a184ab098100560138015062a009c27b88b106c9034e36f8f531f5101760e28914804f07e41b2888301a6009c17583db00d6019c66884ff03f20d9444180d3004e0bac1ed8457029e040c02e8505032603bc23f9017107e24948028d1b1fba1d5414081c10e261ae2175c18b029e040c035806705d631f46328c57011e117441d886118b520ee1e9888b00ce01ac63e8c5700da31ac327849b0ba217b4969892285d7053c081806b00ce3474666845d06ee064c80b87450f5e0f1c2e88d22804f034c1e98027002e0bac27c83b2907318bc2f642eb87a6034c1758365087e062c44181f900ce319c1ed8c6a8b3714c40bf42eb886e222a069c883002a0d940fc83d301a603040338dbd1072166c17584a7087631841e980d30182129c21d806707ae062c63547eb8ce219b427842eb829e20ec3f581030b2e142c41e8847120a0bac3468d96908f019c21d884708c6062c634484780ce211c434c18b18b5) (q (ReplayFast.packedGroup 6 0x512ea248227289551d634785570db13796944912d1bc951ce2b0885aa8e3014c8e5546f86920afc18d546d847e0cd4198867d022a166c30a546b8d1225929d6c5ad275951a621d805123950436084810d0a6d455e24d9156a8cf18bc8b84d578316355a56bc5d1285d2aee5858ad706922aea6efc4651bbd519606f8076a8c706540778738a8c31a242a887fea8bf06140c58b6e9ab706140c58d5a9b433684697545d803e02026d0c1871b41355e0c28d569b63350c0c38db0a8b7078455149fd947e07844fe5235a46a036a6b6c22d044235b2a24c03d28915166116807aa8af00f403a53df84424f7aa2ac21704260bbc7dc54538b4e4e748335451a40e0912a27c47324fd51361bf83b4a8974164158475385061d4aa24c22700e5511e11285d10e0d51161bb845d0781510e01c8074a87b05f400d943ca8830afc18e543f835205f2636cd9102aa31b27e7c5c128413c7e1428fcf1e3d50f601883b4a87734dc6948d2b1a5e41f4698543982a234d2a1bc27f0569431e07d90c6a86b01342e181f0a867074c14d82108253012c094543181fa0fc404047fd8b9e4a2c3b387fd0c0550be8c183c1285b003400981f49337266c58181b71305266e0dd81b513354b26964862685bb018403182dc8bab17bc2ea542b88223872a14c5550ae214daa13c2a3042d50962ab8ce291070a8c441542388aa121aa10c05b03e5507e2398416a83b16b42f3541ba4ba18cc3075419882a14d27d7c6850aa63ebaa0bc05b272550562e985cf1e0534861408d20a0df017c837486d812a024413a886ca82706846a3475d81f6019c0d7875ca823025414d80daa81f11741bb83bea81b09140ed860ea817043c2cd5409834204daa03c0f708d210ec054801f082d50162d38610a80718c432a54018c62184262dc55718b54ffe0748076a7fb1c8403a53fb8b5a46429fcc6a111f94fde1ff860ea7eb0afc16c53f382de20229f8c3d91e554fbe1d285c2a7db0afc1a082d8a7d718c48d753e980da01ac03486ad27724f9e33e8306a31f0cec8c753e5a32208fc97853e38bc22ba2792c4571e493c7e1428f1e86a3066c1a84d6b82a235aa798c55f1e610d6637f835896671544599486186762182020c0e3008132262aa8c889fb30a447ec4d1b80c6346a914c08f24513ffe0308ffea2df06548b7505181164142499c06112654f861f1803f00e94f7e3b1872100e60014102516982aa3c941ee8f81026600440019168a7bb022c7ef53db809a3ec2966c6872599471e34491c6a7b3012c03f53d7a6821e1a9eac0590765465e31e9196a7a7158440253d1809e020a9e7c091012e113a9e6c093012e14ea9e5c14906054f269bc9384a78f19dc33c8118a78b16a41d085c2a78717242e285a907654f0633e867506014efe2ef868092e70d0c4b953bd835e0d9a9ddc1a901b54ee635685e8959f2b3c58653b78b5617129dac25f0cb11f7635787dca23b2a140138a8e8fa71f4c88e53b38c6a4e7432c4d958bee2bd2644c56f233531ce6ca8c8918e54ec627f8314944b009c51253af874212c426853ad8c5e184288ac6ab22293bde6f093589dcf024c04a8336912b0d0c98648499dce3bdc36e8efa80e32124436807111294e4e04b9392a757161c49193a9835e0cca9d3c6d10ca9284e1a2834314254e961a1831ca74702fc06582baa6270bfc989831493f718042fa89faa7434de492bc4b524ad4e7e85e8538a73b0a4c14c8610a737169c494862f23e218429ccc29304894c9e0619326a6ff169c2e2937f272f016c2e1532d8cfa073c9965395834a043c0a64e4f805e393a9c9c37b00694e463428faea71f405c9c6c0090fe13cc622f8f30a6f70e1c20b529d85fe058c1834aed8542084a567caed06822b3a90fc5a7235e18540e69382957b18bc8d74ab38cb64dec32a49dd8d26487c8d149d18d5a4de434049c595662af24e1c3431555270659485f713b926f64e089c5068227424ddc9c3137626f210dc21b19624a7472f538b8606044c340538987b60f9c678538789a6136c7bd53858d5e44529c1c615270318d4122537f8b4e185482385c49463009c51851898d0a4c248c4537985924de29b1c06b01a24d8a86ac05521a94df61728680a6d7138c26b86808437086c9b5537b88de129a9bcc2cb00694ca623684a693870d141a489c295d30a8c10946e58d264ca236fc6df0dca1a6457483431611034e34980d2957b2b641a48abc8437089c10d8cc2a6ef33e476882211d414dd635784b905961a029b9c5f513514dc62af8bc2a0bf33a42c381ad20bd4dbe8dd851aa6db0d0c18d497f868225fa9b5ce8f253a33823d4c0650f512ace1a2834315654da60a591b8a6bf042c0868680a6474c8c35f44b7a6be3a3c1128ce0871712dc1c5536791fa4d9643e85f711f13e5e0ff8f968edb07243b6536380d2033c1b382fca6c315dc0a584f0a61f1acc818930ea6bf088c1168cc2a6bb07fc519535b8dde1a029acc6ab0bcd4d5e06280c306d14d5618a8302a6a70a5c1b45351868a0dba9a7c5751c3d12762af903886b30d6431f86f4891f127424780daa69b0e74268534b8cd6148a3acc7cd0eb14d26077872e905b1a4c4165347829e0c4a9a2c369054a0a842f653438ee61e6a9a0c6ff0c6e387c32a912d0ca54cfe37f86f4a67b1bfc93e49f18bde17f44f8533b855a) (ReplayFast.packedGroup 6 0x333a0f9c09b019603240f987b5126e23b41b388fb0686032c00c802b042622240f88cc5043e32ca3dac1f3013622142e887b50be6032c064802b06ce084c448887b250633123dac0cb019200ac49888eb06ce23dc1a18213198907ce0ac809b110a032c00c80950056024c1638f8703e6232c2e887b51132392c1098cac8f6b17cc43a4527a54232b20acc09b110a483c0ac85d1126e237406580c90122024c1b488fb068a317c0c38ca082b3032c0158219019202540498cbf1932142433e8369198a0ce40ac4401812632640cc809719960ddc22e802d0032147c2b687e30fc2403c3d983bf08020f4c1eb8419076a331a284c097012a185204dc0cb01921a9404d92f30a4e1ed4284812f220617a404d86a5196a474c35285270f6a24b449c891d111a17fc486947f124e158467b4527812e024ca6286a501361edc06680cb0192008405f8097012642f4a5986d70a4e1aac06580c90f7219f477383668f73032c01585e9290a1a023dbc0970126155429d86770cf617a465a947f0e0a1afc496888d0bfe2432284c5cb110a142426e87b511be147404b8c8f06ee11740488c53005a006404984b5078e38743d383b90f66355464547b58d4a221406680c9005a00642c3882b09e613ec2cb83b71a222432284c09b0d4a025c04a80930a12326c66d8c8719be147c3db45098a121a9404d80c90f6a4d1404b82e919e51ed6352809b110a1ed43dbc0c9268a025c04986ad05d20bdc9dc867b0a7a474c48e47b586ee11742e580cb0192024c1e387ad1fa60da416982f719ca326428f8cce8a1322142848c928a27133c1db4509812e323c1bb80931906118c28f85cb080e118c61887b481371a942e5888500ca025c0488087005a006404a8093119e238c47388ef0a12144c6f188231906314c6438c93191e147c144846306ee1cd4648809b080210642118c8b07ea0ed204dc28906321ee43db87bb0ee21d2c39c8f110136003c119473580ca039439a4907a01e0f02289c509019a00b406480bf012e024400c8095012620ac46f8c6918aa316466d8513217a156428084a707724b4466e4513812a025c66d809118b200b400c8513076e165c4838cd698ab20ac46f85cb012e0244016801901260a2418c8c55194e31d428983b70b2e328c483c44b1a22241a63ac093012e329c1bb845d1056019406680c9017e021c85e85590a02129c1e38ca90f5e518a634c82b11be033401680c9004202fc04b8019012631a485e86d70ab2140498284a7077234444724c6991be025c0168019012a024c2898555076e14ec2cb867f1a220ce4472482b819a032427e85869047238c284819f0b96019404b8091010e02544118d1f18d2337c22e82891056403c07090129057025c68f837708ba0f1a411c5cb012e00b400c80950126118c4158ca719b60c641448823078e0f141b983d31a12319627b83b69047024c04b8ca7020a025466d809118ca1e9c3d590011f02477c66c8cb72192053c411482b8b960244049882b0f4e1d1c64e8c7518aa0c640828f10993b20ac3d587e51f02118c0cf80950126326c082851f20a644ac1a4856c98eb172c415900f08c6067c032808701260a2463a901301c6039464e8ca9246e193c2f645098b96025c0498cff1942142463a8d028a13025c67f809118be00b400c94c30a2614241db85971a2233ec22589078846241aa61c09719fe024462f80cd005a032405f8019012642f42c3855911be140425383b91a024b46688841f120d31d628f920091cf1a7c8e948e38d3e474c049809525a20c2463a88d3250623ac43d885311c617fc4728513037a239a941c343114931d60488c5f005200640c5812318e90cd604a809306760cd2895c0950126326c66f909f9056427c7884885a2562212352c6a50c6e4a0a65ac0cb01920b9c1b44885a986531c44285f30be214044404885819600640158cb51109531e49685f3111951fe01680190942368ca3f83fca98b12d429e54c39112032c00c802b196b084c664821f03e232d28fec6d10c6247f4a004ae38a9a1544571543f806212ec70e943f0a6908ee19d94c104764c2aa60c03502f64c12a5fc5a7006208fc1679191223e3e1c23a817b082d52f604a8097223d52ee11f833b10c209e407a80a8a97315f487554b78a9a1ffaa58cb6329623122388c2630e2152d634a896ca0834104405549d87ca0f9c1ef8c2d293a30e2a59c6d3217a024c06d54b187ba30faa57c1cb27c552b61868c1aa95726c454c81e1141152a60c58b7ca94f062c5bb54a583162db2a51c68d009a07c40e681ed0daa386c7b78276a943062c5c3549fa0ee503aa4ec05b2921526e38d8072a93310fc1dc54978886379a9f0c0eb27c152563458a72a283160c8a05493809e434aa48c68d0d1e434aa47c0d70d9a11b47bc48d58ce61b5477388d4a91b0fc470d4f1f81e23c7aa45c69b0d820d247aa526d8b5a18426f2c6310dfa49b46f28654a913509c6de8654a90f387461ecc3d0a6952161788210a90718dc3529481879617929e4d3c900694fd635385850ded4ea61a486970bee32ec38b90309d2706a49d44e658d4a19042f34cbb83fe4fd2433ce6510ce32ea732ce650442087473a4e659cca089c749547f8772141c1da547d80be01840328c8ca8f7017c074827f214d51e614a82ed042e1aaca3bc4d724f1))))) (q (q (q (ReplayFast.packedGroup 6 0x6bc0d48d01195213dc3f08ccd0ba20a3416a90530e861d147e987af19ca082c66e80130c160f1c22e8d1c90eb1c0c329862f09b2133444084c907b60f7c32d882310ea18cc82289190f6e1a2c27b80db21221f8407a8ccd0ba213f443c858700b614746a792010762104468e488189ba1364266888107be0f6c648488189ba1364266888107ba3252264c9190e06194c319865b09b21334411887511020f743db868b099234147bb81af057203d427b8c6b10f2016463b44c98e06194c31784d9099a22041ee88230cb6411444482d519a2132467c488989b2133444083dd19f21c0c32d86530c5e136426689190c664114411887511020f740c980ef08ae01943db868b09923344146882f195606a427b80db212203d46358879011201648098c81200a2082440c9190e06194c822865b0c5e208c43a8d2301ce3c244408f791eee06b40d48f1d1c76396c0aa88891fe23e0439081871b1e40dc743905b09923ac2444c2d305aa522475848818e06196c329863310461edc34580c3057203d427b8d8f10f201640c58dda9047136426688231a2221fc79583d91a4521fe1ee83d51a1d208e381865b09b213342c988231e120f5477c482387ae0f6c77a459381f205ac04244cd899a246438186530c66411432d85931a3231e443a87b71046424427b887501b603d46c5868b10f201640c58dd290f321e46a7938703d521e61d883b706f63dd435d858690eb006401694bd18c9208e26685931a3231e438186530c5e411432d81ad035e06a47178e571e0613244118eac89931a2c3f084c928a9208e41181871b15208e78c90371d0641a41318ec7043a41f22c9c4cd0e06196c07c808502d63c0a266c7030cb61334411859310af03e4429c04f0101164e0b58592904703e404245939de60f8477f44cd8e06194c31990450cb6008431787b7104634541f08d07099a13f40778587035213dc65287e11992215c22a8d13250221d2266c7030f6e196c32990450c6618bc68a8919099a164c29881a921223de407a84f7089a4dfc1d84593a176104430384f70a5747241d844cd81de13342c988530fc2344c664845510ae156429583b1194a353c7ed8875830e318a42bc58719d206b40d48cfd191a20bc65248238e06194c31990450cb618bc3db868b18f20f9c07388230db213342c987e11d56089442b858719d2063c0d68f171a4a38aa42bc5590a560ec472a8d4f1fb6061c6c44853887a14a4a27482387ce31e427b86d70e06196c41183b110ae0edc1bf837b089a1854134885290af016402a8dcf03163622429c3b1076e0dec97c844c908b0edc019942090471c0c3458d4f00b6208c32d92db1a9d208e9c38d4e8fc3277c6a787e10432007401983b68fc31a2c35186bf0426367400e91228f6f1c0c90786311bca4a24329859710a91c3e25692408a1b1a147b04021a97a0082261c4ab023a130a010c095275a00820f9c6931ea90086495802103e5049637f929680e30334064809701264e7a010c021005a00a400c802b00e214047bf40718a0a13dc34f91d30e1e006401481251aa6236c3db80bf00fe032401080cb012e0244043809306160b4c03882bb0f72138426c8e1f06ce378c3f080e70a1a34a469e8d411a6e47940aa845f0e6b0a247ff450d819603241b380931336061c6d388a50a1a0d0c42940718616006401481251aa6236c3db80bf00fe0084048802b012601c40f884d524460b8c43a92c5080308941168db480e3006405f807f0122025413a87e100e21cd420047e18122024c96247b78796008239ac24f049636ca387c4fd03e51a7610885e683e707cc446450d80de055c636409b87be31e2010c09b012200a400c80950056024c46780210d461a7411287b70e1e48ac381905d04f21afc0f8830902461cd42868d531b41143634e822500421a8c3db870f24561c0c35f8309003200a4091905d00560254048827903e21cd447f8823252a1f8404988df0a1a1e440b983df12111cd600c80290246032c41180970122021c015809304260bb417385cb195e493432784cd1aa6228446d92251a5636b46d38daf1b56364422e8377033e0a2439a470f8d3a008405f80cb057608ac116805f012e02440438019012a00ac04981eb111239b47398e411ce2357c734821305da0b9c22e837707be037c2e58deb1cde0f040cc82890e1d1ede01086a30da21afc18488a5003200a4091809101261e441ef81b50a02215a37ecd970cb51a7601086a323a60c2442281b510fd008606580c92572008443f88790f6e1a741b48891068a450a34ed2b900421edc04880930d3a1bf4991888107be1e423dbc1690615008611292b90042032406680bf019648d40488093061605a43db4889819602fc00c802b057607ac442c225045a08ac72e41f3812a52f40f9892c90f7403ca07409ba97a026a411c2c71dcd1f86476887b0bf2140447247b9812a024c1638f868f6f23fc0c28da08f6b35746bb47919a2e364a28cc6791ac1100604880951a6234b41248d3286a334b42db8d388137026c1a880bf0032020428c8fea86a324b404a888d03e717cc9d6893482b305ac7f5409b83e6056404d88851196531c2e685d10db60b4c06580910032025401580931f32084c0f88cad197e326462b8cd3038e093c2008cc506a21e4411944018db60ba43788c850802) (ReplayFast.packedGroup 6 0x2e7c1158ddc8d3b008c01486730d9a19c47bc81ad03520462216c72d090d0bfe33686730d160bfc18a813f060d10ae01d8b8e80870ae41e988e5008610ac2168c49185a30e41ef885316bd10b64728043085610b41e9866f0cda19cc36a864f0bca1a746198c2b07be2d642c990c71c36058439383028d3b19bc215866d0c9e17944728043085a0f4c34686d50d161a3c15c890f07623da4248844309361a7418a872711d6025484a813f07a619b4339868b0d1e19c4183912d26dd23ae34686d50d1e09e447b92c08e4f48344ef82788d3b304c60d83df16a910b6345830d121a304c6088c1707be3da45aa442b80860f4c337866d0d160adc216864f08560c3460894911ed6007434e442d923223bc02188e507a61b4c34686d50d9a1a3c3298b5f185a52741d888ed11d510ae02183d312060adc48c8021103a193c477806d00860f4c337866d0daa0ae4123842d16b2249ca488f6b0286016c9eb842b0bcd10b615b89190042207448c818f05a623bc02188e507a60adc0a586830e4e10b409a492b862a46da48cc04311ca0f4c346866f0d1e30cc62483b10c9e10dc307404391ca19bc345804307ca3124327892b062a05a45d0818b12322e1a495c043123b0f9460d404391ca0f4c337866d0ce61b5415c804318922d8c486864f2946386c04288ef0bca09e4906859302c20c0a021c68b07ae010c1868c1311de2d52021c3d711ca0f4c337866d0ce61b540218c3916b6431c32788672946386c0b085e50606483413c404385a6008447282b711de2d7c327881d123a249c09f8042924f1a2c18a8b54923b19bc48cc2630c21243634594ac920723944768e1b04da098c15b8bf717a62d646168c33011a08ac3278c350516138426c8727185e119c7fb48f78066007c48147278d1a19bc33686cd0d161a3c5da8bb109b2193c7b583b1292223b437985e70936007402d80590a36084447b8b8a8d071a2c0a78155062a2eb2216cf810e4223bc47283d30d0610b413688ed17a600f411580e700e51a0e7c087210d1a1a2c06f803900e617fc3008aa2885b0324036868d0cde19b436a868b0d1e0ae41238b7d17063dac1d894910c9e4f5c2f3849b00b6146c215c72704f1010e0a7818f11de10ac09a8043170e0f945a2442b96920f945dc404380860e3447783d30d1a1a2c3478683048e1cf439488ff121a10b4215838f07222cdc4ea860116863d5a486c0e1013d23fe3a187e70e7a1ca4369824708321144227809f1016193c1dd80b101662d9447dc5cb0c4d1c9ea1982d3031e053c47b84ff2232106447d949100b22d1c5b48727171523ee5be8b5917621c9e4058727026923de26c811b02da0b9c0c58b71168a2e245b68b8516f208ac23382910dba223c7fb48ef856e0f4c47282b90daa386ca51827911de164c60b48ef8102007c00c80850cde19b4327881d229e05042f3943311cf020400d804b1c3619b43398593060247d4a2f8b9491cb0f4c47283e107c62d8c2c98c1a91cb0f4c4728e1b11ce23b461983e716b123b602a949091cf11f4a5883db07ce2d6a472c6cd08fa194c1e986d30d1a1b5434788e707622394475c44d0c1609e2473c3d318660f9c5ac859318212396369868d0d1e0ec402d844d06f60eda471c68f029e049c18a81571729222614586288d3f1a7c442c62f283921d67ee8933105700441df45958b2a39ec750821d19f116562ca8225043e32c22cace5f0456330a264cf87034e0cc2200c4b726ed0c8e381868b099213dc19186d90b2a1a8435f850510561954442887511c6219c200486992e625d2200c127080221a463e8dcb04422222434c869044a08b46b2486990d2088c0c58c5691c71a2c26483230b2a14144674899a65a07b243ac0f7088a4ca2415c7b709920c8c381868b0b2a1a8436c850509ba134c35f846d1232193c07e93290ab210e4415858728ce183c89680d510ea226246fc21f044a32f246ec61b0726289246dc343068a2ab2191c505064613242cb88cf9142232e0db81b5139122864a281bb1281226633e8307061522462c3807101b5221638186bf0c6a18bc26988758d165152191c4c90e061a8435f868b0646221432a86350c5e21d2442c68b01fa0a5415d8261275a21d626994548647132438186a10d7e219c2cb846d12321edc191864f01fa4ca428284dd10ea41a42c390950822184a43ac2610c22184c185867d012e44b4183486782d6431a191c7030d421afc19184cd8a0a0c2a200cc71080232041108dba86471c0c35086bf0caa18bc43384c90b2e1b5c27b846d12321edc18484d309ba2214253932701ee0c8c85e8607239221d2191c6d70e061a2c4918323099a0c1c8cc888d822a05f2442c62f0c6a11b424f888501264eea442c52708da50ac82f867d058e3e4430a8f63087644f443ac87524c22214446822d2585223663e818b1ad922164428889831635ca442c5ff0be6263c0da8af490eb31c46d884018802088c63748678e061a8435f84f702d2049a293c86710ea2214293488181f64f6243cc345138521d643382290456087c660425b8c3a096a411d39d0c6a1952264c4fd09911f86351933889931324282896114ae06f453644cda7ce1332191c3231f811336345868125b20b249c144c98e06196c41188570e06194c822865b0c5e13642668823110213241ef83db10ea)) (q (ReplayFast.packedGroup 6 0x10ac49842ff80861b5405281df04f204e434782b9056e091c17f812b002e01644a280df242a510c38d894123ea061c5e08871178d250606f808900be25cc6128941032a061c5e2860b0b36312c623829108ce1fc24b9c0df0112017c3278973084621c46228c4f185211a40c38291032a42545e387f10352119c62648718d1a21c24b9c089184230d40ca8291030e1fc45e08467215e30ba4a2c68d16fa2e1c438c22b0b6e26ca17fc0430daa02940ef827900be04e417f8b9d16d2193c06f944317461c6c0448187171a47d45cb819505221fc48c084671736166c5cf42ff80861a2c4a294a7061a0bfc0a594a085ff1b54438864f0cde19b41f785e50e4e0bfc0d3945e90e3193c02186d5014a077c13c80950cde19b415c82b7103a1794393897309264254438822b043a2fb24b9c66f0cda17943968a71189e30fc2e98bec928b062c5c148658d1621924a0cc2d0846310a47bc68b062a2dda432c31518211cae34591e282971a34a4a8a6f0bfa26a209dc0550d1a1a3c43240a581ce010c052813b02721a3434782b7048e1cac5ec8c2d206e097c02d814b170623dc95b92148e57029409c868f0e5625044a28b7d031633545cc49458d1a016c0f880250d1e097c47b83b9083204e4123814b19aa48545b4803b00ea1c943e68945030a2dba4a2ce63090e2e1422981a90d3925063478bd316e2062c5c7893580b204aa395c0a50d1a1a3c1368bd300aa1cac432c37b29311cae052826d17a6015449a81390d1e0adc5eb872b00ea00ec0958b8e8e57115438d87251fd21f34731848717b6106426c886517aa41ec5ee85cb0ba2084c5e440a5827600fc395826d17b20f8c49a80750e3e1c943e380a511d62f5a052c26d17b2098c09c868f056e1ebc3e68e6317b611cc4a08945014a04ac2cd8b8f030a2ef24a2c94517b9250629889411779251620b859900660dc45ea93ad0426115c1e085d1179124d6345893492831a3c0c28b8f12730144095472b827600fc1c681390da61a3c228872b17062dc41f1825f029623dc03a87250f9a398c5c2919308f623ac5c084170a622dbc0c28cd516d123ae20d94228e5704e41238043007e1a2c4758bd922b61cac38f8075126b053c8f148eb807e1a3c0a580750e3a062c3948cd522b62e720a5c68f029e055c8f68930827704ec021864f0cde19b415b88eb0bce1794035846b02961a72477d4a712611a0e36e8b148297063c477903703963f1c8ba82d3029600dc02b868300ea1c6c39d8937026a24d45d84937970e062c5d04935a0aa1c6c39d8135294a2e2a477c18f17ba2f4c8c9943305a6052c5d38155026a3f5c82a48eb8c9e19bc475920d0c211cb6346868b0e5a2c9c4ec85fd164523ae327866f008604ec475825f0c2123ae346868f17ba2f7c5e48bd30b9e08944fa89d913d6125c1ca89e48277010c327868d0cde19b434782b702760ec41f485e510ca084c83f8bdd17be2f545e4828f044a377a432c68d0d1e0074855480b851e0894849469d8d1a1b5415c9091212a0244910413b8086091c20c8497088623ac12f8bdd16e200e4405872b0e3e23ba09cc68b0272219409c868f0276053c093413b827604e4083868d1b722f3c0848bbf01ce2eb4080908d126d04e60118029005e19b4339868b0ce20ae415b8139062a1a7449a8119175a24e406d81a70602303c108895b05aa2f9249cc69d02761a2c09c831512621a346dc8bcf0856305c075803100361a3c49c83b71822482c60d49358d1604e418a8931021e240e0c28bbe8d3b04ec09c8157126110ae34583150086306c11581570d1a251c4a185b707ea304209cc13b00de1a346dc81010d16053c34e818f027205b418682d308562e3c5d3803b0262039c7c087210086240a215c2b7005e1a743398671027204640d3866d0d1604ec037816d061a0c1c10985cb05a606a40a78101007a10ac3278043126a1c6c0739456926b063c39d87b102622eec5d78fd9176d10ae017869d0ce619c409c8119034e19b4345813b00de05b4186830705a606a40c7814f02021b4c366868f01ce167c49a936f07a610ac03a89e9176924d69f1865288571a7433986710272046409d81a905720f4c215469d827a19c415b80230052424449a866d0d9a0ae434e90a30ca524e609d803d08a601bc018801b0d1a1b3434783d3127201d439287cd090e10641dc83fc927311e432949378086515a49ac023005219b4338881d20ce04f427849318d160c545ca49198d160c3460985d117c904ee15c801b121e04ec00d88ff8a060202396c72d0b9e1744620472d97de17345f4413b8572006c487814f0d1a36e4080802f056e2d3449682d302762d243968b5f0c9e2d8c5b2819302621d0c7e988ff1232084c5a785cf043e4a2a48cc66f0cda520247fc01b00862d8c3468db9169a00c434783b716b216dc53748e591fe2d12396c8e505722464396492d8d160c345aa49198036243c0b48b548e5b11f415c869d168e006c487814f16c2398c3e390050e59243e7f589268e5b04040c2872d177e043c66c8bac8e5b1a2c18a830d05a604ec410816b169110ae3468db90e5a00f4215472d81d61a346dc801b048e1cb4481871b0e4a1dac3e68e6317b6062c5c2826301522fec20c81c7090e02ec11a490382ae01d2477c68b00ea01dc0a7822b23c51cb60758ba1171e) (q (ReplayFast.packedGroup 6 0x424a4a2c90f1a6925061138d2c92630a142e683db08ae4b241e2492da01e0f1248cc1631a69243e0c88d2b121b058c9ca49039c4a351247bcd43043e34b47c68d3491df0214473c15f1a6923962e9837308ca0f1a471c1c70492078a438c95910d318744cb47f98c32254a243d25b0ff2121a410cd571b491ff655d8aeb06822b3239acacb160e0d04573472d8e5a2ae41a48ad48e5b0d141a18aae8e4f2aec1a28343156110ae26f842a8e131c2450a8a1b069228a2384ca1314320d0450e44e989ca13a47dc469d8baa25fc4c145d590d225e2264c9c5159d123655b834915a5121e2d185d48857135434042638a020796281831482db0cec264414b802a41a209cc4ef0d0104a69bc91b6814b253c08e8a0480fb1bfc9fa4045808a375c2118d3e808b109c20d8d3c80870c6411b4015802a04e4347804305a624b4094868b00860b4c1868b95008a529a024d0051ad5011602182d3002a24b415c804900f9010e00a8247014a01ac02180450296249c4968b5f1692053c077819303ca05b45a382e70316040c4108b57168a1cf4131826d20022d445a681c702b608cc229845916961a740d48b6083cb04e40f280a50daa1c9c02186cd0255052e0528043002a1b3415c82b700fa0074109812b8c5e194a03ec8ff121d011600a82b900fa10aa021c0a5002a19bc33686d5056e193c02184e10bca1c9c10b8c6705da2d52021c043014a005415b804507de04ac24394310295121e33683ef0ce61a2c00e821106020c540b5814b82962d8a095c06b08d61a741f782b9090e42a47fa848d0255121e035846b0d3a0fbc00a86d505720adc243801d04220b9c246804911ce09e2246c3ef006e063c00a82b9124e2d240b6814f09fe04d4028805911ca4462243d431125a0b9c5aa40458c9e029403580150cde19b433986d50ce20ae415b85e513be1c9c9068213042e024400e81c3121e0114180912d09e101160b5816916922d6ca3e8b4d16a22d1c022808d0206208439e870906e60ddc5ac813b16b90796347893882571a3480840a5802a02945a7812b17c9029605281e5002a10ae49382ff828624b20f2c0a5057201f603e816102564334477412b8d160792052c0a5002a1a2c095831505fe2d140c58169168d0bfe34580a5025607960b5831483bb007c1e841bf9706062c5ce412b802a04e433686730d1e0c0c4968b7703162e54094c1670251029600a866d0ce602940df8303025624b20dfc6730cde09b413181dd0122005433686cd0d160adc18a830d029e0c1c0df81e50ca620740d3948d05fd079600a826d037e1a2c18a814f00da098c09c864f08f21a740d381e505ff2d245a88b631696087c86e41e580da024436980491c360fb401a8381089231820dfcb4d02570fcc70d40a5808609b413180150d16029432781bf062a053c09581e5043e05ac5a641e58c9e05ac5a48b5116be2d6c0c9828701de115c56b412b96c62ff45dc8c49187e44140468287032603bc22b812b174106fe336866f0bd219cc181890d12322f3c10f89be814b010c1368263002a1b3432980a507f6386a052c0a50cda19bc2f4868b169a2d245a88b6516b62d8c0e2821f0326023423285d30e5a1ff44e689f903ea12840df89f08257040c7ff40a5850e0a3c5ff401581ce0054345830d03ca0ba417382d3062a053c0958263014a04e402194570e361cec7f682ff229a02dc10e8fd1026a2eaa17fc68f1752208449c8b9083cb0bfc00a868b062a058c2158baf0512065407380a5038e0234339866d061a0c1c035814f025600f412380431772515c115871b0e3a41bc3b5875b08a608cc0f2869d174a16dc0d48bb1176e04ec22f8bb28857039c052868b002a0c3418a82d3029e064c021928f28ad0bfe3458015061a0c540b1816905a6053c0958263014a00f45d58b931042039c7c08721008601d20adc08d0e69005609581390d1e005449c8b94802b0054037811b02da01a40ad86d3002a14540a7812b04c602943668bf3038e039c17f8c170b3e06b434e847b08ee307c609848707ba1c6ca2b42ff8d1a1a3c24d8c1b0762482c60840158d1e04e4095933112620294481815b0b121b4c36682b90856305c2cf81a905fe00542b9869c85ff055c073868d0d1e515c39287cd091a106417f926082b704ac05281390d161a3c073815b266224c40ab851b08560f4c60b945710e21c9439d87cd11c6398c60c48e389ba35ac5d64871807a1f0c38d80e70d161a3c28d83d300ea398c0aa8c1909ba2eb20adc0a502b608ac60d44878516091c3b5823482b7053c07380a50256098c5f981c7007a0ae412380730e3a1c943ad87cd03ca0bfc20c815b182204ec2218c15182e115424383d307ba23b460942ff9bce30440adc5b7183504ae052803d00860bfc07588e300ea1c6c39d812b16ee23dc345830d02b60b4c5b4816310422db20adc68b061a0b4c47b815b12e62db2095c2ff01d6010c05288e308fa1b540ef8279048e485420f894511c6010c123887105fe03ac052803d00ea1c74394915b0e361cec09c868b0d1e0c34169818b128204ac0ad8059176225ce0c981349283238c021824705fe03ac90a841f014a11f436a81df04f21b344a08b9a928b1b3460a89418c16194a438c68f10e1238e34588e290e3049c0c5893085ff0294345868f05fe053c18a8c17024e) (ReplayFast.packedGroup 6 0xa0c1b6822d111e0b4c87f9008911f31441168d3706da0a0c0738dc91a5a00f4a2582491a623d647a38d3b0b96182c8bf8d3c8e6731440738d37031e03545f487331a5606a46a086dd111e34cc1168bf71cc20b4c3bd8dc90e3e5124696488f98a2039c3998d2b035235042338be91a6e063c06a80cf0192017c5b4888f045634b469a81cb1b922fbc4ef82d305de0b8c69d85db0d02045c5a18d3920aa48249c6871a911f3504233888f05a63f1c6968ff717f750cc0468d30911f34dc6a086dd08ce187c073818f20121f9c7ec85cb0df2277c4478ff71a592fde073836d045a42dc1a74bf381aa17849014bef81ce063c1ef84630f5245a414882831a7e35145efc64f1a651cce5f4818f18a2022c5ef8d3b0b9a11941ef870d0e6608ac0e58d2c97bf04bc0b781b116d213a40828be901aa3144399845b08c234fc69e8bdf0702063c06a80cf004231445b48dc905a6482469c805b1ed64e4c9bc85db27091cce082808b031e03543994be981aa3144058828b05220a146988d371a66074c0d581a71a5234ac0aa8bc917bf34b401e822b214a2f5e169821097933f1c1aa91f0978f017c14785cf03ea1fc4002949a938701b401080db23d20a8414b8d311a5e270c6994bc5851e0894229847708d611c43158d411a7e34f41f380eb12a6158c245490381d641ba331c28b1a8a09fc699866312052b4e56985cb284d2b4e0588bc51a663f1c5698d2c978b09fc5e04a2980422efc69b8bc5145234c25dfc28305222efa5e2c27f05162efe6998d4501fa11bc847415b85a601bc032845701d6056c38d871f1fd23fb45e281631a52081c69782e7241a34dc5df8d30840f0f7c11285d1040d056e1ee80eb029e516403d94571a6608946968d2f03963f1c176815b1a512f1622b8c510b9641ca5e0d4331a61056e075829507b60084035814f08ae0b4c17382ef05c6084c69b85cb033e45ac69c815b1a5a515c38d8fe90e76204c008813082b7067c5b48b4300b607ac080825f02b634c25dfc19f16912c56694897301f20a5416982130b962c547f58081029e0f4c8568fad07f60fcc69c8d3f1a760dcc22b83c1175f1eac7c08134962b1ab469489731a8600dc026804f06a234d41738d3710ce05ac69c8d431a7e0f84077806101f202141f98d3b08ae0dcc58a87a7201e1e8c5a483991a624a440224bab959a08ac6968d3517530bb47e34ba788aa0dd42014aaf926234cc07c8aaf009e214c7d68fea955f34e41b98aae974b0fc4a2e8f6697470f4c1f283d106f234e25cfcd4508b603c42e5827d09c234a4030819f173a34bc14d8d31240a1f9c31586dd13052e760cf806105aa2e6c8098ffd0ec2003c1054b9b8012002c8404b978b960f4c1e58d3b00ca41825c9c27d052a0a5c6978d3703920b54105874120a52e364cb8d4492e7064c0ca88019a520bdc69b4663811a178469d80651a86037406380c3018a02fc3318c5101f62d4469f8d3308ae09fc12482290e32065c4008d408cc7178469d8d4301ba00f41ef822b00ee1c6c39186630efe34cc13f82490565198e07e8d3f0cc6115c22d8d3b0bc23512331c0fd1a7e00f42e589730cc634ea4b9c0dd00be02342f08d4505163fdc3f88d29032e25ca5c5c0fd1a7e115c22c89731a75240e07c8c5101fa34fc06e80c5120634bc5c68b8b04252e467eb904e971b037407c8c5101fa34fc4818d2f018a2e4469d8b8d04252e4607c8c5101fa34fc06e9168971b037407c8c5101fa34fc4818acf1a5d2e2e5b4845708b234ec2748d40920702340aa8193050e08748a68ff7077a0b4c22c845b1a6e240c6a04b89829e05540a68d28970709fc12490d920792e061508b69005e04545c08681270a1aac10c4b81805e0a842ec8a2504312de61ef8d4296df0aa423e83f301fd2db622c8f6c96cb0fbc69f4b5f8b9e350a471c0670ebe1d8c3ad8f81026a405c16a800323ca34dc04990a9034e47a469680db1a620a5c4718d3296bb003c1024b558f8e1f0c802938e96a3019c07c80da969f0f742cb8d3e969b065414187f0969734ac18b817c969302341449012968f0a041438d33213234c25a2cd3505da34ba5a1d0b323c12cde69a82ed1a512c561e091db0b9617446a28d2f15d200747f54b0781e20f54583480183262002583c7c711d52bd62c98d3495cf0f5469c804f07a62b5e4f5808295ab17446a14ad3845600f48bf42759a7e115c03281d3039609d401580f9211e34fc00e808107a60a54698808d00d609e4368833b1ef24c7c6a083671cc634dc3e6828928c52b3e5b481d703aa10aa3aec4630eba3502566c0eb00ed180e30183c0959734f43058d30957703c42454ab98492430255bc2ed1a692ac623283c4955f173469c835107ae476c301d2bb0c052ab66e48d2c945350cc512c2e71a69286e04692d6943334c450ac7ed1a55200626e8d28802703ec00983d32151004e14784650ba6284c00988010c4d284e1118d4293eb24c46a1492d925a1f1a009c5d308ca403c3b083c1002607e24f5c16b1a6925fe076819712fd27960108d428ebb117422b8d3d1a7e025c3ae49c9886e34e24e1c5cf04463fe43b387992242265e23284671a76260e26c8d4092ff173c111828112f2002c10292650ecd25e61408063244d202e2e78959101525d6694897389d635024acc0010016454a4a9c08f08aa)))) (q (q (ReplayFast.packedGroup 6 0x18c07781ab1a6e0a340d68d4107a62db23d2c3d307f2350c8778d3887ef030c0424209819e34fc0778457008634bc031818f018645a462882091a6e069c695808b07ee1e949ee9013201e0f141e988e68f4b0fdc0678d3f041234dc0d78d410b1a115c07780431a5e0a0469988e307a61e941e248e3819e34fc22b80ef22d22bd462843f780862b546974209819e34fc22b80ef008634bc1468ad51739033e1048d33019e31441fd8af48413350c0678c51008634bc0c78223050203b447183d307e20fdc69d8d390ba20dcca17910d0411238e0218d2f0502350c11180cf18a2063c06b80c31ed2021404090a91a720d440a7801f1a5a07142e489d707ae34ec0b08f671a52172c471820491cf053c042486790ce34d2106cf810265033e6a180e7041a010c6978225031e033c69d85d107be50bc0a2c28d1a6e27ac0a284e59fae01ea067c0431a5e08942728d41041a063c4738d3d011e033c4f58d371e261d845578baf89c234a2557c28d05aa080c0078ffc93d706ac0fac1551a51033e4738d3d011e010c697822509ca3504106818f019e03245b48bc71a8a27ac82a905b00e634e46968037000a0de47b586ab09aa172c2eb868103ea4a3416682871a6647c469849eb808634bc031818f0e3627ac8fd48e787de239a4f5c28117bd202e112828f1015239e1c080431a5e089406b83bb1f0a172c4738d39007e0f9403b871b1fda3fe469888ff8b5a182c2f348e7877610dc99384f30b5a14aa106c0431a5e089405989971a8a13946a0846308be34ec69e820d07a61e3e31783ba841b265c6a280b309ca35042318d3b041a1c6c22f8d3d070201dc01b803f07de34e421b91d7264d13960218d2f031e06b40d78d291a4a34da104c0bb008634bc2e88463041235040d681af1a520b5469b420d9fda1cec05d80431a5e08342e58ff9040a34c400784e5026634a2272c1ad1a82117c1a7c60b1a79083639d80b3008634bc0c7834f1a6e08346a081ad1a4a34a21a7c1ab034e34a48f28132841b117c69e81d587de0eea0a2c18f0356069c0ea8d28827f0a1415a413581d2512203cc1ab034e2ff4694404380f2010c6288ab7027d010e03c80d516d2010c60a8d451a6a0bb410b85df28ed010e09a807901ce017c0d68d41035634dc021818f01aa01cc391871f0efe05141089433039634c46968ceb169234cc23384591a8a05663278d3e828b2adc03c413580f2035406780c916d200f401f8d2d1a72072c10982110d5a0bd40a28b4280f3056403c8d450086030c6a1834f1a7617341068134869f04fc03c80d5159e084c58a86ad0bb634cc69a8d45050a0b4c021818f16d20b9c1718d370d020db473087770f1e0d3c36e84e51a8104d66a1813f05a601e46a28d29026a2c5469980ed17de1cce5128d36826b01e46a28043018600740e58feb010205ac1fd8aaf1a7d01e669480430186035409a821300f24f8c2e58d3b041a180e0aa8c50841b350c0a78d291fd60214026804f07a650e469c835110ce0dcc69f84570c0504d6061801d026a05666948c510086039c0aa81591a8a01e40e58d2d007a01cc38d873b0e66063c10641d5a3ca405a0accc5102aa039c0c7899717e605640008003007a3ffc696828505161ccc6998bc91a6105660aa804317e6039c0c7815900e600244f44159982a017c021818f01ce2fcc8528fcd1a560a440d38d36827f035410880c3003a23fc7f540438186035409f8d2902b2010c0ea8211003a075e4738fea83ab04fc59b4159827e34a406180d5029e05646288feb003a2adc1084159827e34a406a8d35184a0bb46e4413f82b204fc62881550085056606180d5042200740e58159029e3fac6128c5082b3035410881d503ae2da421580d504220074061804301020f4ca198d31011a072c69682170b96063c69d81591a8608a4699864f1a7e03bc22b83c510ea1eac1448f811a6e083680b81a723c9056606a821103ae23d410b413f827e030c106812f1a862c5469982291a6a34b40268158827f030c06a8213003a04d64f58fea8087350c62880d5045634b469a8dc905da0b9c021407981aa084c6a193e31a76084416985cb031e030c03c813518a20f7c09f8d4108c62adc6948baf078904fe0d681af0087010c69441359a863fac88d804d26360d444a3407981aa084409f8d291a860b4c10985cb031e04d43a28f810f5e1c844f58c5107be01e400383c2984b34b41158d42983f1f943d54c159a8634d44cb861f01aa305469781551a520bb4108821703ae138447a4c15844a0a3c0c781551a52039c40583df17ff138469d4bf385a6035410881d7042e187c56788f497df063c148846512663ef40468be9801a34c41e385cb24191cce6a1804398a2039c69b818f01aa033c0648b690e6635145f48043045634b469a81cb1b92277c5f982ef05c60b4c2e585d91a761a041ef8bef1a8206a469591e520da48243a28f811a721ebc3908b4300ea12f40038813078234fc22e91e680872fa43998d4518a2039c69b818f01aa017c5ff82d31f8e34b401e9427042250cc03985e1038634c438d871f1a760a245a4876b08c635040d480431a552ffe62880e7031e2ffc696803d172201ca5ffc7331a8a31440738d3717e634ec1ef8bef00f6350438d81a90e762ff68368d2a97d31ccc6a28c5101ce34dc0c780d51a66) (ReplayFast.packedGroup 6 0x147c2358d450bda34bc0778d3f08d634ec2e989ec880b0504628913f1a690dd609e8d3706ea34d4174890e86eb114c60a8d2f00c6043c695808b0e9e40a439c87e70f761df46a2837508e210121bac10f1a56022c3a78453182a34bc03187390f761df41ba440789ba35021bacd3d1a8a114c045874f00c61ce43dd90290fce46bc1ba851f1a8211dc202cd3b0ba6189a1bac4530062006c203840506ee0dd420c8d3b1a720fac1da477d88a611e423d84751a76350469e851f1f111db63af84efa00208da276c043044608946998b5118a104f609e84ef16f2043c6958c151a5e04440898c1f00c62da427686810c121db2277c13d16f2043c695808b0e9e066c60a8d2f00c604440898c1f0e721eec3be874b02022da46a08c491a7a147c78883191a621824340840706ee13bc69d4c499a56018c305876d8eda34c260fcb69183e3504231845f1a7634f4623c6070271307e5b484eb1a76307c22e8d3c983f181c27686808efb04f45bc810f1a56066c60a8d2f00c6022c08981110e9e00c48538c1f1a821df422b84eb1a751df60188111022604f40878d2b0336022c3a78c151a5e018c5bc90a70052008c021845301b6307c6a0877d1a7e419c07d8d33218a314260fcb6908b2118c69d915916ca4a125bcc0230052010c06e80ef01b611bc69f413d821e34ac60a8d2f004600a40218d45027a037407780db1a7e11ac23684691a76350469e851f23fe307c724413d9a8a043c695819b182a34bc031808b0e9e30d4809900f027a138469d88e51d5234e41e993d116f2314261ac111021e119c2328d411f1e34ea60acab71829178e2ed85e30d0125165b488591a8a11942e5808b1a860f7c4a2870c986334fc07e80fb1a6631440aa83df28b130b601782128e9f1d3c616873305962da414882891a8a34c43049384985b1d3c13e8c15805e08425fecf111a792fde1ee8ae718a12d1e65c8d2890b317649df474f9a5e0a1c698828d1a6e2d1c19680310052008c00d82cd051e35140178b690c121d3c6a084b9222e13b408c474f9a5e0a1c698828f1a8a182c69e828d1a6e2d1c1968d2b062e008c48a8d3f017602dc080858d0a3e3c4442c874e968f34bc021827d051a34dc1438d31051e35145b4860926ea0d8248ac28f1a8a010c2378b4691171bcc33a860e8f4f09f422c855f00862da448a82e9203234ac0808111097213842718d3b0d020f744458d3d0a3e503c3d387ab0e8e1f94788856d062e1b6c1b5488b85d209f4445860725120c4a5f9c1a3121e0ba469b4bef832e2db25e2c5cf051e089410287670f9a1e645e2445b88b611942308d3f1a7634f404b881c97931b6c0c982d3017e34cc021806f02aa03fc69a82e71a6e2efc5fb8d429027067c38f806101de2d24698871b1fd204bc00480110fe20a341418d2f1a662f24628920d0b9617844098d3a9793074c58a94329723067c0aa8acb17222f1e0778b11831e01d2565c19f00c203bc0008007000600f40988d2d0e8a40144ef87af0b96204c69d85e11a8a2abe22d8291202527ae11093fe921734ec48585cd1a85242e69d837308ae0f4c477c3c10c7b403c3e38e628b2734e469d837308ae019404b83d301de010c23985931a8a18f403380f916a2423c84a82971a5e34c469b85d3032a241c5a4463d88fa0ff22c9c47308fa010c14c8b5107f913962428419043e16621fbc47900860a644f28b5087070a040768193038a08147e984d91a8211649398a1b07ed087e28e856884130a94033804301f227941b4863d01b507f614c901c835b24cc1df4145808609f41428b511a65033e10f82231a5a3dbc69940799fa63392021c145035a314403c83d3019e34fc0618043029e01fc0278d3907c2350a021c1ad18a201e41e980c3008623bc6944043819e34fc22c807907a603bc1048d3b008634bc1c181a71a6e0a3416a81fd0b960eec69e808f1f790e0e0d68c5100f20f4c0218d2f07060a0457a8d32870734ac0678d3f08b203bc9ee41ad80f2033c69f818f87ce350a03cc0cf1a7e01e422c81459a82082405ac4d91a7501e60678d3f01de063c03c814518a206b469b81ab034e06bc69491e51a8202d480b874504031f3473140b5816a033c69f80ef041234ec0218d2f031e030c0a7943907e6242c2c98d2d00ba34ca0d6c0cf1a7e03bc03c80b5008634bc031818f051a07f469481ad16da35020fec0431a5e033c69f80ef051a2e7205ac0cf1a7e03bc0218d2f011602d469581a5034e34a45ce8d36828b033c69f80ef008634bc0a2808b0002002469581a5034e34a469b81551a16457a0a2c0cf1a7e03bc03c80431a5e063c6a18225028a424a0a0c2251a8501e62e582091a7601e462883f3041234ec0678d3f008634bc06b80c307a20eec00f8379070634f4225807f011e45ec0a781411a52346c69b81a7035e34ac29e8d410a3e2c4203cc5cb041234ec0678d3f008634bc031818f01ae01e455783d107760de469e808f22f61cba03cc0431a5e0a3410081fd1a6e27ac2728078955f082469d80431a5e063c1f58d431a720894405803f1a8a41bc471c08d07ef023c5654209808634bc1048d29035634dc146818f034a34ac04580cf1a7e03bc0d68d4100c60fdc62883dd16d90fde1048d2911c605841fb48e787aa44a2471c0cf1a7e082469481a51a56022c0c780431a5e)) (q (ReplayFast.packedGroup 6 0x174694800505aa34dc1698d4512f2022c50a474d852e0a746998d3101da088450d413d8e963144301800505a601746948061005e40d4a1982111a8634cc69882a101da08b469b819f027a48141a0877f286d1d2e03f83cb00362b5a3a4c0fb09b234fc22c8d408c0701fc00282d300ba34a4018801b004600a4017804316d2265c6a28e470bba175c69782d51a6e0a941bad11706c10d362f08b8c860b017469480230052010c1a6407f806201fc1e8830516c90d3689680fd1a6e423c16a8d2e860b260c077803100fe0f4402e8d290342116418283f318a10c16018807f07a20f4c02e8d290e9e040418290171fba3e0400093fc860b01740fa407f800a0b4c02e8d290e9e040400d802f01b2031c229847708e211ac23c82191a8234f469f8d451a5e068404780ef1fba053c182807f0c050c161e983f306ea3142002c05d1a521d3c080800508a611dc238846b1a8234f469f81a1011e03bc7fe4005803600141a68d3f060a47ac6284305860a34cc018800509720f4402e8d29020213646a081a1026e3e040aa80ed0b960174694874f16d24f7c69785e30bc204546a28d2b08ce4f72182c34d1a7e008c0148043060a03f40fe8b8c869b260c0778031000a0f442e584b900ba34a43a7810116d2068422c8ffd01162e6c6958d2f022a178a002c34d1f021c841f98c51000a34bc3a48d3307d6075e0eb8d388e9300bc0218305052a1d2a002c3f318a20d347c087210e863f4c1e9874f0e92001469980b3060900161e9874f0282001403b4749844227ac002c00504050d3602e8d29069a1d060d08982869b01746948101026d0c1602e8d2900c21d3c0808031069a0a5414b82931a5e34dc698819f011a0c1480980ef1a7e0fbc1e885cb24d618b63a08ce4869b0174694874f0202008c014804301b620745a880dd1a7e31440aa819302623ffc7c080010e422c4209ec08d00ba34a43a78101005200bc021819f027a34cc1a68d2f052a18b45a88c5102aa1d247ff874b88b635142f082128e930a54377c02f17ad18b609e8d33069a34bc14a805d1a52067c04680610e9e00bc229847708f2429c8148d411a8a1e543f3906b0dba0b4c31685cb04310d3602e8d2905aa07240cf874f02020c143b78236827b04f46958117022a00bc5b4834d1a5e178c275805d1a52040493587430f2e45da1a6c05d1a52067c3a7810103920b54182876f0f2640f41a682ad1fa21d8c7c0926a827b017419f823102de04f46978a13287507e623b84711a82147c69e413d811a1d3c02e8d29033e0184118816f03f2429c7c092050fce00bc09e8d4511f60174694819f09df1d3c080802f1ffa13ae1698214827b0a8c2f0813c83f3017401781f91c8e08ce16590c283f335142338d410c2219f47c741d7a2e6350a09ec21905a6414a09cc74d0f2e1dc43a4876103920b541198203055a433a02ec74f02022da40878111022634ac0458139027a01746a28299054a0a7c1518d331a6e34c469780ed0632018c0eb8d3b09d635046238d3d1e22117c7f241d7827201746a282a31a5e07e414f8d3103921d3c00d80c5053234cc0eb8ad50409075e11081d718a107e609c805d1a8a0a8c697810f1a560a9469b829f1a620c640e4874f0ed9017609c805d1a660a4c14a8d311a5e13bc3af81f90b963fe447b814118a107e6277875f0272017469982951a5e018c0878d2b052634c40e4813d01161d3c61a87310dde34ec0fc88f70df3039c62846ef8272017469982951a5e043c69582971a6e0a4c698831902220ce430f8f8f0df235046a186dd0b9e2baa277c10f1a5604e402e8d33052e34dc1498d3106320a5469781c90e9e13ba02ec113022200bc5b4805d1a5e1bbc69d85e302920852377c05d1a5e03b43778c510e6e34d40878d2b0222044c3a7802f05da251410a4737845a350a377c139018a006c0eb405d942603b426e8d4108ce1bba009c0ed0ba6017469689f5002634fa377c13d00c6043c695808b0e9e404c80790291fa6138469d85d3253207e21bac80b1a8504f60878d2b033a101a09cc6ef1a8a30d40878d2b0322305469786ef1a8a2d7c60a8d2f0e9e00a4011804306ea036c06e87371a7604f469e87bb022604445b48a1b1a62183409c47378dde35143dd80290046010c1ba80db01ba3054697810f1a56022c3a785d308ca06448c1929a827b1bbc6a280290046010c1ba80db01ba30546978063021e34ac045874f08c204f436d874b1a76174c0c887368e9704f436d86ef1a8a1184014802300860dd406d80dd182a34bc031810f1a56022c088874f1f1e35040ce890e827b1bbc6a284610052008c021837501b6037409e8d37182a34bc031810f1a56022c088874f02021d2c69d81491f1e0dac6a08317033a3f94788474b8dde351460a8d2f0ba61d2a377c043027a34dc377814906d11d2e3dd80290046010c1ba80db01ba04f469b8c151a5e043c695874f020211742038063011606747fd90a705a61d2c1b583171e211bbe014802300860dd406d80dd027a34dc60a8d2f00c6043c695808b022604443a78b690db61bbc37886811a8206743038d3d08be243e28f90a70fca15b23ddc02906ea30543becd2f0a7b13b46a1440585d234d21bac375018e04f469b8c151a5e043c08980ef16f234fc23684690a7a101469580ef1a7e11a469e846d1a82) (q (ReplayFast.packedGroup 6 0x34a43a782f900f20f1c6a285d3173a34dc14b829d1a6634c450989f51ff234fc3b387af23fe239469e8f631a7101e606c82331a5e04f46a080051a7601746948101015e03bc0768d3f1a660c1414c8293026e351469887430ba601e21e3c2331a5e0174694874f02020a9414f8d371a62067c16a90a085f308cc697813d1a82004c695805d1a521d3c08085311a7a023c17c83c71a8a0a9469b819f21050f1e0098d2b027a35042988d3d0a3a08cc69780051a76174c90042f981b204f46a0805d1a52040405780ef01da34fc6998305026e1cf43d983c6846708cc17c829b1a6202343a782951a6603b402e8d2900c20a8469b819f20264014080801b1fba04cc0a78c51172e020a1e3c0131a56001469d851d0a62394469e42f984660a5469980ed00ba34a41508d37033e0a6c698808d09dd08ce09e8d41002634ac08b811500ba34a43a78101005e2da410482331a8a2164471821905a63ff40cf8b811a6d08ce11980051a7601746948101005e0be462883dd185a172c1e287ab1f020844169926b0e650be60028d3b00ba00bc1088d43162a24c46994233827a3504104805d1a52008c01480431a7e11b406d819301f631440aa813d1a82004c69580051a760174694874f02023f743d4808f07b234f469c85311ec5082601180290086037407780db08da34fa09ec02f027a34bc10482a117ae04f469782090542017469481a1000a34ec0098d2b022e04543a78101005e2da4a0487450f5e08cc7fe808d011e00346988d3d078e172c10c860d05f21a02119c02f0465082609e8d2f005e082427580ed1a660a54119c2330b96084a275cd3709d6001469d810100ba34a410494090e8a1ebc802813d1a5e06840098d2b022a01843a7802f1ffa2d240068d31078e0a6c2e591b7043113ae0028d3b02020174694820928121d143d79005027a34bc0d080610e9e13ac7fe8b4917d113ae0098d2b022e2da40768d33052a51542e58232841304f469782d300ba00142af80131a56045c0178c7f042904f602e8d29027a0b543168d36827b04f469980051a7608246a285d309d6017469481a10e9e04041198b9b1ff918b609e8d33000a34ec1048d450ba613ac2af80131a560174694874f0202006c011802900860b4c69a87ed06d234c4944808d0c5a037407780e701b634fc6288493010118b60d093471fb913ae02e8d2902020a4c14b8d311a6e0b5431694088413238c09e8d3305322de402e8d2903421d3c0808fdd1ffa055416982d518a2082469b413d80ba34a40d080051a7601843a78101003603b409e8c5109d635144718fdd0e72053c3d7856d8f4a020a275c0ed00ba34a40d080051a761d3c1bac5d3142601fa09ec0ed00ba34a40d080051a761d3c110813995aa01fe8c1942d078d004e03f80131a8a0174694808b000a34ec3a780230052010c14c8b790272036c5a880fd18a234fc0aa84571fbd04e60098d4500ba34a40cc808b000a34ec030874f08a611d423787391a7a34fc3d7837717ee0efa03fcd3301da017469481990e9e022c03083750e62400403f8d2f027a0b5469b82d3027213ac698807f1a5e07243a78043221513ae02e8d290086004c6a28d33027204f4169807f1a5e0b5469b90df1a8203b40cc874f011601841ba87390fd21cc43a3810109d61b6c2b6851f069d13ae021836b0c160c5c5fe437580ba34a403f8d2f027a0b5469b82d31a6604e40098d45000a34ec02184632212350209ecd33027201fc69780051a76017469483751a6e04f43ae881b18a104f669980ed02790dd609c80ed00fe34bc02e8d29105e001469d805d1a52008c014804308a6115c06d8d3f01f6327c628413981da004c6a2807f1a5e01746948199000a34ec3a7810100860a9414f8d371a620b5418c8139027a05d423184570a3a350469f86470b2e406a009c07f1a5e017469481990116001469d874f0ba6119427586ef1a6603b4009837518a20b543a68d368ddf13ac0028d3b00fe34bc2e9805d1a520a4c5c98d3089d7001469d807f1a5e174c02e8d290202008c014804309d61bbc06e80ef0466036c69f82d508da11a469b8d411a7a436484f46ef80ba34a403f8d2f06ea0b5469b80051a7611940cc874f0116018481487e709d6174c021886286eb00141ba8d3a89d7001469d846500fe34bc2e9805d1a520664045874f02020b4c7fe8233800a34ec02e8d290202008c014804301ba03bc06d8d3f08da11a46a08cb91a7901fe017807f046603b44238d32846705bc03f8233005e13ac09e4233800a34ec02e802f08ca35141518233043101fe017807f0542180e512821080ff01fc6a1437588ca04f602e8d2901160664080874f1ff901fe0b780051a76017469480230052010c03f82a316f204f4229845701b634fc61880fd01f61c6c6998c510e7641b40aa82d3111d04f602e800502de01fc1518b791a52066404580610e9e429c7c086ef20a501fe9e392bd0bca19ec08c400580ba34a43a0813d1a5e1d2c6288141006200a4011801b00ba34a400282d51a6e1d3c03f85cb0c061d2c628874d05a6010c1ba8d3306c20b3440e8d3f01de286c69887ed21850dd603f875f0bae17743a786030b961d2c628805d1a52001416a8d370e9a0b4c018801b004600a4017804316d20dd23afc74f01da180c03f85cb0e9631441108a1b1a62) (ReplayFast.packedGroup 6 0x16346a0827504fe0a0c6988d37286633a4178925684eb064c1ed845700ca09d47f487f1001a0f0213ac19307b6115c3bb82b5037a24cc1e2420b82be34ec6a180fb1a7e0f6c22b80f91a66037406380c50102172c01084ed050209d417d408182be34ec6a18021010234bc2e8820b018a031c06e80f901f613b46998d3f05f60a0422b83db04eb1834972942e8417057c69d8d43010234bc2e880cf1a8a00840338043040a34cc02e82990c5a34fc06d8d3d08ae0f6c23d837711de3502102cd2f02be033c6a28d430042019c021820501b611bc2778d3e840b350c111815f1a7617440678d45053e0a946988d3706a23fe2040c15f1a76033c6a28d430042019c02182a3284e4834574920312e634c400e8d2d040a036c040846f07a609d40678d4508de34fc23d8d4101de02340af8d3b00ca2db413f90891a650816046815f1a7601946a180dd01f203ec6998d3f04fe092411484570e31057e0678d45040a057c6978acf15d1057e6a180cf1a8a0fdc699820b01f634fc0af8d2d04520acc3e5877f1cc234dc3e38761040a0314076847900862da414081c51572080c69882d316de18249ab836107a20ca4992415f840a350c0678d4507ee34cc10580fb1a7e0314076804d240634bc031828104460acc3e5877f02be34a40c983f30776020c69e814f08aa2d52159c2051a86033c6a283f71a66082c07d8d3f01da11e41c183f307a108166a180cf1a8a0fdc699820b01f634fc076802100ce00142e585e11a5e0a0411182b30ef61e043b087cd040a070c0e28d2d009a00d41c1c379070234e469e83e111d50ace1c28d31019e35141fb8d331a86178469782230502172c10580fb1a7e03b40af82b31a52091c20e83831a5910760269046870b033c6a283f71a66350c2f08d2f04460a042e5820b01da3fe43b0877b02be34a40c987491435082e0678d4507ee34cc23c8d430042019c02180db04fa0a8c14f82a51a5e34c469b82230392082c2e5820506a31d843bd8e608417033c6a282a51a6e065414f8d31011a0fdc6998d43054634bc111806304fa03b41058d3f1cc21dec3bb87610fe23f4422c82d512e9033e6a180cf0b9a34ec2e78d2f0b960d4406283c686a3350c06785cb0b9a34ec2e78d2f07e602048ec81dc841703ec5d240cf819e219c69f4145850a404a067c0cf1a76350c4988d3315ea033c69d8d43126234cc1ed80ef07f234e4301890b201e35043e3859311d634f2067cd43019e031c23584711a7e34f40a28d3304160f247b788531a72112c8bd931b06a20f84589420b8c3e033c2358d3f028a11dc6a0858d08e234f45b38b6b0416187c32986cf0dfe113457f8b3d16561b742a9841d1ec1082e3828652828b033c2359276819f350c0108067000a18ac0678d33044608a46978d2d009a072c01a8379070a50d2067c62b1a8600840a28067008603e484a8b51211e34c414b8d2f011a072447b8d3700c6033c694819507e20b5469f820b01de1d84557462b9a860084021862b1a5e191c69980f9211d191e43392768c57350c010814509b235040cb86ed1a6e18ac69980ed0c8e3982315c4d91a821bb469b86dd08ce350c010814500ce010c07c90951a623fe43b387990c551bb62338d430042010c4bf8d33052e2d42323c0631a86008403380050ef61ddc3b09181040a4a2c69e81c31a5a0e040268034860b0c140be415f800a398469b8d3502be406217dc28108ae0f6c2e88abb0f8e403c3b082fa8c5b11d414c8b508c1b1634203460388ae0f54876456d88ae11ec6a08ae70b1a2aea277cd3b1a5e0a0403280ef08a627d46a2847508f634f46a0808f06ee2fdc0cb8fe689d734cc07682130396074c6968d3104524342274c1a1034620021e3cb6909aa515469a436b808608cc8474305862e45da17cc155166d08ce6de80fd1a7e082669a82d305da0b9c6948b911a6d07f60b1814d09ae138c9be413d80de1be209bc2950c0502be7f4940e80ff010c03594111a621c8c3bf871b0f62017c01080db211e0a8c1508d331a8a34dc076822d08c2460409f8347111101e60cb91fa80bb03f40fe401398a2004c02e8bde8027279402180130532419a02ec06b00f234ba009cc511a66004c229804301b601e4697805d1a6e02bc5e4918505a60db462880130172114c0218b690b0e01fc695904f0e861e5c8678d310c12495c1718d34815f31440098155111e350a03fcb69015d017662880791a5e004c5b486f100fe0174057c9231a7a117469d85e109d2084a02ec0430de2004c8f28d2b00ba0c5c512836a80ff010c8c240799036327c1698e251a6d017605c8ce90a3a20fc099401385460a946978c9f1a6d00165b480051a76004c6958115022e0174232846308ba115c6a28d411a7a34fc30386810dda165c491405d802634ac02e8d290e9e04040118029008604f46a0807900fe3514471847b01b602bc69f90af01f634cc6288155106d02be03c807f1a8a238c09e8d41041208cc69780051a76017469480610e9e040400d819322d23f748098c51029e403c2b6407f827a350403c8209002634ac0028d3b00ba34a43a781010036008c014804300fe34cc8578d3f032645a46288b5101f211cc7f58d3d029e023c7ee407f800a34ec1198d2f0ba604f46a0807904120174694874f1426064c03f4079846634bc0028d3b00ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57e01f83e3159904fe05a80071a7601b4022807f1a5e0a040408c51044203b402f804308d604fc6a1802101b60a7c698808d02be404c50d871f0b9645cc7b58d3882bf04fc0038d3b00da11ac0218d430042036c15281c4827f350c0af8d3d011e35140038d3b08d602d4022807f1a5e0a040408c51044203b402f80430b9e270c69b81c5245246047fd83450eee04fa0e2cd37033b067c0d1897482bf001c69d81d50b9601fc0038d3b008a35140af8d37016a34bc14080ed173a2eba0afc0071a7611ac02181599386350a05ac0071a7601b402189971a8a02d46a0845908be34fc69e83ef200e18ec1dd40b5800e02d209ecbff000f04f405c8006827b0204628804501da01fc697828104422b540af8d42800f0564034813d08ba118c69e80071a8104f6022807f1a5e0a040408c51044203b409c4007827a34fc236808118a2010c803800707a60f645a789c9094d001e022807f1a5e0a040408c51044203b46ef8d451a860a7c2e88d311ff21d9c7f687af0e360f0c00389ea82b304f469f804500fe34bc140808118a208840768d2902b2172c0ce8d451a86057c2318012833b011403f8d2f050203b40ce4159808a01fc697828101da05646a2819d88ca0dd20accd29027a34fc022807f1a5e020462882211a8617441ef88c91a424034009c0131a8104f6022807f1a5e0a040408c51044203b41ee845715aa1c1a068c05f222101fe06882a3008a49d406880450102314403f8737053634c41508d37027a05640adc7771cc1056604680ed0102314402f8b4c827b0a8c6a282a11a6e020462884651a760fa46a18d3922e61c8c3bf8e6080ff034414d8d31008a03b40408c511a8608b403f90d11a5901fe02280d1054635146a1808118a208b414d806b000a072c03f94171a720f949d683bb13b2173469d407f839601140408c5101a20a6c151827d01b2032c03580051a7a01fc8b98d3900b600d41bf861681a301ac02180d11a7e401c69e8159027a34ea0acc0d11a7e01ac021846b02b104f60688d3f00d6010c09e8d4108da05664f280da827b034469f806b1a8601140408c510086008406d846f1a8a1734142901f019f033c69a40d180d6011415480431a86008406d84eb1a86011423e82a901a234ec2f0865681a3172c0408c5107ce01144988d4508f611d46a08d3d0c7a41ea022cd33008a350a067cbf3034234a2057c293253d01761ee8acc808b02046288021008a172c0fa805d1a5e0dac4ef80cf1a5a00f40688d3b0b9a0f7c6a2807708ea1c6c0578d3c81a30a541e3405d808a008402185cf0ba2351469d829921c501160408c51008a01ac6978225110e0204628804500d634bc112805d01a201a4694808118a2055442040d18d5a01b4035851900d20c0c2f68d3b010231440ad815880bb011402e806d00d617b406880431c4a387c1b4405d810231440358d2f044a01a409e8d29000a010c69b93e9033e2e241de404580420204628800500862da402e819d044a08ac0fa8d2f1a5a34d48478fc703960bbc7fa845305c604f45a18d3907ca011469d82f922d5011669c8d371a8a11dc238846b0792350437d844b008a1a0a0cec05d1a8a00840408043038a081469785ed033a425406d8d310df20a5c0468ff91a6e1d8426c89971e263502102c1c500ba00840408c510086423c22983cf1a764af41058d3f08d211b45148d3d1a8208a47e38d2d027a0812114c08118a2023c1ef84e901ce1c32105c08118a20f7c010800516d203bc1028d2d1f8e072c3568b431a72180c01f87af0e4a2b320e2c021010231440e28d2f06d60a544ef8d2d019e08141e38d3a840f3ee41094205810231441ef803d08a60b7a0e2c05d1a8a02046288043051e067484a8d310df23fe47f6871b038a34ec232815e838b02046288ba30102314403b803f1a720de41f583d0833b0a3c010808118a2010c06c8453019e057c69d881d08ee11c469f8d411a7a0f9c4a98bc5033a068c0e48d2b1a6e34c419691f1038a34b20afc3df0e0d033e04086f880bb00840408c510086017414c8d3f01b603bc229847908ea11ec69d8d3d1a8241ec04787ad201e3f4c0af81f522fe00f469689df1a5e191406741f581023144112822b1a5e277c696415f8086008402e8d3f0102314423a8d3d08f234ec83d87af0e4a1eb47e9900f011e11ec6a0845307ce03bc14c8649019e34bc2ef815f175607d403a415f810231440028b69000600fc01e8d391a5a3f1c0e58b4305a60bd45a340cf810231440218f13040e4a9c69b40818086019c6a18021019e3514040820b02be34cc14c863901b5057e10580810b96057c69d80cf1a8a350c01080670086081469f846f1ed2036c69c82a3053e0f5c1b98d2f1a62088c8868ff8840b082c04085cb02be34ec0678d451a860084033804308ae0f6c10282a301b611d42b68d3d0f8e0ddc483420b8102172c0af8d3b019e35146a1802100ce00145b480c501f203ec6998d3f08ae0f6c1058d2f0bbe09d41148d2d1a6a01346e481cb05c600d442c8b4306e20e1c69c83c11a7a403c58342758102350c07c8d3301f634fc0af8d3b07b6115c2e582751a52183415942759a8603e469980fb1a7e057c69d83db08ae02042e58275056724b455d42758102033c6a2820b1a5e176407d8d3f01f234cc06e85cb02be34ec6a18b690b12) (ReplayFast.packedGroup 6 0x5540a0800701fe34cc05c8009026234ec06e807300fe000c69c8f6b0b9608349ef41398172001c0628aad008a34a40408c5102aa050469980b9000e0374062804328921c6c391876b0efe05646988ceb027234da0acc7230efe1c6c3d881411a6602e400481311a76001c7a38f590b9635147308d3726ae1b6c312400b828234cc004808118a2002c4a041418012001c07e81591a7d02e600482d3017234bc0ac80451a52001c0408c511a7e03f440d8d3281730b4c05c80451a52001c06e808118a2050469681591a7e03f46998155251e51220acc1311a7611644c14141800e03140988d3b03960d341094131808a34a4040845708ca118c69f801380263512005c1cb000e03140408c510426002c39b8d328017001c062804301fa116c69f8d4508ae178469d40098012002c6978131027f28940408c511f923092098c00b1a5e0024098814f1a6a0b9c1854131808a34a40c981308273071c5c141318012002c6978131008a34a400380dd0102314402f8fcd000600f47ff8d2d05a604fa098c005011a022c098400b808a34a40408c5102aa002a098cd2b23ea34c2005c00b00120114694800701ba020462881930eca0b4c098808d01162862098c0451a52001c0c980dd0102314402f92e88017001c06380c5017e14f2004c0451a52001c06e808118a234dc0cf8155001234bc0a083bc8013002c69980091a6e02d60408c511f8e34b401e8007008a34a40aa80fd1a7e067c06e805f286634c45a4871f178d002e004808118a2002c1138221026234b40e58d2e8017001c06e808118a2017c0228d291a6e067c00590130ec2401405a8d2f05aa04e4007926a816b00240408c51016a00f4696813f8396001c0628210816b00240228d291a6e067c0408c5100be001c06e800b000a010c5c48fcc80ff0204628803f0169002e0048d37008a34a400380c5011a00040058d3100fe34b40e68131016a1c6c7f681391b9234ba09cc2d5040504c600380c50102314411082111a5d02d600380dd010231440028043171201ca03fc009008a34a469b808118a2089c03f8d2f05aa21da03fcbfb001301146948d37033e001c06e80c10102314400282d300fe34bc09c808d011e00246988d3d03a604fc69c94171a5a02d469f80fd1a66055409840b5800a023469881d3011e34f400380c1282e34b4004800105a6011469480b51a66056438d873b24d505660408c51044e001c06e818f00ed04c60988fd7289104fe09c800900020b4c0228d29033e001c06e808118a204fc69980fd1a7e0f8c0aa89e900e904fe09c808b1a56002416980451a52067c0408c51000a010c0aa81310e861e5c182413985a60114694819f000e03740408c5100be1fc4809871b200a04fc05a813903ae34ca09fc0451a52001c06e808118a2017c00280431a7e03f4699906d169645ba09cc0451a52067c0408c51000e037406080bf000a2da405a8d331a6a0b8c17780cf1a5a00f4113818f20dd033e0e58b42816b02041048c5080ff001c0228d2903ee34dc06e800500861abc41783071a560b1c0be4045800e03740408c5100be001402180b501fa34fc0678fe900fe01145c482f91a6a34bc17484e11a6e34ec0ca828d07ba360a03fc007171602d2022c0451a5e02046288141008a34bc09c814305a6033c7f68007016a03f469f80dd0102314402f807f10863f4438f8d31080a34dc0ca828d155e1fc46a28455069d04f62c6856a827302d4003808118a204f469782330d5604e209ecbff019e3fa400380b501fa34fc0408c5107ba115c56a83c48273033c7f48007016a03f469f80c5010231445b482330b9649e42738d3b171641ca067c007016a02046288b69019e34bc11986ab09ae3ee481a8b45019f1c6c0408c51028201fe00380b501fa34fc06e808118a2138426e8d3b1a820f7422b819700f601fc0a7828d1a6a1e9c69b40b597fe34cc0228d2f080e0a040408c510442118c0cb807f800e037409c4045800a010c48c8ab70299001e0038d3b008a01fc23b80cf1a8101fe03f8d37008a001c69d806d008604f46948199034234ac6a080931eee05646a2407f808a001c0ce8d3a808b04fc69f80b5000e34ec036804500fe34bc140808118a20884076800500860754698815b1a7200fc1f1815f20de256438d808f0016172c7f68d3d0776080c23882d323d234dc16a8d290a0605320adc1d51a62025409f8d3f016a001c69d806d008a01fc697828101023144076805f00860de40ad9013011e34f423891e901b634dc14f8d45173e01fc6978b5f1191056e0ea8d31012a04fc69f80071a7601b40228043038a056c1e891e901b634dc14f8b9e82b71d840408c5100be011407680b500fe34bc14080071a7611c469e808f0e621d1c11080d903aa34c4021815b1a6e07d436d83691fe60b4c18b832d040634ac00781f902e907d6022807f1a5e0a04076808118a2017c05a80071a7611c469e808f0e721e6423c86291a89056e022807f1a5e0a04076808118a2017c0038d3b08e234f411084771a8247ec0ad41d5827e34fc05a80071a76011403f8d2f05020204628822101da017c021808d0392286c90290130b961dc43f3871f02be34e41bc81c5250a0f446a280d91e3e08dc3148343220234da0e2c08118a2011403f8d2f044204fc69f871f02be34e400383eb1a75)) (q (ReplayFast.packedGroup 6 0x1d7e2f183028ebb0bac19d87550daa1b5c3a384f50d5e12d439a9253040e15fc446942a8eab13e418a474d8da2196c32a849f03890bae186833b0da21d543a386d708220d8c27a84b5290e14d429d82eb09f213648b0875d18e6004c3a68eeb1c223ba4676844308ba039c8b48eec8ebb4a1c7b286ba8eab15f4a1282df8d4e1bdc0d382de8e9f37040a88e108e9b0d8c0098dc1031635d23a5c6af096a0b247dc873506051d1e04184f309f2296453d81bd12c51cc657c81bb16590a2614682891d191c3e18a82068e0f100446740838e0e1c3c27c913d0e0e1c3c26783af278a1b4436b833b09ee13d439886d50e6a020c18a86af096a4f349b193a126f21694103408386760d8c187808318e6004c7788e111b8233b46b5803b01ce3e04390818b00ea35d41f386031dd91c3e19d870708321c3c2d387468e930d0c41647478da217142e1826b20451d0e25a857d19c61a9c37b91f7034e22323a0c73524a51cf65278a5f259e2a7a387c5a70b8a47248e747078c321b2436887070e7a13ec27e84ff24c22a1c3878aa314de0e3c34990328e7b186439bca990376298239ac4dd22c2466a396c72d0e691cce13086548e6315f4a5c94250d4e458432092528e1f2a94386c63129711c1e27c84f30c321bee54c8a61037a25aa17dc2fb0a751be608a81828987150c26146ef8326413a376c3db10fd1b7e347870e881b1034a1f46dd867651b236dc08d28f51a7607494588b9f173c3c34683844247e2332c45d2595198e20d8ba68ad70f9c2b5464988ae239a323c6ff2315057e355815e8017059c005462d8aba4d32315c5ad1cc907460e88fce8c53037ca2146258072519230bc5572339082e1fd820a8c1b1a9c8a0460381ee525a2f5c06727b5177e42d86de8bb311cc9d545d585964e2a23dc47b20bd173e2f593408b9b1abc9b045af8a8648622cec703252d164e2fd922e8b230eec26a85e326b115b602b8fb0827301a404a81cd020e015c01a8f9f03560ca409c90e88ad700f41158acc8a7b19dc68645198d0a1c2c35a87f50cbe4942289d1a301a6205c30f87ef1f561642277c7050ab64aba276d2dd21f913ae2028f47066113a602d8844899b0ec41db80551ee9120e82b814c88ef19048b842d182220b42238c61d296d11be1d185c288b702347f1444b80b2144a20ec4cf024d081e18083030542081a203cdf902aa330a202c2a104310fde0b99440833b168c0ce43c98d2e1ad21e3c57d096a46b21e1c5a10cbe48cc30843c180fe19eca1543bd9e8618521c3c4cd06190e161fc83b08707115c8b443758c9a1b621b5c67d05960b249904351895e1044a4384d0869f3ed4418878b0fb64d2c18e42fb82fa060c0d4853485eb0bd417d89e2869b00bc019931123520eda182ca69072a29aa17dc9d505ea0e3c4eb42f980b2448a17ac9d313a90bbe544811d12d90b9e2d385c50b86016c82342dfa1e21bda16ac34106922bda159c469082d0a6e38586650b710a3e19d823f297e493a13acc3d217502a602880a8846f18c4119c6a7267d08a630a827908ea4a0210ec4112275084628084f7239108362d9807e8417059c4404209809a020a102c6c524f5080e47f93ac83f308fc19d827883eb1c147ad41d79a9e016c89e41d583aa3ad4745821d1a4d075646f8cd30456399a0e9d467275a166494841c78c5e4fea0e2c635224d06761ca8754831f0eac17541758cca3d720afc5af079a17920adc4e10605056632e9306828b00c44824141823a2a0a004c0091ae6358c1248d6e827f2ba430841398b621f7209bd1af289a183a067c06b019d04c630e859c81ff187404e85530ee9030630f94048173090c923913c816b08fc30a4081806a16cc121807f88221852022c6cf0892418c2274043821205fa01bc0ed0289004e2ea869d068a0d244bd400b80964522004c0091d72093c73a400984a2092c735400781de451a002c0552725000e00282d3002634bc0228d290006001c0048fc71a5a198c5e04009800a0b4c0098d2f010231440018d33050a09fc0048d451a6234ec6a18f4715a6177c9488d3c800b0114694808118a20554001800701ba00140058d3304fe0a0c0048d311a6e34ec6a183df28b247d438d90db1a55002e0098d2f000601146948007008634dc0058d310cc634b40e581368017010c69b80131a5e002c0228d29010231440aa800701ba00140e991f51a56429401b803d1a5a097c0f54043800e03f469f80131a5e002c0228d29010231440aa8003017602dc06e829115963514039871b1026120a009cd35008a34a40408c5102aa001c06e80131a5a416c39287cd00060a1c698828d1a6e0a3c6a280c1122a34fc05d8b691a8618241f38e63091635042c48e2519d20b8492b401380060a3469b82811a660a1c698828f1a8a001c06089151a7e002c0228d29010231440aa80dd018a010c8f8832d1a5618c46a1836907ce0b4c03d8fd720d9002e00380c7018a02fc3be80030176001c05f808118a2010c09f8d3705062efc6998d3f041202d2004c003050634dc13f8d31050a35141408d2f144a3d62001c003028234cc0408c510442002c6974003801202040a0800701fe004c69e81311a7601146948c51027234bc001871b0e763fb425183bb0b962d740994013808a34a4040846108be004a001c1391a5e0114694808118a2) (q (ReplayFast.packedGroup 6 0x1d0c3a7ca4501061d1a3a1c0230e8629740b9874e869f15841a7474f8d2e3ea4407878b2882202419f823714cd1d3631891fd1ec6183a3a1c3411e96203c3c5818528811cd623a84168dc317dc9b9463b841e18ec9ac45438a86170a2bdc2390c25159e33e90e48acb159c2b2457584624eb22b3c5fd0c022bca2b2d2f51395150e8d081e90b91130e9739320869f05cc2a3834e810713fc041412981964de43578fef02510b7e06f88d8828305044b342c3883e115439f408385be020c27e84f300460cec12381b512ce25944ae896f0a860d0c0b9834f0ace1594349834310963ea437281b9101e1e2c9d2831f05860a2c22d42ef8fa2198216fc08309e613ec27e802306761b5c36882df036a259216fc55105be22c437192bf023a354c35385750de61bdc4b3895d12c20a9419f817305de130c1af895b0e9a5102177c4ab09821f5c40b8fb70c820bba261c38f12c6123c2cf42df8dc2130c35385750dee0cfc16f81b512dd130e0da897085bf05c40da896682e319840b987cf0fae1e2440b919f0639020e27984fd0046020c36884f309f613f452e8a6714b629944af8a570d4e15d437984c30fae205c7db864114c5020e52e8a5b14ca257c08e902680470cec041817100460b7c279873514ce15ec2a88a5a8af73d7c53242df85be008c27f833b0e6a020c27981b512e225942a88f5e85bf05c436b833b004613cc27f84fb191245842b78735096a2aa416f86af2372494c18a857a8dc725bc08e8a8a8af7049c8b0875f111a030c0428c7312dd0b7e0938363061e27144b791610e9d008e0118763010605c42bd82df0dc5008e3b1833b02e2008c357857b0dc61aac54d8a4f147a4ea44d846e38dc62c040da87428dc706ec532457b80461abc35581710676020c2bd86e28e7b29144048a348af71cd42bd81bb05be2992371c33b010605c439a80230d221aac357857b0d823efc1238a9d14be2a1454d8a4f117622fc51e88db0aa24ea4371948b1ec2119c142819703721c622bdca9f155215ec3628a548af715348c440238676008c39a8211953e080e0dd8a6680471d84011869301061b0491e40238dae12d401185370abe22f42bf857b279a084406940238676020c25a86d7279a080c2af857b0afe05f401187610d0a1d8c360873d0ffe20c442d82118c3e084239ec54d06761cd439e918710651d8e19d873514ce0cec39a87668ec305c43b28a648407080c281840c890f1a54243420386761b5425a916109e21b5c92985ad085622348d693270a6a080c2f091a68ebf1b543af474d9f423d2a3a1c4f913311a6e1a0944085bf15347af42118da20b7a0b8c33b09fa1cd419d821109ee020c0b88ae3149229545258a4f0d8210d42808a4682e31b4427b92e10d8a1d0c280874d0d1251843c2879b106205c45408a75086a2a7a0b8c6c5103e1e241a1903b036a06ec4b488bf0fc228f415f8e432916202434d8f4905b6119c1458171106d1d360dd8a848e87296452f8a5b086a140452b44358d120e3c24091c7031610d2108c501042110362068731a552297a206c1b704eb06ec4af421189fa13dc35084b50dae4f3419d86d5235a50ac208857f111a05f442a86810036169c8918ed904d2028c0e2861283cb154457e40838422140413a81e50ade157c19d873501061d0c39842758422125c368865b04de104435d42118e9a08440f2857f04ea12d4206475da50e4f4486384508e9b1d340f2856f01060c8c398474d84ea0794108833b0afe157c39a8083096a0cec3a1840d8dae0cec20693cd08220bec011801b076e3b64137874c8e872964524874915010b7e84886548423079436b833b05be1cd413a80830daa08443a184b50822169c9ba82fa8e8715bc3988a59149215bc2af87430b4a2cc47d4880d1ea24b3c0dd8b2e8e8712d49ba91c905f5084636b833b096a1d0c01885a9081a084417d474383ca15bc42a86d705be12d49e686d50e66169c9d0473383d2353a0f2c743096a1b5c29a82df0676466c8b091b9070201b435793cd03ca04a418082fd003a223406a87330796084a399c1e505be1abc25a833b0dae466c8b091b90e860bf492985e10da21ccc93641e58e860b7c25a833b0dae466c8b091b90d5e079428092530d3e0b8c3a541e583ca12d436b853508220cec8cd916123721abc36892530c5e4eb43a58261111a196418a84ff264d1d2e36a85e3060d1d0e19d86d723361cd4368903f23de0a9432a4735896a1b5c36a86d10afa52e43a186070a690b7e19d86d70da21cd42be82df19c51cd63b1833b04ea1cd41b1875d14860d0c3a581bb14791d2e51d84fd09fe049c187874b12b51d763b1833b0e6a1d743b081b5037625c427f8a9e8ecf06ec54f475d8ec61d7428284ff0ecb06ec54e475d8ec60cec13a873506820d8c093876509fa25bc3ae8a8a8ecb1d8c95481bb0ec71d8c532850509fa257c0db8a5e8ec728d4533833b0e6a1d8634d83490dae20b47d4855f101e466c3c593f28ebb0c3c3a5c11d1b811cd652287350e8f06ec527473589fe1b860da895c85d71b84816836e84eb13dc3a392690dae0cec27a84b50daa1b4417582750afa50943a191611e5e46e213ac2eb06761d549b186d50dae1d1c206874b0d5e12d49e6875d04ea063c39a803526f204a41818119041e47ba13ac6d706761d1c25a841104e9) (ReplayFast.packedGroup 6 0xb32422c0172609210e00b92469083005c84a483f802e424241ec017230920ce00b8f76905f005c89640db802e036a01ac017006912ce00b84b28fdb0e544c247ad8c62104410e858f281a19d414e86468e831a9c3a047978c6215c43cb87ad217219dc35494010fda50a240fc1bd131920760dd8ac290372b440dd8adc902f2bc40dd8b1a9027005c90786310dfe19b433780150c8e1bcca00941b0cb206bc14e9070901718c484d48038936200637f918c8feb1bfc352c6310a861a9432947ef8bfa17bc4ec47e9802e18c437f86530a86483c445860f225a19d432346a5802e1aa493e912d0de511de352859908ed1f6600b85a70822185412187d90ee20eb489e47d9802e10442d38615048650ac1968795064e0eb41cf94c081031e541ce83ab01011e5600b942b02f246b4208855922ae3e7424f8795038a0904309432d802e50ac0bd91ad08220cb41de86131eee127c05086ba8f9f08fc97880b48f9706ec59046f98d821be453a47c1875e498c26840ad815a491402884d08f7702b492280530b911be637c870d8dfe1c323d8c0170ee2506401a47ad8aaa15c433d86750a6a181c3cb4081802e0ed4a15817b01011ea634087a7802e3d0a3d2c64127f51e5e2b891dc8df3005c361863112120d643628a4683030cb40c0453d8e0a1f0217ec0fd211d01b61b9839680d733dc2c68cf480d315548d940258aae470200bc025036a005a033c457077d009642685031151005e03488f900ce005c01292d503e1019e3cb806b00ce165443e40698b961e9435893670f2e01a4036806b0df101a6034879700d614f419f82fd11ae1e9c3d2453d8c3e1e5c036806b00d21ea446b82fd0a7a1eb43d886f123711ec63d2880712011eb62e593650f491ea63d2879700d61e9e790887c8f4b23f4381879727f21afa3cdc58f0cf646b23cbc26311e117fe340832f28a117ce3cb85f3168217fc59345f38bf217cc592479793b627dc2f889f88ddb1bb469193f11e7117a633e86790cfe17a499792bc8ddb31ec3768d188f2b124424f88908f271a3497e91168b5716ac0e585c48f0b0d7c03e43598d4e0d6437f82330ca61954379835b20cd1c5e1a08cbb0e2e1d223c0c6cd0ca506b649483b6801b21d400681ac8a5f14bc239937a8efb1f749e4477b8ef638a422f8e2c8ef7118c22e8e3486330c6456c47758d021dc625e84bb00691dbe6bd818b1b8d1db605a847523211dae02981f08ecb05a420e476187d60eea11ec5b3047a18423a8c0951bb10cae0d3832b11191d3e074822d256245ca3a6c68f22611d2e7a58f5323991d0e4dc81e114211be678794151d411b867658d8f04963b8a36fc03b01ce055c0394665811a09fc80946458cca425ca0745678e0a156c24d865b089a03d421245438dfe500a291c54325ce491a227c23f2809112633c867d0bcd1096226883d089105c60b9869a822f29740b98a448107060c0c09167022e00c406b83d109e1008e011817114ca020c3b2431d8f161f6c18e866b10050e8e0d4818084e316b436f418d94da06ec52b4171810605c452f8505036e257a0b8c08303761414954411d874644f204cc87915bd008e041833b0046293c0dd8a448047020c011811d02e22a3c2b38a8501321f3c33040998dae008c041811d04e205c42b38645151e2a14255817325ee1a143ec85250a460ffc2af86e1101e1d4490d818d013210942278a7a8dc3140c5368fb723462a6c70f8a9e8c8b2a3c54284ab25ee0e3426287d7102e230445e8fa923461a5454f93d7153505c60118171037629720b8c271023a1b440b981bb02e2159c52d86611f464c522b3c4f904e105c60dd855f0ac2299c35386f7067e05c427c8a5a84e3020c13882c384ea25a2138c083036e06d452f411d8106047446081bb1149047616180830d62047428d80830586008c17082710a272a14210c1bb14b50b8652e81bb151d09c6041811d00464bdc3a786c50dae05cc1708a6d1362180498386b9101e1f443ed80270a4a0e34210839307fe29ec54c844f04e21722170c74f02e6020c08e802325ee1b4417085670c8a1584289464594ea18044dc45678d72203c3ed85af04050b8608e88a905c21abc3a786d10ace1ae4407878b0fb6149498a83ff0abe1bdc379833f063e08c432286150cf63cbc8dd4567a7ae1b8453885198c0226d208ec11d01060b0c281851914b606f44b2411d81060b0c2818519023a09d228cca85023a25a2170c74301061d8a161c0830e861d8c36b833b0046020c08d874f09ea22a425684d105c20e7416186af0df206048b380d703524da40d3874b07a10b0e256818f09a20e74161937906fe159c75b42c3812a025c45c913b1182229416188d286ff4de401a85b31d6d0b8636b833b0046020c08d87430ec213e425684d109ea0b841da801b00aa060c35883151aad0b863a786c50106008c97b86d7023613d419d87430ec20b8452b8a590a322982170c11b0dae12b4268837b06fe1854134833b004600c40c186d50d5e42cc041874f09f21d3417045198bf6186428c42e18236355c1708d590686266a3a6c37f0e991d8627a88a9095a13449d783af0ec652f43b04763947a06ec51a4761895a4de475b92232342159c0c080d703520f449b4475f8462447a3a4c6950bee1aca161c5610e91039607282c28e9f0cec3a747438676)))) (q (q (ReplayFast.packedGroup 6 0x4b9c31983cd0cb60ae443281e9015e207c7ca884d223d0f3606083cf041e18cc1e6870506fa0084252842b0caa44f487a85cd038910ae06084a5041e193c21580af280910ae060849500420f3c41f820f0c660f341be85c91ed617321e6c20f06fa1c142d2842b0c720f3432d4639841e49341bc8caf0c7200842e6883e8c671c14346908b0ab6353c13591b2879f083c06083cf116218cc019863a8c67083c06083cf0c6622c626e84ee8c77007c0f593c28c67169c21543cf841e03041e7913d1a9e016c38286330d5e1a340f58fbb26fe0ecc7bd843d0b3f134c2cf4633893612541be859723720f447b591aa879f1c1409583cd8b4a18ec35783cf0042126c252837d0856036c1e685cc8c031a342d3937487fb293c1a18a5e827f483409f43018c6649fa067c21315d24bea060c0cf0c021ac410780c100420dac35783150602052427084d70a4622c47dd83fd11730fd489e43fd8d1a00847bd85eb10860ff2458c0210b924edc421470f84262ba492540cf8c02083c060924d125200841b586b1019d180628180c08857170c89285c4818310ac060870f0c0206d445846018c02233a37bc1a72139030627c842b01821bdc10788650b4e22e245ed25f04ed22e6358820f06fa170c8e4805b07660de49b7855f01a6187c30748b19b2a271a454c8471d6d1c3e38785f70c02263a387c9430bea2522273c39f0b850306060842b0d62083c34680210a360ea425691bd0d5e17242e180571f1621f40a4870e86030c0c273830081830084107881f073e0eb4423842b0d5e1a3437b88650b820c748bc85ab253a0cfc06086e490cb353c1074849852a5152418c49f0922036a40fd13d041d1bde4fd89c089cf16ac576442b8d62083c926892900b6169434680210856146c9e284ad10fd10ae27c820f08561694926852b1579033e2d286ad0d1a00849119375019e139c9aa442b80424934494805b073e211c2d286ad0d1a00849ba842b019e4a522bcc6a906be15e437b46a58dfe008435247ef85523a9a3a0c6a90c8d083e107874109f6164a3a0c20f103e21243f78741037a20c2424c5ef0bfa27c44a481bd139920c658285f71395207e10785030b251d063a089ee8fdf251c2fb899c8e8317dc59c45938b261fbc2c9874113ad206ea0686128bcb0094a1e8c5a879f18e41e785e4901312d42bf9368900b030c06385868f131a3c25786808f031a3c259887e8927124c25180da8cc34e9c2b2435386a60d5406d420f8c5e083a31bc02304f10bc6366865a841f0bc410745ed8c5e0bc61e582f08bb720bc32945738ab21aec29a80a10ee11596139876b04ed093624a80da841f083c27c820f09e60932107c20f0abe159430f863701a619822b2c20f09b20bc62d688f4849b159446785fd0c02207c58e420f8c5e387c10785650d5a1ac428d8143049a176c2f284d5079e0bc42f182bd058e19848d1880f0f164eb4118936d0f110bc63c080210d9a19540a582fc849b1ab4442420f8c5e205c1d884ff269e1ac401083150bda083c40282f510ca3bec12685730aee136426e859701b63bcc70986571dea03742328b5122d233ba126c5ed0d5a202417b82f1049a176e33d85db09e1205e382929290130ec440282f5109226e22f6c6ad0bda11240ad48058bfa180453745418d2615042b08f9a8f971b3c32a44e78cf6139c9dc4789948e17ec528466194ea17ec55244ed895e1a3c27645af820e0c0a18ec8470ef90b7619d93e485b74734969935085b3153453642bf8aa2154c587424d885623d211ac34927a615840b9831d106108160828a7283cb16bc0c2866083331aac0e941058ea20264082819903ca13cc8d1881b101e20343c58789288205cc40b41e58ea22bdc3e5850b1151066655a81b5037625dc2858ac2820b1d4404c82050d2e04147d4880f101a1e2c3c182db029e22c440d82bf101251bc4ee82dd05b206640e48287049a201434b8fa9101e1be40f292cd046a40bc87348b18f962bda16dc51b020b08143a884ff020909368d188190f3e20b43728467101e1be458c8af328c20dbc12681b908b5041634b80991152468c41686e5101e203440c84670f161e0c3cf88b1057e2024a3782db05b2022c0828287117240ec0da8836917305bc0b98c8915e122c656881b512f922a657b81b5132508163a88099158e2b145558ab515821a4c41685510abe08140dd8619158613bc55f48a5882a183a402c2bf1e963cb43a588f3101e2064233878b0f3e51bc9d2903b04fe22923c4c3491ea21e24402855f288205bc62d48a581da414243cd43326b10b562a88547162d026604c8ab501320b54568409981320d0443c8ac69123459c183488f8d520d5c32343598c620d623a0c5f71645046608c818f006915f62be87409117160c06d4889835613c23a8ca57101606ec5364017802e1d423bac0170ee91dc600b877086b3005c1ac477d802e1df23c9c0170f250dfe00b837e8adb005c2b64523802e148a094c0170251130e00b84c2877b005c1de40b9802e02e21b5c01706d50d3600b834c838b005c0e24887802e401a002c0170009220600b94168477005c11d487f802e274243ec017234121d600b889090cf005c88b4863802e523a42dc01728a5215600b930a90a7005c8cb484d802e4e4a425c0172741123e00b848e908f005c9bc42cd802e) (ReplayFast.packedGroup 6 0x496c2e789c88557186415583c88ae34b8447885790ae2141c2f2473d8a0e1d1a287c61911ca4e444e9829a87933ebc52a433582e218640578a450557154c0fcc6c5260d05c60b888e509e64b820b8c3c90a1e17f435882ab061a28e434b86b3101e05c419a81f910c21e946308dbd0b290cd62fe8a0310d226320b8c78b02e21e5c32e42ab87922a04358850f061a1cf41e485fd0d2640c49c8880f101a2064434878b1ea21e0c3cf8a39068a390c8e69351115e22b423382a9055e0aac0d988610fe229241b187771e924fb419a8e768e7b29641e4c5530c32143c2fe829b072a2604358830d0e7a30741e4473da722353c44e8a4313fa28ec2d58a330d8a1ad42e7873c8cbf08c49b6450f9356186428785ef0aa6269c01089a310de21cc4da81b90b9e26e2287c5530c32269c14d839507224e4447b89ad0a1e141c955465d94b206ec53d41f3946e17b452041b98d0a1b041a28f61036606e40f98829050a119c913429b8d0a0a6c32f865d11c1275e52c850b13ab06d44b1417194b228e4524817114f123ae6e1894e8fdb23ac3f647d9a97a1f62064c01b0191103e2d8840e823312c408c44358a9e10d22b9c0bf0ae518fe0778bee8193032431f47b18a721ec22f2cc5b025a179236ec23f0dba37424c6c1e1130116ae11f94bb132e263400d801f004a1db433e85ab23611db605a876d082d274e1ca8a8c85bb4f4ca39833f0c3e0b724c0c17513021ad24e8c6191f5d272653f8395151121e62d6887891df0e542df4871813a2a023acc7591cc521a630d86191405026e04d816b11dd14e604980970a711fe643888690ff10f3642683cc840f052410348a98c3e4fda180c5a70c2a0c04a0242a784820a9a0a0c4c7004e05021d7c0a51b8d0e861d783a1115107ce34281f2938f1a3442549c5946228ba4e1d21b14952706318940493433cf435a499d82e60c7a114c33b047e08a24ccd04105bd265ea5d805503f126560d480da90db18bc29e4009812a008404880088a4f20fc2a140098012149c43644f182c613c24c8c3bb250a184a31dc9e7013a268212bc25726864c322d5c16d02fd111637488a48157014c05542b7818a0adc14e863b04ee111432c42158b5608524bbc48f1ee9011602293cf12ed260e15289848cef19d433b898313090a86150885293131bfc31889890c8d23ce33d85b1076a1342202d2a32559086610c840511e5263e30886130b62105a4c6d4bb00a207e24c4d1330de5017601e805c930f07143084985a3de4ef429b4907806a10541de48a5920e02543d388a50069260e152829d0c21260632f894692f316844a248fd92f2251246dc55111f915f62ab84f50af9123635885fb0a7a08121a0c34111b612324bfc6190c3628824bec33106d20cde19881a7066d25ee1dd90f50c1d25e601782fa8fdb261c3f6898c894b129432d4977a4e200d21a0cae516060d0456449758d821b145bd8ae1013a2872434c61b10d125ce0db81b5160125667608ed50496360246fc72d11be13224a9c999037626024a3c6871ef925169c1860e881f103c30a49418826458a499d3ad077524c64c489930ac2262a496c4db0d011e46231834c80071e4496383d91ab6000c0c38da892330eec94291ae922b3534701824b1c15243e01883b690f318bc43c93ac9217154c966490999863a641ee8e9c920f184430980970f4d241602c83b6856b250c4c7899112fa25dc9d4899280e70a040748221056a41640394901807600e400146ed81ce070204dc09b0dd91e063c08900810b03ec042490199f23c241ee8f0291ff2bb418146678d1220943fb83930b72199c90948a990fa22a22a2c9630a8a259a47ec547166923c62a988f091f7151c54b48f98aa2151c54148f78ea229d247ac2270d8d23ce15186f485371acc40788110fe60a6a13cc095012209e2445ce1b198508ce0db8a26842f085ca1382a104651f3e4d381e113fd0ff61fe8a9e8be7161444541058d6204122c9c5930be51c5e34a871682eb19740ba401d8056007209ec45902790e0e07383828303069c0c0470189363dc2316c33b0f9d033606380cc8af31c042bc44e78b52139a258c4b10c5908a6114861085371a1c14d46c780be3f32098c55302610d361ef94468173025405c41758d8e05d200ec01d06990d462ac835090c703b45a64007832e001a09ec19702790cd613f8ab884770cd411d40cd819a218a42dd4bd10b52156981885491e3151c53c48ef9df23c0c1ea8f0891d70e4c1c8899491cf1cb430d870884db219498e9318815709b4055428d851a3ca2472c5510aa629da471c503272920be41786f28dd7069c37548df8bde1c9a46cc58521d5235e0bc87fd0a7219fc74947fd82f214ea393c7270ff917a633985e891a70fac27848538dfe4fd4429823280fb0d6c03e473d8d2e4ad208bc1170e7922f62f785fd139922c62a9854d13c122367a588190f3e1d2c93b935090cb1aac91f481f8df252dc590409b8136344468383e11a291e069c48cf507be3bfa352c4ad0aae14d429d87890afe223231fc77102ee387231dc8bd04e518e6382908a8c67028c22645cd8b820c72215c5510a9a2a12179c4d705e502be35280ae86bb0d7431f933c81830e8406043cf8752170a1e6c7710a69083e2e0877c818316941d78780815f030427d80c109e6083c0608705079e)) (q (ReplayFast.packedGroup 6 0x49fa2c0c2a328aa216417185e88a870194047845d20250ac60768251036a0ac21adc7cf14c101f631886ff241e1fa42a1880101fa11a403e835b280219d4417864686b70a4c420858121720d6c488817080fb1fa440084690a8603f431882b3131e00cc149884100fa0912207d1b10cfa02d21e1c3ff0ebe0c820b6c6690cbe0f0a0acc33b0d1a17942d3844f047e400c2078855059a0a948d8816d02b23d3c9ad462d804644dc13d45b98b5a184412f81ec8b5f203c40687db1ea21482071c0e30cc915ee0748281069915e622a841b201515c639d8fe908c620ac66c443988721b622a9c9bb1379095e15682568aa3006c4874527818a44d228ac05f00ca33c20a2c1450246211c2d7450f9d32118c74f445b815e201a1d3cfad0b85084e1d3839b0426210a143c1c9050e116a275d20d15da0cc225dc68d0cf616a4103c6af108e081c01a421382920d3c0948212869f1abc1a7448d88224dfa1fbc2cb21ad0ef64888986876f016c01a43ab8b4e163a09fc1cb027d0d861cf83ad108d0d660e2865286af4cdc4a7434f85964f2a196c39314ed0c3e01180a30e790b76163918e83e71aa40f942db858e0d5c8c742b78aa22592126c0fd049909a61af8830845f49b430a864326f5084600c802d076e4f3a0fdc6ff0c62484432386f3035e20c20f9c3571b8906e633f877c824b3dec01a411780664132082cf190ba63a9200ec01d0bf608bc3b48105045e045c31781c7102e17b411785ad0b1e00742f785fb14ae20745008a75114e4bdc455861b0371045e00e85fd0bde08bc45e8117092e26fc4468aa6822f00742f785fb14e1041600e85fb0b6a04141178125045e00742fd85ef03e617ec2da8105022e17bc0fd85ed0d62237c5538a9314a60d3c54d41fb8bf616d408285ef091a21b430f8aa70e96298a08bc5ef0822125ca338aa7111a298a00ec22f003a045c90786ff03f60cec11f86dd22760d6c205852683f708bc08b801d10261bfc3188023046e23640fd82b706c1045e00e85b504d20b6c79e86b3101a20647a88117042208fc19d879f061e06ec52e82dd14690c3e1878a5e822f3cf4359880f0f16045c0dd8a8f068228f41fb8a4e861f28f48e693510c3e0aa42bc42db84d208bc00e82db014710442ac8071096a49a485d91ad03520c3c22680a310ea07142bd430f8c9615ec41842db84d208bc00e855900e2008c39e4117822e299a14dc49b0e0a18bc9d68659002a09840fa4269845e00740bbc02303ea005431c4159847e25f2040cda309361c142ad84110e7a3e742268055014609bc134865907820ef40bb81c4803b08bc00e86ff01021d3419e920f06b10206117801d024a0a6c117801d078e1d4404086b9101e1f445029335140d0206599861b02b2020214dc80b0039020630d86b311f2203c966829b0d860e4c541401d845e3cf416d801d065a28442ae86b3101e1fcc2da861b061e16e403884af09ea0202196c22f003a3cf416d86b3101e0744360855d0fe6186c96692f700e212bc2dc87952856143c1d5817b0f4d007679e822f003a125c19687a51f3a0e34508861b151a154414d432d9e7a0b6c28a81d193fe06ec504401d9e7a0b6c359880f003a2844343861b151a207c2a891c4803b3cf416d86b3101e1f4428a862d272200740e882a7944606ec51741d194020e4c46e81bb1389007611785b50ab2104400e8f9d089a01541db85b10976143a00ec22f0822519c79e82db0ab201c431693910b6a127c3b384b50aa60cb43ca87fd0a1e15c40e8801d1062071433e865109d60a9a3b3c33d11ce15c4952864b0d93157c3cd462d8d9218b22a9c4b521761ff419381c50c251456360861b0ecd0b6e27982da861f1acc40788fb0a290b6e11782db0aa60c3c3d2c8db0d66203c5088515a59a0ebe3618a96861f1ac411785530d8240c447c880f259a14541878127075d0b6e3d2822f09361c142da86f90d66203c40688191ea21e7c40a82d5259a285c51582db143d20562088f9d099a16c425d850f11ed1e9611785530f4a205c30f8bc30abe13ba3d2c8db0d66203c508861b238a2a323b4c751024b18c40924767885626823a3c55900e2179239ec55908223e9c338866f0a6a38742c781a90c6a0714319c8310c6516e62ae84af08220d4417d838d005e25e42dc462da062203c360868708561ffa290d473115214822f2c411016a18b433d832c8af308f42b245719f4e19c4337850e8aa710442b3450f8b1e46b41e4c61f26e108be2da822f07921972117c3c9045e17bc2fd8a7f10da29a2117c3c914b228e434b81710d66203c3c5822f275a08c47a48a49038e07b2117ca5914721a5c35988190f3e20347a888150ed2203c3f9817103be29fc2d185bd0e0a143c25082db13562a0411782a92421143e534839313ae29da1e4c3c90bfa18640b881df204221e44da43c98aa618640b881df13010cd637f921085d70ffc11886148557203440c8f510f3e0baa0b8c2ab02e2353c27f873685570aac6a78171036a25aa155cd4f02e229820fcc023067905c60fc81710cb907e60b88a5909fe27520b8c1f902e2223c2a98171015e0aac30c939114ce0a6c1c888f70a0e1d9a155c171015e143a0fcc171015e353c15581f90ae223920fcc171015e0cd4155861905360e541c88751079207e439e43c985361a1445a89c3101e) (q (ReplayFast.packedGroup 6 0xac405f8be500ae13846fc84d509be20dc7bd8101006a0e0474d916d048e3eea1d3c0fb074b1384203410d998618a420384e1021a3a62087c1871c89027e38e87290e360d0474b80fd1d1e0a1407d8cc300be03dc6b38039011203741d288630fe23a540c98df9021e027c211940b1d35027e04f824b23ea3a321d2c0c3018a02fc23284611d323a6c9378531091e1264402862b07750dd69af856c85630224661805f0fe21ddc01c8e8f0436397c15886c686830d041a6c19703263a7c26e8df886830d0474c846501fa3a3c14280fb1986017c07b8d670072022406e80c31e461c7c1a686c70dbe053c20382e71b6e05247e2434d81f6330c07e86831d1d0d260c58db6868303f4747828501f6330c07b8d670072022406e80c7017e2f941f483791f0a136427084d51d3e37e42038467032e1b1c41b821b02023dec1db42e79986101c0ab90e91b6d0b465d086d8857702bc952429982a62662140c40b216a46ba13bcb09036a267c0dd84ff167509ae67485d90c25094e0bd89068477169c2ac8411096a1f6447e4229a2aa29d20e1c531283d051e0ab8d9e821b44a41e28efb0ba63a5a082c1871af503c689e81ee817302e44db4045806a42cc02240b9a8b6283a056c6bb12ee2012055c5a7047e1724114807f132d026616d815880d70b9ca02401384a645f40098417227a353c06c80c708ea0c0494f86568027094c00986570c0e1714317813f04a6004c32d86cf0e06443c32b86070b8602e41d2917d0c1618bc4c8806b0156171402d88550c3e0d2411b809904ee0c3470d84f90e0d026662d855f074a12bc056809901e21b9453281b509f225ba078d2e301e204140dd8b3e820b25d49848105028e35a46bf8d7d07b6174459441059b02256478e86b5085228b2078cb0b161a4bac57b85f51b01026604c872706821c2426485f517861b840dd848115f502e611b82530026195c8be860b0cb61c0c30385c30c5e1714887805b10aa02ac1d9830d01720fe4200855281733b3474a8eed1de21d841fc828101e23ba46768457069902ae04b82530026195c30385c50b86016c8be89c680d7094c00986570c0e17142e1868d0a66194433c925704a6004c035865722fa08dc30385c50b86472430584f9099e082488785c50b86016c42a865b0e06458432b862f13220412035c2530026195c8be82370cb6181c2e285c30692248c305910f00b6215436780ab021a043c2e285c30cb61c0c8878e4f061a09dc7d68c6100d502ae9f7865b0e0617142e1830d11c6016c49a817d1f5a030c7f5806b98e610044504013a2fa025c34680130a66353c035924d0b4a016c43f8fc70c5e4d62035cd4f002614b4346806b04d6097c14c406b9a9e004c03590691c9e05f2035c23b1a9e277c05580130a5a14cc1a48237124645f412980970d1a49640bc8cd51132104c2d3913d273a036c5a886812392016c42680dd0172070c1ba806b0a060a3618586a3062901ae1e983a718e60a34035885f05a10a3663983d312020aec39287cd07d60a321bad13d109a070c1e985a7012e1a342bd814f0ec207f428a82d112020aec39287cd051b0dd47318e9f1dde3c341468f0086eb3bb474e8eff1e120a2479442d199da33dc62e8cf50512022431f42bb920201d211dcd4f002614b42998349046e248c8be8253012e0ffc34692dd05760b3492c823b10fa00d42e193ef0d02073442b8991071a0b4435087550f010b463218a570a224aaa15dcd4f057609ac19e42bb9a9e47c4009852d0d1a0a661ba94048027169c2e285a700261b4436b82d12335051e4388a10802714a4326847528ea472416880970026130c41f81470361004e294864d22fa51d48e482990156170c02d8845046e0aec83480f91c9e016c04b868d0026140c2bdc84b0299004e49a80970a06212c1858c7300263562294d17d0b4e44f4308805b108a47c2168c5310a52353c12986531b36182c13582d08a4f155429890388693094c38286530c0e11d42e1927f0c161c1432d85c50d1a01a41358555207214c4168c33d11320ce2129c5a7227a094c25084f30a55094e89e83f504a5073e0e782d0856b47c432a4253a27a353c02d837b08d249fc2d380970a4e094c4e38dc884a7353c234913d24fe169c129868d00b6025c1bd884a84470ad41a48d19044633221a4c22d04423ab215acedf19ce08947484253a27a0dec234868d0b4e353c93f852b095e15fc62d86511f0a1a4425380fd01f603dc06e86a1056a070c0e681e7061a100428a83490512094c781923b1e1a3b44231819710d61c62129c28904a633dc74f8f011af200e44658f2884a70a240d1825319c23b3c3c88e8e84a714542bd84630c76022412987188c77359c1a68c5c84a722c4125863b04a62fd493d457b9d761de46bb43499dde33b47748ecd1d2a3bc4231857a856b08dc34685a7227a353c234927f0a5612bc2bf8c5b0ca21a84355837b1f0a129c07e80fb110213e4084810f02f60416188840118e60ad44a6894b127e252449e85f50692041440346518d023dec08a88808aff11a404b85a70afe22e432884a701f644f46a7805b0d1a11a493f809706f6169c2bf8651109622e429383230a56216c29784db09f2197c18a87068cbf1a3493c46518e0a208c41e46438df229cc5348a010d0a04c22f4c0e700f515fe234913d0afe) (ReplayFast.packedGroup 6 0x68c0078e9d08b203740728e8f01f2330c2c6805f01f62d2405b8e9881cb000408a80c302fa0cbc746808d06563a54144804f1d3e068c0078e9d01ba0aa412580e519861634080836d031607046db814f0096441a072c00f1d3a013c74f8459000219f433c867f013e03745f2806f00be00e448180e50e7e086c74d84270ca23a5a080c04f1d3e003c74e809f0eb1013e0078e9d02023a5c08c804f19864f8438d8fe90c92043208cc3b7009f04340808e9701e6013c6b34101801e3a740808457021b136474c41018002003c74e810109b2137474c8df9023204f46618f251f02043209ec1191d32000404f80dd018603e47478193001a0a1413f8ea31d1a1bc41948ff28233053c88d814f0002330c0a98db702163f12086d0e706563912080ce95013e03740ca8101198603e4747828309b2137474c8df9001a053c88d4101801e3a7402ec4d900ba3a62020c4551d35001e0218e44800300040038e990202359c08680411d2e013e00780f90cae01940078e9d08ae109c08c8e95013e03740278ce90b1204e609c8484823303e47478089013e003c74e80dd05060654397404f801e3a74213809f0a3a061c72285310c8a3a6a020c10d0202359c0078e9d0002013c1fc80410832107c74d837b03860ecc72284cf030a36da020c10d01f23a3c0808d67001e3a740038e9908ae027c06e81191cbe10b40204119821a000404f80c7018602fc5f283f9009e136c26e84d3270e42cc18185eb0d0217043a89123076a112c279811909ee161c0bd8204821b001c74c810d000104e63e3900f0c910436661800f00ba3a72080c00f1d3a00040038e9901e6330c02ec4dd070637e2003c4d90003003c74e8e9f0b1a3a7c0008e99000e359c0448065001e3a7404f863f00ba003c74e8459013e043466180f91d1e09fc74681010f8e403c0ed410d832e003c74e8459013e037406380b70f8e1f8c2428419083e109c74d8e97043e49fa05bc06f013e003c74e900f0e3e18a40a7840702ae36dc08386491f8a3a5a02ecea300ca027c0078e9d00ba398c3e387c3016e1f7c311813c816f027c8078ab080bb02240078e9d013e18fa003c0011d323a7c0038e9b01e6330c0078e9d1d3e02dc02e8e96816f15e43e287b30cc5017674d8377032e03d47478065001e3a7422c809f01ba0174746883b0cc9017602a8e9b01ea03cc0078e9d016e0174133937f03dd0176661821b00ba397a05bc377001e3a7422c809f256501e63058ea2800f003c74e8459013e03742458065001e3a7422c809f0f8e1f0c80780791ae2001a000ce9f0002043474d80b71ace01e607a8078816f3a7c000810d1d3602dc66180f900f33a3c142827f00f23a8a05bc10d1d3602dc0078e9d08b2027c06e81390e361c943ef87cd09c904e6037809f030104360078e9d08b2027c08687c70f8a1c7c3d9872902723a3c07a80f91ace330c0c0c3a50c5104e604f800f1d3a2f94141828504fe3a547518e8d0272359c20f80411cbe07340c08e9700b6068466181ad06910606492851d0a3e060472241ad818e02fc1bc83ed006a0f447c285d726bd0686341862482733a34154809f001e3a745f280f319863a84200869d0ad61b7c0a784071cbe36dc1338138821b027c0078e9d01ba121420f8d6701ea2aec7474001801e3a7474f845901f6359c07981011986003c74e809f01ba0e9402f87c70f861c7c003800100e9040604f800f1d3a037424540fb801e3a7474f8459013e037404484e11bf201840d087f1017a1f0c28e84850832107c080409f87a6003c74e80c7017e2f9404f8ea107ce0f846618e9701f203cc027837909b23a3c6b383d109c2135474f858d032e37e4030810d05060a1413f8e951d463a342eb9159065221fc07d410d801e3a7422c808901ba217405e8419083e1474080c5991d3503ee1418e950c823f2a04fc00f1d3a3a641ed8ea0801f03f407b80fb1d1e359c661810d001e1a0c16f400f813e3a8c07d8cc301ee359c05f8be5001e0f4c0c58db7020206b4158ce9703c70f9475041ad899e3dac1bc80590bba175c0d684d506e904066618e9901c70f7c75040798c163a32007c34d01c6003c74d80790561003e07e8e8f01ee359c07d8cc3013e3a8c086834d031636dc07183ef09c237e438e875b0e361cec01c80c7017e2f941c083bb1f0a13548ac8401202e042c007856d1cbe09440f1407981ba03f474780f71ace03ec661818b1b6e1c6c02f80c300f20a0c13f8e951d1a061c722810923e5038e74c871b0e76043404f8ea301f6330c02f80f71ace03f474780e308ba143c74d84dd1bf2439c80b8e450202166a071c71b1fd21c7c0718e8d03b7503c3058e9a821b03ec661805f01ee359c01c808901fa3a3c06180bf17ca053c203815705ce36dc08384e109ba3a642878e9f032e0d04086871b0e3e3fa443180e322520efc74a8e8d1d2e0dc417981db00b200d21a0c0fb1986101c0a781571b6e13840838fc52485043606e868300ed027e07d8cc301ee359c01c80dd0682043474f83a72486027c03a83b789ba101a04fc3a71d3211940868e9f01fa3a3c14280fb1986017c07b8d670112037438d809f0fe2064472243a7821a0ac626c8e9e821b03dc6b38349032e03dc6b3808901f6330c23380dd01fa3a3c14283411d2e017c791871f0c3e403c0869243074e))))) (q (q (q (ReplayFast.packedGroup 6 0x222a007c011008e3a742c6800d1d36001c0208e99001e3a5c02183f31985003e0208e99008e02a46b380111d3a1634000800f1bcd01061e980470152359c0088e9d0b1a03bc0068e9b00020ddc02e8e9700ce403c020405d801a3a6c1bb8011008e3a742c680ef08be106c24287c7201e019a020c7c70081011e0088197001a3a6c0058db7000e01b474b8047016201741e983fb07de330c74c80e700ea1c7c2a1405d801636dc04f80b100da00440cb800d1d36002c6db80611d3201e42a180bf200a017492140618162003474d801108be065c04784e100f637e47c08061016e429a05fc0b10022065c0068e9b00f221ec2a1405d98ce017205bc0e7111502c6058800b1b6e01b474b8047001a3a6c00380b71bf2037466184e11d32490c05f40dd816e37e406e8e8f01c23a34145864f1d45038605b8df901ba3a3c0058db703161c446b340dd80020a0c13f82851d2a3a347518095219502de0368e97001636dc0088d6b016e330c0548d671c36002c6db8103001a3a6c22f800707a60fc406e8e98816f3e0439080b100da3a5c00380e280db002c0368db6808301046f3406d8c06027a008ce9f09b201b400880b70152038448440e59cc2218c3bb40b780223a7c03684d9001636dc05b92430316038670d8d66816f3a7c236806d0b2e0004253800b1b6e110c04fc18b1acd00460088e9e80f30384073888b1acd004626c8e99001a3a6c00580111b6d01b626c8e99001a3a6c0058db707a6004626e940f01ca37e2006c09f002210ec74e800d1d3e163422c80ef083202dc85f400d821a004421d8e9d083201b474b800d1c8a022c0c880f901e603ac04b800104fa036c0d78e95052201e414440f987aa115c0329348801b03cc075801108763a740368e9707aa115c0778097000e00040d480db04fa13746fc8193001903ce008843b1d3a01b474b83d508ae03bc20c8e9f0b1a04e2075c01108763a740368e9707aa115c0778419001636dc003847308123a7c2c68485030a1f0c722857122ce37e2072cf831ad500460088e9d00da3a5c0038c6119864f8405b871a802301b474b800b1b6e001c000801107de16641dd9119004a493427f87ed24c102de0368e971fd21cec32480b71d31038e82a8ea081bb33643a287af225102fea4f8074816f136474f807b801636dc00384e100f501b605b8001015201b205bc43f013f02a46b3405d9ad637e2008c05d198602a4008405d80ba3a640058db700de02dc38d8fe90316359ca0386030a623a5c921809e816f039c0058db700763a6400380e300e90176005805d1b6d02a6005834880f7504c6fc405d830a3912021d3e120ca15e2007c00707a60fb46618ea101d601043e3871f00f6010c25b400b801613fc0074041883210fc0208484802331846b3400b8022140c00540439fb61652005c00b024d0046008800b22c900460218e970016001c28d816702ba330c6fc80e7007e017403a80110e361cec37782d3003a29ca02ec00b0a36059c66180430561004601f80e7000e000403a871b0e3a1c947f4873b0f461f3409980110732106402e8e9d22324ca474c809f8a1e44a202ec05d1cc63a7a021c043001624d2036cde71acd010e0838df9021239140058f950aa2010c74c806d0a36059c66183831d3a110c07c406d800e00045f285050d424f649af8cc30b823a842ca83df1285010e02c800b17ca434c49a810b0086169488a404386f22462005c4f500863a7400584f9013d002e27c80431d3a133c74b800b097e001c000898b27b2330c01f93e10e361c7439d87a300da0e5c74c80110ea213644c984e11d3e158c80b8df8801700041ea83e31d32002c661409f899e3a5c00384271ace4a1c66183e312c1010e00380010086133c04f84f52232129c9948e9f0c2e082c92184f90c1a24c204fc043000211a427a84a6809f09444cc4043883212fc2678e970416330c0f180e7007e001c03a871b0e3a1cec3d1806d072e3a6400884e1026637e2007c4f3024d001e0a78001000e330c0078df902a242146db400f9d42053c0038cc3001e431c74e400f89c2446c26e8e991d2e3a7c1eb863d0c91001e037840709c201bc0ab8db7080e041c0a780071c8a048c02880f8800f01bc1db850f000e3a7c0cb81571b6e101c08380e700be053c0008093034a4e54241800f1ace02240db916702fa47d428e83531d1a02f42b4828b0fca3a8c3e490cb08ea3a744848e9b083e1212007c093025a010c1a992690151001e0378407000e359c00782c7030e4584722400f800e359c0378407029e4e54087400780de055c6db8051080e041c0a78122800302fc06180010cf2001c6b380f31986003c0a7815705ce36dc0288144801f001c6b380f3198603d4747804f1d3e003c74e809f01ba3a3405b8267043617a4100872481bb017c046827f0c7d02de0038d6701e6330c02f80f51d1e013c74f8197001e3a742c68459000219f433c867f01ba03145f281d9048a17fc1948e451d2a022c1b68752800f062c6db80b70186061c00340b7816e391407280f9830e359a072c04f000202dc62d8e45030a36dc0858938816f003c74e804f1d3e116400080c3022a0cac0be8e95065e0b1c0d18e8d016e359c07980f519863a3c36d858d06da1d5c376814f05cd02de000832b1d2a0454061817d065e0a24746804f1d3e) (ReplayFast.packedGroup 6 0x353c89e850106461a842d381d7076614ac91c915106f2447c9779047047e0b940e7404180ea25944b1854f28d625c4360885112de010c4b580a71a9e25a40208961071e120479a894f12763d342a0880f12ce1e2c3de87d100f6131c260895d0cd6027a03ac275020901b64b7804312d6029c1614049808625bc381868b009225b4095862f0b5a519c9d68655104610e41309266809325a402089610d82012429f85590aba259c4b2856107260504999893b0fa61f540b7817307fe1fdc4ae840f11d501262f8804312de1c0c34586d90046253c30d806d0cce0122020c04109ea2592020c50112de010c4b580a712d2152434688512346203c40687d10f06257c02085a7227a01d44b680f9071a0e6c4b384c1109619ac4ad8f971275032e4b5804312de01244b5804312de258c27e896b0d8218644b480cb086a2582065c10900871ac4021810d12e2253c30d85b500ba043c09680dd1301010e06580430e1a25c2065c10f12ce1b0c021897100ba258c2a2861908ee52d435a40438d62257c07d804312ba043c952810b0abe259c2b0896909de032c30c896282171ac44af804302164a9430f855f0f3627444b1412d92c6152c2a2879712d104662ad9198821b25bc086810f8bde01044b6410d92de40c44068f510d26253c30d895f0d821ad400e810d12ba4b3c065858b12d103ee4b7895f0086043c4b18619038e25b407d9020821f0cec428801d0bca116c15d89670c3e15848c889690cde07d2086c0af2062203c360894f259a04344b180450a8e259a086c90b129d042e4b7895f0086201a084c50112dd04162798968820712bc1be41018202117c2338f3682033ccc2308f3e81f34e5c2e240b786da3c6a053c1010b4e1c1405b868d0ab61b6407c826f1fb603d42e383ad014d03e605b84ef09361c142d393b30ab652f414080f90aee036a07cc0b70e02040415c80b7073e0eb42d3868d0ab61c1436c849b297a03e4166833c820318e405bc5a7016e04042d38103273a02dca5e8105191205e41268526820b52f4382810b018e035c24a8358820702dc2d387052836040c0828109021745f420b41098b4e52f43468069191205e41938986820b1c142524103816e169c080c0b526fd03e638290390b3e24b2079d089283502de2d385c30b4e171427d85a701e615bc27984b5016d03ce38285a710461a3418091f11f221bf2065c0f3019603e207dc1df02e103e638283430d621b1418b86550a7a205c154850d06de1e744089031015e08142fd92de81970d0c06540f38e0a0d0c18b8d4f017e032e30f86e4817f0ad4a0240a1a73648c2038c1051c9901563579312808b011406587050ab21bfc03884b50f29011602280550ab2032c38286ff00e21b4420880a111ae11341208830808b02fc06587050ab21bfc03886cd014203cc1218771285605ec19784db008903ce2ac80cb0e0a1bfc03886d1082202843cd88d70486192c2b981c481d71a3492440cb81960282071c9fd134503863a18aa481bb0d5c4b540d5a95606ec1ad40a18ab2104490b83c1041a087430a861304a605e433d8635038a20c429a80a10159032e208855901961b6419390ba8197156433887fd0a6a032c06a86ba819719c42ac85350ffa032c06ac491093e210400b8654819702fc2ac9075084902fe2ac833b017e366c91685e4817f1c1437f8746816f155429a91ad239102c66f982271c1902a61888060813f062c0c283c3085d01ee2d380b503ce07a4a5f8415006901e61c6913c80eb12ac2d7406d8a9a25a427982b680cf0d7437f865904d249f2030c1ff000101764af88032555012627b896480870cfc1a2834312b60b744ae404190a218bca3393ad0b9e01040e68043249a016c42681eb038e492c12f87cb0cae10dc7b18047802612f44c24043a75a01043588315127618bc4af896b03da16e42fe82650f96306c8d992aa80831ac418a893b10a2173c4b88693275a08c4317895f109e24a44b585fd0d663c3c73d880f101a20641ab878b1ea21e7c0e3823912ba0d0c8df92cf20764db41628f491de2064423382af050a0d9c7ff81ab1c2d004684490691081003e1c38000801b0d0c22d400b855a0d1441a40078a02003405789b7001a002c000850110ca02bc13b85d1297a001c357822519e20dac0ad400d8082002c00082d3000e0f4c67c800f002235ec0068ebc8083002c6a794bd069e1abc346805310fa130c7dd884726d60c0a008c00b10ca353ca5e81cd042644f2007c00f0286002c00384011a9e0d3c27a91ed1fb61dba007c00b297a1abc1b58302801b43e4312400b9a9e001c1e981cb0016172c1e5826d05a614540068093012a024404b80211af633e475e8f071e06393406f944508ba1eac8078f8120a6385c17b8ef103362d22006c68d001616946a781cb04da4dd4421924c8017353c6c292030196072c10985c31a9e361490180cb03963f0c4ef867d278212ec0a4805300ae035457493a709d605f4410400787f244f2000c0010152359c0038e97001610646f3400b801637e400884e1001e011c0548d671d3200344848161250d00360068e9b06ee403c02380671d39004602380111d3a1634077800d1d361f1c7b9400b801636dc00880471d3a1634077800d1d36117c24480490f8d001e00780470152359c0088e9d0b1a003474d80070086)) (q (ReplayFast.packedGroup 6 0x9c43578023095a1a3c26886d900b602d4051808307ee48b401a405d89ee13e413886af004612b4347827901b601743d440a3878e028a06dc4f709f200c427984ad031e012e0b8810a806309c406d84f909e613dc091805700960144018863681d701240db8b1e81b7047c13884f700b902b601184ad0d1e02b477391b1047e09ac0bd8747004a1ea402d85aa815b06bc7f98fe10ac900c618a920d0b2a233a014c6af0972052446980290b06140427d85030abe0b2c18a91b7067e0432014c0310292006c01480eb07ee1abc25c88d3035202b406d8263025102b627d8503025613d4858850107ea1abc0a480eb07ee12e446980f5005202b42e7805c815b03140d48923015903d627a84fb025642c41fa83eb0d5e052407583f70972234c0d482cb088e03d4096865721c21ba42c3817b13060c1c2c091b6825b0fd4178412b9a9e00c400d8029005e1a342e6405d82920b2c01786af00ba24aa087c9cf037627ca086c99b105a042e4b9895281d710743b282cb005e00a401884b90036140c225868d01d6081a084c68d06c2083a07fc0ff227a1834386927f27d504162d4838a81ff52f41ae87851062200207dcb950db103660e5876a81af4d7452940cf819e25440dd8956819f06d411940cba35e0d8c00940c9815e1ae203ed4bd00f9031e02287ac818300bc06440bd89e2146a01ec03d11e902d62d388f281070e8c04140998a720f3203cc34302d901d6163807b051d019e6dc817e808f169ca5e80b511020564a5f400f801e2a6c00588c1008e01d403c8a9d00ce02bc04c40678c5e4eb411c8e1f00ce0ae42f94099801e2a6c023807500f22a742d6862f0b1e2a3c9d682310016071c5278a9f07fa40c440781730f160c7a03cc6ad28ce18bc2d6868b0d3e1c0c8ae859d0d7e0b8c2c84075801e21e454d40478016003c54d862f047a2304023807515324934060887880eb002c0078a9b00ea2a7c53d81c7149e1b149d682310d0e186404c8a3d00f251ba04cc00f15361ab40e9800f15361ab453d86190d0e002c0238075153e071c52786c5275a08c42d68a5f0f120af49b680798f1a4b8436540758c5e1bfca5c8476808f29ec005800f153623042158a85008e2a642e783950c321a24005800f1536071c52786c528ce0ffc9d6823114be2a7c1fe88250d96209c3df878d0fae10cc18f936d0cd606242624047a75a08e4317823d28ce16b40e385cf249a02848e488430d9e011c0cc400f801e01d454e89b10bf2031a03ac5f71361003e2e58a5f0016091c45d8075153e1a640078a9d261e203c40688190f163d443c1879f00f228f48e68e430c3e188404c8a4f20763d249f6819701da0a1a04cc00b089e007454c40798b96003c03a8a9d261e20643cf880d1ea2203c3c58a9f14be002c03c845b1f6a0dbc30f86210c460aa407680bd047e026205ec00b047a50143304099949e065c45d88bf04620c7c0b980bc80f3002c19f82dd07f9003e00787030fc21cc2007c7030b9628f44d8948903fe003a03ac7b7153a1a5403a8a850d66203c3f9878b00f229ec0ce8a9901321aa434686ff0b4e18c44e0888f0c8e46bc3798231149e0cfc297831b01530af434040998b96085c06b407994be2a7434a800b11821acc40c879f00f22a642d380990c6227041e380cf23fa183c1328f630b9101e600e86a906ba02a203aca9d0d2a297c46080751532168c00e925b0d520d7440c879f00f202a63238fb303f501e653d817103be0d9203ac00b153a1bfc4d88749101e1e2c6a785a70c6227048c8823104ca293c11b9475067e2674547400b80ea2a6c03c8a9d14121edc54f86990152169c6a781d714be26c49bf813f1132411c15694050c3e002c41a8a3d067e0ff4351801306721f6444840a9815201e454e84f7085502a603a8a9b015229b454c85f10b46282430d8079153a1edc54f86c12956251a03ac079153a18bc2d68703025601d432a40c78a0229b2054c0790a022a7203cc0c700f22a6400e86a91412186c0658a9b0bde1a5446086ff0c62223c1ae933d10361bcc527835f08e61b1435a847f01b64b8497b838d015101e606380cb0d6201e454d89c1111e3d1c06bca3d13620186186806080f3169c06386851412293c19e86c5019e29ec6a781df00f202fa067c68d0dfe18c44e092ff235e10e421e833523e21722063ca9f0d82032c54d86951412031c54c85ef0c3611fc35a838d08564b8497b804506a1031e063913c8197032c54c801d01962a6450489b12956033c30d878714be0cfc2ba8256819f032ca5589b1015e282454c861b153e40c44078773275a08c499d8a5e819723042e7924d018f0e345048a9f0d821a142d380c714f6353c0ef80be818f0e3454f8693075208ec8d2911c817f03fc175813081533e7407b8ed8813f169c90f8389082e036406380d7077901f603d80aa80eb4e749334001861a0002036cc3f07b230ca02ec31511fd0126020805d00870104024896b00861edc4b7404990a201042e7896d0dfe01b46a78075062a4b9c067804903e618c405f4075808201b403e896e80db1edc0204049927602a44ad404192e201d4020806d009225ac4b287032472075c2d38d4f09ce029c4b4868d10a2027c0f3831d070d027e89e838d26fe12341ff87d312cd0126024804309fa25ba020c07512e2010406587030d16) (q (ReplayFast.packedGroup 6 0x129a02cce3f077626a40028d4f00b1015e23184671c62117c71c83ef09aa0e042298f850776091c02b8e0f01fa00449d64057848e042c6a880970496381402b81ef0b4a1e4c77b405780ae062c6cf408d8146117c23184590abe02d405d808f01d63824305808c81d7114c12380eb0ef6025604a8d4b21aa38841f78e3707ca26a204ac3ef1766091c128824b1bde38040e680950c124e04078805b021903c6078862f03b904361bc8f8510cd03ae07580f581ea182c6ff40f5848e092c1248d49021637b2075c3ef0702453c7c285e11109023e05d80b508be118c07a8efd011e182c07584e10f6903ae04b80f721961384075410b80a6017207ac0bb016a117c23180f502c613843048607048e3b6c76180eb049640646c3801b20c503ae1b680eb1e2903d627080f508be118c0858edb06da3c52085c0f508c6157c0758c0726d6301c07a8ed302c60b94088831303fa3e9428084fd264e3b7c21b8ed707ca08a2075c36d01d503d60b182e9203243cc088936a81d7091c0758d7d00ba014c3058e7d04923afa075c24b0c163afa05dc0b50146117c23184590176138477f8f3118723b740b184d709c6181c340811120320db478b40bb9c2a38cc715862f1c762ed470582470ec20eec71183d30a02140c26f84d522e60c4c39180af0ff618142da85b71be2182c87e8053122902d6051845f08c6116405980bb048e193c05a8e151c6638ac5da84d501ea1d841dd88491c460f4c28085031bf600fc18980eb00ee0b4c8a540f58c9e135426f83811c762ed403785cb0bc20f2c6fd89a907ca388c06d8fed0e3603d46f8905b1252112c20240f59ef64caa075c1c9018d036e7fc80c78c16380a05ac64f08c6116405a84e11dfd02d612381630c9e41a4024815708c611642708f311872373c083860703f9028e22f846308b2091c15680a3016202d432780c71dfe38ac7408f39044a2ea475540c788b2031c11284e11c75031e2708df11bf617844ef40b5816a382c2708edc816b02d47048e0707de0eec70685e1044a37da05ac06f09c23b3c60384d70b02088a058c0a308c6119c0588e0f09c23b82058c46308b2119c22993a320d202c411280b51c7a3c2c7448ba91d6502d617e8dfd09c23aba058ce3f09c23d02054ce3d09c23cea051c06f08c6116423381df0456028c77293a320d2075422c846708a60bf47a240a38456028c11581df0162138476f40a38c9e38ec2708f38811f1384767408d9c16382470383ef1265022e176890c8113386c04492550edd022670d81670edd0216236899480b30f4c1f283e71c4e38f427c83b1086e45c2002c0051c7a016471383e11c7d01660028e3d07a64f4464b83e71c7d00161e98085192e022471383791ed638fc01084d5011638641888049028e016422580052445022e23584d51ed62eec1bc8f8509ee022c6fe85e31c320b8c185408b810a325c5dd81f70bce112402485a505f2051a044c3d3010a325c1f28e3e810f117c2318e39077638c203ac0a300ea203c064808710ee01d44078f4b0145021e03a880f01d501d603a88a309e602b203dd2ed062501d603a807b0fb622bc05a80870bca1e2c451808b011a227c8df869b063e234444d833f0e8101ee03d8d4f1126077c3b988a30112023412a82ad10e501ee03d877311460224449825d10e501ee3ed878b1146022c047808d122e244c292891b018e011449791bf11d101d63de877301461a140478089011a036c459854f00ea01ec6a788970c3a096421887ff055211f43608335125d01ee3b981df01ea224a03ac41900ea05c40514075883201d43ed878b1146021c04688c3113602d47a4807b113d01d620c87db0f16228c043808b011a230c05a868d0b4e07a40f380750ee2227c8df88d106421aa405440f58112023412d40db8f7a036c45940eb81461d2443c88c881b7023c0448619238502d6045808f1166149445b40a38146228c056c1bb001d028e27e88cc8107029c00740718526499a02ec43b239501460d78874809b007430d805103c202bc0ef804d02e24c1c36186c5135e01144d24051803a02bc30d8981009b1534007404b8d1e146a018c7a1080500960dd89ee8033412c13d400585920b2c0af8034800713e401882cb0006048c001868f00b2015c02880050aba18b4228400589ee000c02b8171024213cc0854003895a13cc038818f000613dc27c92dd0095000e00180310cfa12b4038818f0b32183c23c801f0d5e13d40e983d0800700c4038867d095a063c00f84f309f213dc00280250032097c133805b009a134427a86cf0006506c20b40038cfa0b1c16581830c1e187c001875101d602bc02e855f25de0b944104003858e0b2c0c18002804b184439a8614803301c425684f309f2063c041400580620b1c038801905960b2433e86af0046155c3528809004a250496e8005107e09ea038c03105920b2c011807104f200d425884f309f2020e27b804a80e300c433e8509006201c489e808280bb01740754083859207c2038c03105920b2c1d081f080bb2f0c53a40318d5e008c75b82710b66169c2d8803109e613d402e80711dce46c416d823f05ba0cdc4c88083006a02b487b408380364b740bf407180ba13dc27a84f91d6e169c13886af0146155c041912f00a60c542c980708147017427a803109e63adc2d885a70b66) (ReplayFast.packedGroup 6 0x3044476837907624b045bb890508322f3c07d822704a20a62027c04f17b502de1ec849b076230ba055c0ab01661fac1f780b5802a1b3432a862f16c61a34345859281572d8400a8b5301661b34345868f05fe13845ad806508c602ac28d83d309460fd432a8b6316b2008489490cb0f5e2d5c14181a301da00fa055c68d0d1e128424d8039076202ac5b14053802a068c029803b05062f8a059c01505e102b600a868d0daa072c05640b1802a03a406f8b74815b15940f6401980b6005434686d50d1e07b408b91750772110c00c406f9822110c5bb406d80de01b4055c0ab12422d6a055c3d707be2d62054c68d0ce61b543458c0f18323a4c04b40a38f5e00fa04bc4c9003a1cb200ac097002a052c345830d0d1a07b45e7835b01c6022c9a980e1068a303a04bc14b0cda19cc3458097052e0a549894097802a499c9d1908916a2025c27f80a30d1a07b482180a916e205a40c58b8e815313fc34680d481471a340f680d5179d025e34681ed0da61a2c18a89270e560d6c04b80dc813302e45c7409782aa06f45d694ab09ba40e201cc03909fa0632040c1b5009100e604b8a6f14e6007404b8a73013223dc34280c910221be401c870b031a29bc30c808114d2126c5008a730e0a295c051829b0c5e4eb49da817081471c143298a73019220347a8861f0bbe00342af84ef15b50206539809714de026447b86850192204437c80390e16063430c869314020b7419f845b0c3e205c5778705055500e616c803900922804040850b057d0206040850b05a90266064880f14de013430d803900921be4a30850b14d5025e52b80a70159011e97380ab008e44f204ad1b5061d022e3538631241e022a048c33f00a9023e33b8012811b496404c408b8dfe195437a85db0de5021e2d394bf047e447c26191c880fb011403e407b8b0a22249fa4077a28a2aca03ac6311382169c37f868d0d4e08dc07f86f3053a262419484d323ed01ce064880f015e1a143ff9391075d01c603a913880bb01d4072403d80ea00f201bc075006d016603a80d080af01d4939405380ea3c4a01fc0750e7100ee03a9012807306d452b402d8112100200fc0cf009a1bea00dc30507220cb2008c1ed02e1001601f80050022193c22f846308a6091c00d84e10c16007c5fc8c07005a09240858bd4803f118c229845f0036138400f803905ca023201cc46308a6117c00d84e1003e058c185402d96fe2fe41258c06803f182c76782471d761ed4124810b1cf1006e77e84e11db6007c00d81110226138c61b82470d021824761824b20c6361a00fc4e11db6007c01684e11db630dc12384d709c600e4761824b0492361c73f809100a6049201cc4e309ae058c2708c370c120a7c2ff8e53024e06146e6402d89c230dc0b1824709ae138c27b802d1d86182414f807b28a100b661b8247049609246c38e7f01224354a38856d1b7d007e01d802d003e00cc25984e1186e138c27984f500723b0c30481fd07160e74993403b8066138461b8163048e135c27180391d8618249c081fd26d60e2c061832507ea365c253851b08821af436c4039803e30dc123824b0492361c73f90d5020a43f2008c005007e015c231855f00e20044231846709c23c142708ee10072375401d815700e63abc04581851cb100e612394691b1a094483c8e848023119c231803f000a157c038805900ae02cc12382a901fa01dc78281631e8202c402e80bb1baa51a4a3c8d8d1d5e20e401c9069002227340a68ec905a643eca0285f1139501de270800480b31384620400588c6119c02c8e3108be38e401f83ef09aa114c1c08f85010e2eec123855f0b5a16449d6920700ee02549cc8de11c1e37f4110808f000a26a204ac241065e0ca40d8888680ef2eec12380c501fa03dc24f85ff28a2383c6a885991bd20b3c1288c5b1bea33540c28d9e80b300fc02c824708a6157c3bd845f0c9e382471b822d0129016601f846300b203d43278e0680b300fc1f7878e807f117c231845908ce02cc02c8e151c6638f471583810146366404b8077007200fc6a68e23087e0fac26793d4812f05a41c08097176a0eec26f84d509ea181c9af856d1be24cc46a6824f018d01de0b48e3b176a172c2ee85d70bc24d7c6fd822501b63fb438d807707ca3f1471140a3823611642338e3d08c638ac22f8e331c7601bc20280a30776140c02440a38b9617846fd82250dbe3f5406d405989c2118c22c84671dfe3cec7988c3902c6028c4868e550c0e4dac088860b1d8a016427b80a9030a373a054d1ed266202a202cc0591dfd028e17280a2815336241278e80814730e4046c60726d501660b1831080af118c22c8467011a02a404680a300ae118c23380b3048e01641e983ef07ea3c147938163007e01dc38d8fed00ba406405b8ee101fa02d205dc157009102d662094791d5e02d41698fd100223b2205ac1630a020c4a02ec4630abe0404233801b020e01746ea818b1b190166231855f00b201c6270810080b3118c233824709c201c46c690d502160162038c46708c6138478281631882025c123818b1baa041c03891ed09960a347dd856c80e3091c7428251049e3b840388ec880b33c9c7428f410b92482a02bc08d0146117c23184671c7238c41f7805700b1023e23184671c62117c71c83ef1c32114c0b484ff1b3e062c6a880f70876)))) (q (q (ReplayFast.packedGroup 6 0xae0028d4f22f23dec3739404804b005c2d3913d0d9e03e40178f95004a02342be80170206169c36780250a6a44f429b80f9005e023430080130dee032a012cd4f1c9e1bfc00b8103227a3e54012802f0e1e1b3c002807d0b4e004c33b85d506c5009636785a70a76045426d8788802f1b3c2d380f91a9e52f42738411075601fc14f81cd0ee200d4a1591ad018205ec00b86331289008617080250042145c54a4025804a0122010c2e1006200ac47c8a5d01162a5c170801d019201cc406861b0c323d445038a790e0a126c2ad8021149a12749674031814e2a42015c4f305c100960da8a5c8043001408c4019a97a18042d384ad0aba1f041bf401586aa019a004c00905a60074530400985a6002400e808b15490026169801d0012006415481bb002a1954382887916710056169801d001200540dd801905521ac431785931d4e2ce200cd351232a1e7200ac009068a1a5c3598807254a203440c87830f3e0dbc1428467068a065c07686270f321f9c01f805700c60b5a004c34505a6002400c82a90e0a0054815880680330b4c00483450d2e1c4c00ac5cb0d62164c29e861f0bea00e41a286970fde20d2004c01d001200740dd86970d6620643cf880d0f060d144038621254a247c1b781b5036600dc80289ef03fe3e5c16b82c119b100262fb8024800b0084002800902d600ac0048005002a1a3436a868b0d1e0824943827b0dc6006404c402b80120014010816b000a1b4c104875d02e1008600283fb01650066002868f02ca049a004c005002a00241fd82f08013306c01c80050da61a3436a86cd0d1e002460983d707b6304460b820b070a01bc07d40098072001436986d50d9a002460883e1182e082c07d818b1c362dda004c0050d1a1a3ca4940058012006400280150da61b3432d8655019a3a9c251804a8013002401086730d16015401e40098ce600ac36a83330cda008400286d30012338c26e83070075002600a80191d4e1b3432a867300561b541998021000a002423d803a8013006400a86cd0cb6128c010868d10a64874004402b803213ec01580050116248a015c02b0126006400280150d9a196c32a84a3053e0212015c66f0c2900860278021003202cc25180310cde19b4366867100f6520c10c802b0542124a027c021003202cc25084a3000a11b42af80150da61b3428186550546012c43a90f3015100ee346868b012d008600a86cd0caa0084317920c80431b4c00280b308da006425084a300960a8c30f855f002a1a3433986d50d1602b4198827300760084057808501722ef45e68bcb17a20db418c403b97ba1a3434580b9011600ea025c6f1054a014201ec30d181d00ee5e180e08033006405a403189b2001200cc00509b2006401c868d0d1e0ec40364019807201b420c8005002a1a34345868f0062301c05985970886146c5bf814f00322664123825109d22f5200cc015180e089c00c8bd480631a343478039000a0f7401d849b007a1334621837108ba012c5ec803102aa13745da404b8d1a045a018c0151812106409a80310e3500f6346868f06f604ec48281be807702cc345868f0d1a1b4c108803907be146c0a7800509ba0054366849f086e110c0588655181a2ee4622883308ba30a4141819f007a00645ee4005800a012c059868d0cda1a2c347867100760ec421b849b017a519c7b5403b8166012c00280ab009e00ec347868d0072126c1f283d9002a1b340298655187e0bd4110822717da52bc5ee4053802a303201dc005007202ac059804b009e19b4345868f0ce202f428d81690076446407b83e5126d00ee02580050d161a3c28d8169007202ac059804f07ca1b4c36a86cd05a200ec0cb80050d161a3c28d814f009619c433680bd09c200e405580b3009e0f9402986df0e361cec6a38bb880a7012c00286710cda1a2c34780bd09c200e405580b3009e0f945dc8005009600e405580b3009e0f946b5900503162e1c05980150876303401d81970156039c02f8221044e2f74346904901b22f845f5845f0cc9013e00a868d0cda1a2c3478671180a013c24d80bd0a3613840a7816917622e646b58f810e42062c09a901516fa2f4c06c8be6809f19b4345868f0ce2013c05e851b223205a407b94a91731013e34593b08077001401c804b015602cc346866d0d161a3c338803b176e138405e80b7187500ee6268015181600e4346868f07be0f941168c3b185e23b41bc83b1170a4b0420c8155009d001602580ab0166005436684a307de0fd432a8005181630bc6269173045a1c8c3bf87eb002a302c02e8e61184d001600a86cd0caa0fd41f784a307a61fac097805d000a30146038c0306e6118c1df900f01ce068c02f80151692014c5f882ed2865001602f80e9000a118c01d8c33185244a40d18283014500ee231822d00763084894907722e500ee23180e903460a0c02c400581d2017c6158c3f184645cc0d182830e3e1d3c002803a80bb0ba446a90ca809702ac05980bb1832012c25180151802017c36683ef0caa306c6098021045a118c865805d181d012e05d80ab01661a3434780390096126c1d88c1107b21384609404b80721b4c34686d50d9a1a2c347804b02ba138407d8c1307b230441d8806f831601ba05dc0b30fd60fbc01c80ab123a02cc3f583ef01560054369868d0daa1b343478bad1802) (ReplayFast.packedGroup 6 0x3c008802f042a001c045801d0d6200545218061154d0056010800b007a007c008801d1476292c9d48a888027007c007400b801a004c004801303da05c400688c51416007406488190f3e1fd4552800b004201145288895007d002e0068013118a1fd455280150016007c0db8a8709f2012200ac00d0026231400880190fea00e4550869503da05c400a849b09e6159c54383bb002e1adc1c6809b00810066006801303da05c427a808b150e2a9400c8021003e13ec0074019892e10442ac80450051004e6a780a70016004c2d38011027e01d4358802700320b1c1018091007500660098fbb002a01d400880a7261e20347a8880f0fb6002c90f83ff082200840158a5502e600642928a8c8057487c208802128e6187c03540279f76009c01880130b4e52f401592ed013d00ae0098fbb0b4e52f496e802a804f004c2d394bd023a170c1b580f9208e00b418040138b4e004409f801500ea029c987880f00160074342801b01f24dfc8238013280a0cfc30f880714862a9c5408a1103fe009a00ac011003a003434280af0bee2a845068d4f0b4e01d400d913d03be2a9c00a8a7e8063449489e402788321eec238809d16e5004643c8031004e0044013803500624eb431794670e0a00cc0254027806a009c16482c705364eb4317870527324092025c171022e097c1598658806b00c40068736806700141328170804f00cc2d6802d0d5a009c2548035001e156c382849b0b3d00d62d6802101160324018800d0b5e2a92019c0330b5a00b4010808b0d5a009c25480c9101a3d4440787db006200345528521001d00ce2d6802d00661ab401380350eda08bc0b891f128ce1c1492e937a806b16b401686ad004e16b4a33870501e64dea018c5ad12524eb407c90470b5a03e4a5e924d28ce0dec49493ad039a00d43178075089e08e412f80a10cae10dc7b180310025001e27a8006807f0034530403d80421584227861f01a5007e8d1880f0fb61f440f2401d803a06ec4d3401d810600344d9401b823a001a00ac38d0079003600e804d003a003402781df009629dc05781750192203c02586850c320142006c0af0192203c3f9804f03be022c025803f15020324407804f03be02bc3f98053007e0154382880d1ea21e2c0258015149201e400685bd0942006a00ac01f0b6a0cec16382dd2362001400a405580962962029c0af0192203c3f9804f03be012c289803f0cb9013e0258170809b000c00f400d819220643cf903b25a60032025c01d003e012c02683c701290136026801d0192007c0108003009e17b400e80c9009a008400f8003009e0f4c045800f00a6080c064880d1ea2106401d9473067e0a4416e805700aa150202bc3470696291202ac0ef00e1014e0318065090e231a027c00f101e1f4401c9335084101360bb801e8097007c2da87b903f248b201dc0c9101a3d44057845b1f6a421c30f803a80533e7425a802905f5007e00f8589009a012a00fc00f009e007c19e8036809f0074064880f0fe602bc0b881df02ea013c30c85bf072a014c47292cd1409013e00e80af02e2077c0ba80c9101e1fcc2da886923aa280c53f92cd0d5a23c427688e4803f01542da804f003d015627980550042151c361801d0192203c02792cd003a032440780a505de296c0da895480ab0074163804f005a1684022801d0192203c3f980af0b6a05c40ef85bb12fe06d43fc40538722141c01c404f89fe013c27c804d054d013e25f8685003a02bc064880f009e05c40ef817510d2014647287fe809f013c00e80c9101e1f440228021266a13ec01c404f809a0742025c1bb13fd00fe30c88ee807b1b0405f403b8d920082002c00500d100de00281f4806700143ee402d800a495a015c0051095009e0028680804b001433d81b8802f1c540134007805e022c35894bd004a001c0238879061a00ac0448095002d001e43c802f004a001c035861f01164c2489e838d014e12347d48021101e20343e88f510116009c54294731519009601785a70d62001c0458d4f005a016c1d9852b235e447ca33861f11063eeca5e80a7010e097c1868024805b44f4017400790f200bc358802d1a9e01d42d3913d079e03e4823830126fe004c053830d26ae001c03b402d805e029c358830d0b4e01d46a78879008e0f3c10a83630196004c30f911f04be0096012802b005900be00e8009801228fa015c039014e00ac2fa85f9021d00ae01c851904ed00962a9810f0dca26e200bc5a708de00e489e8d4f12f61e042208f63235e473c3258d9a800f001c00b84b50055005e00280070d4e1b3c2d380f9297a00bc3ba811519c5001e00b85a7000e183c00994bd004a44f46a785a7000e18440e6884307360a74018d4bd0b4e03e43b886d10d9e44f44c2808d02f60b34749860123a1001e01880250da21b3c2d380f9227a353c25a800713061bac7128f93011900c6002913d004a005c36785a701f2353ca5e8013223e07343b888430a7614d408a84db0ee9009600b803125ce4dfc00980050d9e005c08180370a6e00c48bc94050066009401585a701f252f40d382a510960da201bc0050062353c973937f002e040c7bd802500561b4436785311f26023a018c005002e040c01286d10d9e169c07c913d109a1ec4452911f0a760bec8fa832f09b64c02015c6cf0b4e03e401584450f61)) (q (ReplayFast.packedGroup 3 0x260068aa5118a000c0118095150e00dc0098020800f002c00080071a9e44f497380a70e6652f405786b10c02000c01281090a462204889936f079204da003c0a7001e022c1014001801a00240008011000e05c46c2801d002e005403a8a43154e1c5c5334017808e002a00ac01100290006008800702e23614005801d0d6200bc00b80470001005e00b8021005e004400e8019148208d40414017805e004400e80170032029c00781bb14c500669d480a70ec5005e005802f00fa004400381711b0a005600e86b10003035c00040078016004400e800d0116001c00d8aa1118a28fc55285e527522942003c02f014e) (q (ReplayFast.packedGroup 2 0x161c3800480030004002400380061032002c009000e0012000c309000100263508000800f1c0c00040058d7e0002001c4fd0003000404081bb09fe003a000ca650016003400380230002001439b4001801600040458007001a00240018a8714fa004455086950192203c3e880210d6e4c5c02185030071) (ReplayFast.packedGroup 0 0x280010005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35014 : (runProg 6 (evenMask 217) (s35014,get4 s35014 0) p35014).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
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
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h78 h84 h90 h96 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s35014 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3821,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z935,(R (R Z5196 u26 26) u90 90),Z935,Z935⟩,⟨Z1893,(R Z6494 u28 28),Z1893,Z1893⟩,⟨Z2686,Z7232,Z2686,Z2686⟩⟩,⟨⟨(R Z190 u84 84),(R Z4144 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1135 7),(R (R Z5372 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2041,(R Z6746 u116 116),Z2041,Z2041⟩,⟨(R (R u121 Z2964 121) u125 125),Z7547,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z387,(R Z4466 u96 96),Z387,Z387⟩,⟨Z1390,(R Z5636 u96 96),Z1390,Z1390⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6851,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u126 Z3293 126),(R Z7751 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4836 u96 96),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u65 Z1698 65),Z6078,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2443,(R Z7007 u116 116),Z2443,Z2443⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z976,(R Z5236 u96 96),Z976,Z976⟩,⟨Z1930,Z6570,Z1930,Z1930⟩,⟨Z2842,Z7266,Z2842,Z2842⟩⟩,⟨⟨Z286,(R (R Z4260 u26 26) u90 90),Z286,Z286⟩,⟨(R u71 Z1172 71),(R (R Z5403 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 Z2073 120),Z6770,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7595 u28 28) u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z481,Z4650,Z481,Z481⟩,⟨(R Z1472 u30 30),Z5692,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2316,(R Z6872 u116 116),Z2316,Z2316⟩,⟨Z3355,Z7798,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z723 7),(R Z5071 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1746,(R Z6162 u116 116),Z1746,Z1746⟩,⟨Z2507,Z7055,Z2507,Z2507⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3978 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u117 Z1064 117),(R (R Z5322 u26 26) u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1961,Z6650,Z1961,Z1961⟩,⟨(R u117 Z2862 117),Z7309,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4288 u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1251 57),Z5444,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2157 u44 44),Z6807,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7658 u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4755 u84 84) u96 96),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1554,Z5855,Z1554,Z1554⟩,⟨(R u62 Z2351 62),Z6898,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3427,(R Z7832 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u16 Z783 16),(R Z5101 u84 84),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1788,Z6262,Z1788,Z1788⟩,⟨Z2596,(R Z7128 u28 28),Z2596,Z2596⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4022,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1104,(R (R (R Z5346 u26 26) u90 90) u96 96),Z1104,Z1104⟩,⟨(R u7 Z1993 7),Z6723,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),Z7494,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4368,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1368,Z5541,Z1368,Z1368⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6829 u28 28),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R Z3233 u64 64),Z7717,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u108 Z581 108),(R (R Z4787 u26 26) u90 90),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R Z1600 u96 96),Z6018,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2404,Z6952,Z2404,Z2404⟩,Z3501⟩,⟨⟨Z877,(R Z5141 u84 84),Z877,Z877⟩,⟨Z1830,Z6402,Z1830,Z1830⟩,⟨Z2658,(R Z7178 u28 28),Z2658,Z2658⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z942,(R (R Z5201 u26 26) u90 90),Z942,Z942⟩,⟨Z1899,Z6514,Z1899,Z1899⟩,⟨(R u117 Z2758 117),Z7242,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4172 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5377 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2054 u56 56),(R Z6754 u28 28),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7560,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4484,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1430,(R Z5645 u96 96),Z1430,Z1430⟩,⟨(R u108 Z2280 108),Z6857,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3319,(R (R Z7761 u28 28) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u14 Z657 14),Z4841,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u65 Z1704 65),Z6098,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2454,Z7017,Z2454,Z2454⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3878,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z983,(R Z5246 u96 96),Z983,Z983⟩,⟨Z1940,(R Z6594 u116 116),Z1940,Z1940⟩,⟨(R (R Z2849 u53 53) u56 56),Z7272,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4266 u26 26) u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1182,(R (R Z5417 u26 26) u90 90),Z1182,Z1182⟩,⟨Z2083,Z6774,Z2083,Z2083⟩,⟨(R u121 Z3057 121),(R Z7610 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z490 u90 90),Z4674,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1484,Z5701,Z1484,Z1484⟩,⟨Z2323,Z6884,Z2323,Z2323⟩,⟨Z3373,(R Z7806 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1755,Z6182,Z1755,Z1755⟩,⟨(R u121 Z2541 121),Z7060,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3984,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1077,(R (R Z5329 u26 26) u90 90),Z1077,Z1077⟩,⟨(R Z1971 u118 118),(R Z6682 u116 116),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2868,Z7336,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4295 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1276 121),Z5493,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2164 108),Z6811,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u62 Z3191 62),Z7672,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4763 u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1566,Z5962,Z1566,Z1566⟩,⟨(R u62 Z2360 62),Z6910,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3445⟩,⟨⟨(R u1 Z823 1),(R (R Z5120 u84 84) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1797,Z6350,Z1797,Z1797⟩,⟨(R (R Z2612 u116 116) u118 118),Z7145,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3692⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4046,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1110,(R (R Z5352 u26 26) u90 90),Z1110,Z1110⟩,⟨(R u71 Z2007 71),Z6728,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2946 57),Z7501,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4399,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1373,Z5579,Z1373,Z1373⟩,⟨(R u107 Z2232 107),Z6834,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3245,(R Z7734 u28 28),Z3245,Z3245⟩⟩,⟨⟨(R u108 Z588 108),(R (R Z4792 u26 26) u90 90),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R Z1604 u96 96),Z6030,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R Z2423 u43 43),Z6962,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3512⟩,⟨⟨Z909,(R Z5151 u84 84),Z909,Z909⟩,⟨Z1845,Z6422,Z1845,Z1845⟩,⟨(R Z2663 u116 116),Z7187,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3860,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z964 u84 84),(R (R Z5207 u26 26) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u117 Z1905 117),(R Z6538 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7248 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4188 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5391 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2059 120),Z6759,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3018,Z7581,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z427 65),Z4530,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5655,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u108 Z2284 108),Z6862,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3328,Z7769,Z3328,Z3328⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4847,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1724,Z6118,Z1724,Z1724⟩,⟨(R (R Z2475 u44 44) u64 64),Z7037,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3608⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3882,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,Z5285,Z1023,Z1023⟩,⟨Z1948,(R Z6621 u116 116),Z1948,Z1948⟩,⟨(R u120 (R u117 Z2853 117) 120),Z7277,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4274 u26 26) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1203,Z5426,Z1203,Z1203⟩,⟨(R u121 Z2117 121),(R Z6796 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,(R Z7625 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z514,Z4692,Z514,Z514⟩,⟨(R Z1495 u125 125),Z5746,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2336,Z6889,Z2336,Z2336⟩,⟨Z3384,Z7818,Z3384,Z3384⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z5081 u26 26) u84 84) u90 90),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1759,Z6202,Z1759,Z1759⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7066 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3988 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,(R (R Z5334 u26 26) u90 90),Z1088,Z1088⟩,⟨(R Z1976 u118 118),Z6713,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u120 Z2924 120),Z7370,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4311 u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1282 u90 90),(R Z5509 u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2187,(R Z6816 u116 116),Z2187,Z2187⟩,⟨(R u126 Z3203 126),(R (R Z7695 u28 28) u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u16 Z547 16),(R Z4771 u96 96),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1579,Z5982,Z1579,Z1579⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6916,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3452⟩,⟨⟨(R u65 Z847 65),(R (R Z5126 u84 84) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1814,Z6366,Z1814,Z1814⟩,⟨Z2623,Z7155,Z2623,Z2623⟩,Z3708⟩⟩,⟨⟨⟨Z161,(R (R (R Z4126 u26 26) u84 84) u90 90),Z161,Z161⟩,⟨Z1119,(R (R Z5358 u26 26) u90 90),Z1119,Z1119⟩,⟨(R u71 Z2016 71),Z6737,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2952 121),Z7515,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4422 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1378,(R Z5590 u96 96),Z1378,Z1378⟩,⟨(R u107 Z2241 107),(R Z6841 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3257,(R (R Z7739 u28 28) u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u14 Z605 14),(R (R Z4798 u26 26) u90 90),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1659,Z6046,Z1659,Z1659⟩,⟨Z2430,Z6985,Z2430,Z2430⟩,Z3524⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5173 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1851,Z6450,Z1851,Z1851⟩,⟨Z2669,Z7210,Z2669,Z2669⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,Z5221,Z969,Z969⟩,⟨Z1924,(R Z6558 u28 28),Z1924,Z1924⟩,⟨(R u62 Z2789 62),(R Z7256 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z247,Z4232,Z247,Z247⟩,⟨(R u71 Z1165 71),(R (R Z5397 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2069,Z6766,Z2069,Z2069⟩,⟨(R u57 Z3029 57),(R Z7590 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z436,Z4570,Z436,Z436⟩,⟨Z1461,Z5666,Z1461,Z1461⟩,⟨(R u108 Z2288 108),(R Z6867 u116 116),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3341,(R Z7780 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z716 7),Z4887,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1735,Z6138,Z1735,Z1735⟩,⟨Z2488,Z7048,Z2488,Z2488⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3923 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u117 Z1053 117),(R (R Z5316 u26 26) u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1952,Z6634,Z1952,Z1952⟩,⟨(R u120 Z2857 120),Z7282,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4284 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u120 Z1224 120),(R Z5437 u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6801,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z7641 u116 116),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z520,Z4732,Z520,Z520⟩,⟨(R Z1499 u125 125),Z5838,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2345 u125 125),Z6893,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3390,(R Z7825 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u16 (R u14 Z772 14) 16),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨Z1763,(R Z6226 u116 116),Z1763,Z1763⟩,⟨Z2581,Z7100,Z2581,Z2581⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4006,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1100 u30 30),(R (R (R Z5341 u26 26) u90 90) u96 96),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1986 7),Z6719,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z7382,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4320 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1363 u28 28),(R Z5519 u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6822,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7710 u116 116),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z574,Z4778,Z574,Z574⟩,⟨Z1594,Z5998,Z1594,Z1594⟩,⟨(R u126 Z2382 126),Z6923,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3475⟩,⟨⟨(R u65 Z854 65),(R Z5133 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1822,Z6382,Z1822,Z1822⟩,⟨Z2652,(R Z7161 u116 116),Z2652,Z2652⟩,Z3733⟩⟩,⟨⟨⟨Z165,(R Z4132 u84 84),Z165,Z165⟩,⟨(R Z1127 u118 118),(R (R Z5365 u26 26) u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2022 71),Z6741,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),(R Z7524 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4450 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1385,(R Z5606 u96 96),Z1385,Z1385⟩,⟨(R u108 (R u107 Z2272 107) 108),(R (R Z6846 u28 28) u116 116),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨(R Z3261 u125 125),(R (R Z7746 u28 28) u116 116),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z641,Z4812,Z641,Z641⟩,⟨(R u65 Z1689 65),Z6066,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2437,(R Z6998 u28 28),Z2437,Z2437⟩,Z3546⟩,⟨⟨Z919,(R Z5185 u84 84),Z919,Z919⟩,⟨(R u108 Z1859 108),Z6466,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2676,(R Z7217 u28 28),Z2676,Z2676⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z938,(R (R Z5197 u26 26) u90 90),Z938,Z938⟩,⟨(R Z1894 u53 53),Z6498,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2689 u56 56),Z7233,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4162 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u7 Z1137 7),(R (R Z5374 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2048,Z6748,Z2048,Z2048⟩,⟨Z2965,(R Z7550 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z389 1),(R Z4468 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1391,(R Z5637 u96 96),Z1391,Z1391⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6853,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z7752 u28 28) u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4837 u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1700 65),Z6082,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u107 Z2444 107),Z7009,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z977,(R Z5237 u96 96),Z977,Z977⟩,⟨Z1931,Z6574,Z1931,Z1931⟩,⟨Z2843,Z7267,Z2843,Z2843⟩⟩,⟨⟨Z289,(R (R (R Z4263 u26 26) u90 90) u96 96),Z289,Z289⟩,⟨(R u71 Z1174 71),(R (R Z5406 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u120 Z2075 120),Z6771,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z3048 121),(R Z7596 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4654,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1476,Z5693,Z1476,Z1476⟩,⟨Z2318,(R Z6876 u116 116),Z2318,Z2318⟩,⟨Z3357,Z7800,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1750,Z6166,Z1750,Z1750⟩,⟨(R u57 Z2509 57),Z7056,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3979 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u117 Z1067 117),(R (R Z5326 u26 26) u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1963,Z6654,Z1963,Z1963⟩,⟨(R u117 Z2863 117),Z7313,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4291 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1253 57),Z5447,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2159 u44 44),(R Z6808 u28 28),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7667,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4756 u84 84),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1557,(R Z5947 u116 116),Z1557,Z1557⟩,⟨(R u62 Z2354 62),(R Z6899 u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3428,Z7834,Z3428,Z3428⟩⟩,⟨⟨Z811,(R (R Z5102 u84 84) u96 96),Z811,Z811⟩,⟨(R Z1789 u43 43),Z6266,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z7130 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4026,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,(R (R (R Z5347 u26 26) u90 90) u96 96),Z1105,Z1105⟩,⟨(R u7 Z1995 7),Z6724,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2941 57),Z7496,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4372 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1369,Z5544,Z1369,Z1369⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6830,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R Z3234 u64 64),(R Z7725 u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u108 Z582 108),(R (R Z4788 u26 26) u90 90),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R Z1601 u96 96),(R Z6022 u116 116),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2411,(R Z6957 u116 116),Z2411,Z2411⟩,Z3503⟩,⟨⟨(R Z885 u26 26),(R Z5142 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1831,Z6406,Z1831,Z1831⟩,⟨Z2659,Z7179,Z2659,Z2659⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3854,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z943,(R (R Z5202 u26 26) u90 90),Z943,Z943⟩,⟨(R u117 Z1900 117),Z6522,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2761 117),Z7243,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4182 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5380 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2055 u56 56),Z6756,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7566 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4490,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5646 u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u108 Z2281 108),Z6858,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3321,(R Z7762 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),Z4842,(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1706,Z6102,Z1706,Z1706⟩,⟨(R u16 Z2458 16),(R Z7020 u116 116),(R u16 Z2458 16),(R u16 Z2458 16)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3879,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z986,Z5257,Z986,Z986⟩,⟨Z1942,Z6602,Z1942,Z1942⟩,⟨(R Z2850 u56 56),Z7273,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z296,(R (R Z4267 u26 26) u90 90),Z296,Z296⟩,⟨Z1187,Z5419,Z1187,Z1187⟩,⟨(R u57 Z2089 57),(R Z6777 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7613,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4676,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1485,Z5733,Z1485,Z1485⟩,⟨Z2325,Z6885,Z2325,Z2325⟩,⟨Z3375,(R Z7810 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1756,Z6186,Z1756,Z1756⟩,⟨(R u121 Z2542 121),Z7061,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3985 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1079,(R (R Z5330 u26 26) u90 90),Z1079,Z1079⟩,⟨(R Z1973 u118 118),Z6686,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u120 Z2912 120),(R Z7353 u28 28),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4296 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1277 121),Z5498,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2166 108),Z6812,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7680 u116 116),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4766 u84 84),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1569,Z5966,Z1569,Z1569⟩,⟨(R u62 Z2362 62),Z6911,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3446⟩,⟨⟨(R u65 Z840 65),(R (R Z5121 u84 84) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1799 107),Z6354,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2613,(R Z7150 u116 116),Z2613,Z2613⟩,Z3694⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4123 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1113,(R (R Z5353 u26 26) u90 90),Z1113,Z1113⟩,⟨(R u71 Z2010 71),(R Z6729 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2947 57),(R Z7510 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4400,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1374,Z5580,Z1374,Z1374⟩,⟨(R u107 Z2233 107),(R Z6837 u116 116),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3246,(R Z7735 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R u108 Z592 108),(R (R Z4793 u26 26) u90 90),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1605,Z6031,Z1605,Z1605⟩,⟨(R Z2426 u43 43),Z6964,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3517⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5152 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u108 Z1846 108),Z6426,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2664 u116 116),Z7204,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z966 u84 84),Z5208,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1911 117),(R Z6542 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7249 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4191 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5392 u26 26) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 Z2062 120),Z6761,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3019 57),(R Z7586 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4531,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1445 u84 84) u96 96),Z5657,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u108 Z2285 108),Z6863,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3333,(R Z7774 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4848,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1726,Z6122,Z1726,Z1726⟩,⟨(R u108 Z2481 108),Z7040,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3883,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1044,(R (R Z5313 u26 26) u90 90),Z1044,Z1044⟩,⟨Z1949,(R Z6622 u116 116),Z1949,Z1949⟩,⟨(R u120 (R u117 Z2854 117) 120),Z7278,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4275 u26 26) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1205 u56 56),Z5429,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2119 121),Z6797,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7626,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R Z515 u43 43),Z4702,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1496 u125 125),Z5761,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2339,Z6890,Z2339,Z2339⟩,⟨Z3385,Z7820,Z3385,Z3385⟩⟩,⟨⟨(R u16 (R u14 Z761 14) 16),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨Z1760,Z6210,Z1760,Z1760⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7084,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3996,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1092,(R (R Z5335 u26 26) u90 90),Z1092,Z1092⟩,⟨Z1977,Z6714,Z1977,Z1977⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),Z7377,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4312 u26 26) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1341,(R Z5514 u96 96),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6817,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u126 Z3205 126),Z7698,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z548,Z4773,Z548,Z548⟩,⟨Z1590,Z5986,Z1590,Z1590⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6919,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3469⟩,⟨⟨(R u65 Z849 65),(R Z5127 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,Z6370,Z1818,Z1818⟩,⟨Z2632,(R Z7156 u116 116),Z2632,Z2632⟩,Z3710⟩⟩,⟨⟨⟨Z162,(R (R (R Z4127 u26 26) u84 84) u90 90),Z162,Z162⟩,⟨(R Z1124 u118 118),(R (R Z5361 u26 26) u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2018 71),(R Z6738 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2953 121),Z7516,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4440 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1379,(R Z5592 u96 96),Z1379,Z1379⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6842 u28 28),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R Z3258 u125 125),(R Z7741 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u14 Z609 14),Z4799,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u1 Z1663 1),Z6051,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2432 107),(R Z6990 u116 116),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3528⟩,⟨⟨(R Z915 u90 90),(R Z5176 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u108 Z1853 108),(R Z6454 u28 28),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2670,(R Z7213 u116 116),Z2670,Z2670⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z971,(R Z5222 u96 96),Z971,Z971⟩,⟨Z1925,(R (R Z6562 u28 28) u116 116),Z1925,Z1925⟩,⟨(R u62 Z2790 62),Z7258,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4255 u26 26) u90 90),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u71 Z1167 71),(R (R Z5398 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2070 120),Z6767,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z3031 57),(R Z7591 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z440,Z4627,Z440,Z440⟩,⟨(R Z1469 u30 30),Z5680,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u108 Z2294 108),Z6868,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3351,Z7781,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z719 7),Z4888,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1741,Z6146,Z1741,Z1741⟩,⟨(R u108 Z2491 108),Z7050,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3931,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1054,(R (R Z5317 u26 26) u90 90),Z1054,Z1054⟩,⟨Z1954,Z6642,Z1954,Z1954⟩,⟨(R u120 Z2858 120),(R Z7285 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4285 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5438 u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u121 Z2126 121),(R Z6804 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u108 Z3107 108),(R Z7645 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z522,(R (R (R Z4752 u26 26) u84 84) u90 90),Z522,Z522⟩,⟨(R u126 Z1535 126),Z5845,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2346 u125 125),Z6894,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3422,Z7826,Z3422,Z3422⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R Z5088 u84 84),(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1764,Z6230,Z1764,Z1764⟩,⟨Z2582,(R Z7105 u116 116),Z2582,Z2582⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4010,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1101 u30 30),(R (R (R Z5342 u26 26) u90 90) u96 96),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1987 7),Z6720,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),(R Z7390 u116 116),(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4340,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1364 u28 28),Z5521,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6823,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3211,Z7712,Z3211,Z3211⟩⟩,⟨⟨Z575,(R (R Z4784 u26 26) u90 90),Z575,Z575⟩,⟨Z1595,Z6002,Z1595,Z1595⟩,⟨(R u126 Z2388 126),Z6924,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3489⟩,⟨⟨(R u65 Z856 65),(R Z5136 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1824,Z6390,Z1824,Z1824⟩,⟨Z2655,(R Z7165 u116 116),Z2655,Z2655⟩,Z3735⟩⟩,⟨⟨⟨Z166,(R Z4136 u84 84),Z166,Z166⟩,⟨(R Z1128 u118 118),(R (R Z5366 u26 26) u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2023 71),Z6742,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),(R (R Z7529 u28 28) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4452 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1386,(R Z5607 u96 96),Z1386,Z1386⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6848,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R Z3263 u125 125),(R Z7747 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z644,(R Z4813 u96 96),Z644,Z644⟩,⟨(R u65 Z1692 65),Z6067,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2438 107),(R (R Z6999 u28 28) u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3547⟩,⟨⟨Z922,(R Z5186 u84 84),Z922,Z922⟩,⟨(R u108 Z1862 108),Z6482,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2680,Z7222,Z2680,Z2680⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3824,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z940,(R (R Z5198 u26 26) u90 90),Z940,Z940⟩,⟨(R Z1895 u53 53),Z6502,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R Z2692 u56 56),Z7237,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4168 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u7 Z1139 7),(R (R Z5375 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2052,Z6751,Z2052,Z2052⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7551,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4470,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1392,(R Z5638 u96 96),Z1392,Z1392⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z6854 u116 116),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7753 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),Z4838,(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨(R u65 Z1701 65),Z6090,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u107 Z2446 107),(R Z7014 u116 116),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3876,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z980,(R Z5239 u96 96),Z980,Z980⟩,⟨Z1934,Z6582,Z1934,Z1934⟩,⟨(R (R Z2847 u53 53) u56 56),(R Z7270 u116 116),(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩⟩,⟨⟨Z292,(R (R (R Z4264 u26 26) u90 90) u96 96),Z292,Z292⟩,⟨(R u71 Z1175 71),(R (R Z5407 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 Z2076 120),Z6772,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z3055 121),(R Z7603 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z488 u78 78),Z4666,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1478,Z5696,Z1478,Z1478⟩,⟨Z2320,(R Z6881 u116 116),Z2320,Z2320⟩,⟨Z3359,(R Z7801 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1752,Z6170,Z1752,Z1752⟩,⟨(R u121 Z2535 121),(R Z7058 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3980 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1070,(R (R (R Z5327 u26 26) u90 90) u96 96),Z1070,Z1070⟩,⟨Z1965,(R Z6666 u116 116),Z1965,Z1965⟩,⟨(R u117 Z2865 117),(R Z7322 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4292 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1254 57),Z5448,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2161,Z6809,Z2161,Z2161⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7668,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z531,(R Z4761 u84 84),Z531,Z531⟩,⟨Z1560,Z5954,Z1560,Z1560⟩,⟨(R u62 Z2356 62),Z6900,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3430,(R Z7848 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z814 1),(R Z5114 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1790 u43 43),Z6274,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z7132 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4030,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1107,(R (R (R Z5350 u26 26) u90 90) u96 96),Z1107,Z1107⟩,⟨(R u7 Z1996 7),Z6725,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2942 57),(R Z7499 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4376,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1370,Z5571,Z1370,Z1370⟩,⟨(R u107 Z2226 107),Z6831,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3235 u64 64),(R Z7732 u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z586,(R (R Z4789 u26 26) u90 90),Z586,Z586⟩,⟨(R Z1602 u96 96),Z6026,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2415,Z6960,Z2415,Z2415⟩,Z3505⟩,⟨⟨Z887,(R Z5143 u84 84),Z887,Z887⟩,⟨Z1834,(R Z6410 u28 28),Z1834,Z1834⟩,⟨(R Z2660 u116 116),Z7181,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3858,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z958,(R (R Z5203 u26 26) u90 90),Z958,Z958⟩,⟨Z1902,(R Z6526 u116 116),Z1902,Z1902⟩,⟨(R u117 Z2764 117),(R Z7246 u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4184 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5381 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2056 u56 56),Z6757,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7568 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4508,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5652 u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u108 Z2282 108),Z6860,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3322,(R (R Z7766 u28 28) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4843,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1712,Z6106,Z1712,Z1712⟩,⟨(R u16 Z2463 16),Z7021,(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3880,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z989,Z5267,Z989,Z989⟩,⟨Z1943,Z6610,Z1943,Z1943⟩,⟨(R Z2851 u53 53),Z7275,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4269 u26 26) u90 90),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1193,Z5424,Z1193,Z1193⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6793,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z3059 121),(R Z7616 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4688,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1487,Z5736,Z1487,Z1487⟩,⟨Z2330,Z6887,Z2330,Z2330⟩,⟨Z3380,(R Z7815 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1757,(R Z6194 u28 28),Z1757,Z1757⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7062,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3986 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1080,(R (R Z5332 u26 26) u90 90),Z1080,Z1080⟩,⟨(R Z1974 u118 118),(R Z6702 u116 116),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u120 Z2913 120),(R (R Z7360 u28 28) u116 116),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4307 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1279 121),Z5502,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2173 108),Z6813,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3200 126),(R Z7688 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z540,(R Z4767 u84 84),Z540,Z540⟩,⟨Z1574,Z5974,Z1574,Z1574⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6912,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3447⟩,⟨⟨(R u65 Z843 65),(R (R Z5122 u84 84) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1805 107),Z6358,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2619,Z7152,Z2619,Z2619⟩,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4124 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,(R (R Z5356 u26 26) u90 90),Z1114,Z1114⟩,⟨(R u71 Z2012 71),Z6732,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2949 121),(R Z7512 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4404,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1375,Z5586,Z1375,Z1375⟩,⟨(R u107 Z2234 107),(R Z6839 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3254,(R Z7736 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R Z593 u80 80),(R (R Z4794 u26 26) u90 90),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u16 Z1614 16),Z6034,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R Z2427 u43 43),(R Z6969 u116 116),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3519⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5167 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1848,(R Z6442 u116 116),Z1848,Z1848⟩,⟨Z2665,Z7208,Z2665,Z2665⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z967 u84 84),(R Z5209 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u117 Z1914 117),(R Z6546 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7252 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4208,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5395 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 Z2064 120),(R Z6762 u116 116),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3020 57),(R Z7588 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4566,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z5662,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u108 Z2286 108),Z6864,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3337,Z7776,Z3337,Z3337⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4849,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1729,(R Z6130 u28 28),Z1729,Z1729⟩,⟨Z2482,(R Z7043 u28 28),Z2482,Z2482⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1046 u53 53),(R (R (R Z5314 u26 26) u90 90) u96 96),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1950,Z6626,Z1950,Z1950⟩,⟨(R u120 (R u117 Z2855 117) 120),Z7280,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4276 u26 26) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1207 u56 56),(R Z5431 u96 96),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6799,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7632 u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z518 u43 43),Z4704,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1497 u125 125),Z5767,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2342 u125 125),(R Z6891 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3386,(R Z7821 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1761,Z6214,Z1761,Z1761⟩,⟨Z2560,Z7096,Z2560,Z2560⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3998 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1097 u30 30),(R (R Z5339 u26 26) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1981 7),Z6715,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z7378,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4316,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1358,(R Z5515 u96 96),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6818,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u126 Z3206 126),(R Z7703 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u16 Z551 16),Z4774,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1591,(R Z5990 u28 28),Z1591,Z1591⟩,⟨(R u126 Z2377 126),Z6920,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3471⟩,⟨⟨(R u65 Z851 65),(R Z5128 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1819,Z6374,Z1819,Z1819⟩,⟨Z2637,Z7157,Z2637,Z2637⟩,Z3712⟩⟩,⟨⟨⟨Z163,(R (R (R Z4128 u26 26) u84 84) u90 90),Z163,Z163⟩,⟨(R Z1125 u118 118),(R (R Z5362 u26 26) u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2019 71),Z6739,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),(R Z7520 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4442 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1381,(R Z5593 u96 96),Z1381,Z1381⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z6843 u28 28),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R Z3259 u125 125),(R Z7743 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z625,(R Z4800 u96 96),Z625,Z625⟩,⟨(R u1 Z1666 1),Z6058,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2433 107),(R Z6992 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3531⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5178 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u108 Z1855 108),(R Z6455 u28 28),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2674,Z7214,Z2674,Z2674⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z973,Z5234,Z973,Z973⟩,⟨Z1927,(R (R Z6563 u28 28) u116 116),Z1927,Z1927⟩,⟨(R u62 Z2792 62),Z7262,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4256 u26 26) u90 90),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u71 Z1169 71),(R (R Z5401 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2071,Z6768,Z2071,Z2071⟩,⟨(R u121 Z3045 121),(R Z7592 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u14 Z453 14),Z4644,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1470 u30 30),Z5687,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2295,Z6869,Z2295,Z2295⟩,⟨Z3352,(R Z7789 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z720 7),Z4889,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1743,Z6150,Z1743,Z1743⟩,⟨(R u108 Z2497 108),(R Z7051 u116 116),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3935,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u117 Z1056 117),(R (R Z5320 u26 26) u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1955,(R Z6645 u116 116),Z1955,Z1955⟩,⟨(R u120 Z2859 120),Z7286,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4286 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1235,(R Z5441 u96 96),Z1235,Z1235⟩,⟨(R u121 Z2128 121),Z6805,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u108 Z3116 108),(R (R Z7650 u28 28) u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4753 u84 84),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z5846,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R Z2347 u125 125),Z6895,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3424,(R Z7830 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u16 Z777 16),(R (R Z5089 u84 84) u96 96),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1771,Z6238,Z1771,Z1771⟩,⟨Z2584,Z7121,Z2584,Z2584⟩,Z3672⟩⟩,⟨⟨⟨Z88,Z4018,Z88,Z88⟩,⟨(R Z1102 u30 30),(R (R (R Z5344 u26 26) u90 90) u96 96),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1990 7),(R Z6721 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2938 57),Z7490,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z334,Z4352,Z334,Z334⟩,⟨(R Z1365 u28 28),Z5525,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6824,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3231,Z7713,Z3231,Z3231⟩⟩,⟨⟨(R u108 Z576 108),(R (R Z4785 u26 26) u90 90),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1597,Z6006,Z1597,Z1597⟩,⟨(R u126 Z2391 126),Z6925,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3498⟩,⟨⟨Z859,(R Z5137 u84 84),Z859,Z859⟩,⟨Z1825,(R Z6394 u116 116),Z1825,Z1825⟩,⟨Z2656,(R Z7170 u116 116),Z2656,Z2656⟩,Z3737⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4138 u84 84) u96 96),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1129,(R (R Z5367 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2030,Z6743,Z2030,Z2030⟩,⟨(R u121 Z2962 121),Z7532,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4462 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1388,(R Z5610 u96 96),Z1388,Z1388⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6849,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u126 Z3291 126),(R Z7748 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z646 u78 78),Z4814,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u65 Z1694 65),Z6070,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u107 Z2439 107),Z7002,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3548⟩,⟨⟨Z924,(R (R Z5193 u26 26) u90 90),Z924,Z924⟩,⟨(R Z1867 u116 116),(R Z6486 u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2681,Z7226,Z2681,Z2681⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3825,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z941,(R (R Z5200 u26 26) u90 90),Z941,Z941⟩,⟨(R Z1897 u53 53),Z6506,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2757 117),Z7241,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z194,(R Z4170 u84 84),Z194,Z194⟩,⟨(R u7 Z1141 7),(R (R Z5376 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2053 u56 56),Z6752,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7559 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4472,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1393,(R Z5642 u96 96),Z1393,Z1393⟩,⟨(R u108 Z2279 108),Z6856,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3318,(R (R Z7757 u28 28) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z4839,(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨(R u65 Z1703 65),(R Z6094 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2451,Z7016,Z2451,Z2451⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3877,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z982,(R Z5240 u96 96),Z982,Z982⟩,⟨Z1937,Z6590,Z1937,Z1937⟩,⟨(R (R Z2848 u53 53) u56 56),Z7271,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4265 u26 26) u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1177,(R (R Z5411 u26 26) u90 90),Z1177,Z1177⟩,⟨Z2078,Z6773,Z2078,Z2078⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7605,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4668,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1481,Z5700,Z1481,Z1481⟩,⟨Z2322,(R Z6883 u116 116),Z2322,Z2322⟩,⟨Z3372,Z7802,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z5075 u26 26) u84 84) u90 90) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1754,Z6178,Z1754,Z1754⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7059,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3982,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1076,(R (R Z5328 u26 26) u90 90),Z1076,Z1076⟩,⟨Z1968,Z6678,Z1968,Z1968⟩,⟨(R u117 Z2866 117),Z7325,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4293 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1274 121),Z5453,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2162 u44 44),Z6810,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u62 Z3181 62),(R Z7671 u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4762 u84 84),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1563,Z5958,Z1563,Z1563⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6907 u28 28),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3443⟩,⟨⟨(R u1 Z817 1),(R (R Z5115 u84 84) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1791 u43 43),(R Z6286 u116 116),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2611 u118 118),(R (R Z7135 u28 28) u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4042,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,(R (R (R Z5351 u26 26) u90 90) u96 96),Z1108,Z1108⟩,⟨(R u7 Z1997 7),Z6726,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),Z7500,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4396,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1372,Z5576,Z1372,Z1372⟩,⟨(R u107 Z2230 107),Z6832,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3242,(R Z7733 u28 28),Z3242,Z3242⟩⟩,⟨⟨(R u108 Z587 108),(R (R Z4791 u26 26) u90 90),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R Z1603 u96 96),Z6029,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2417,(R Z6961 u28 28),Z2417,Z2417⟩,Z3506⟩,⟨⟨Z897,(R Z5146 u84 84),Z897,Z897⟩,⟨Z1837,Z6418,Z1837,Z1837⟩,⟨(R Z2661 u116 116),Z7185,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z961,(R (R Z5206 u26 26) u90 90),Z961,Z961⟩,⟨(R u117 Z1903 117),(R Z6534 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7247,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4187 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5390 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2058,Z6758,Z2058,Z2058⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7578 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4514,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1443 u90 90) u96 96),Z5653,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u108 Z2283 108),(R Z6861 u116 116),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3326,(R (R Z7768 u28 28) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z705,Z4844,Z705,Z705⟩,⟨Z1723,Z6114,Z1723,Z1723⟩,⟨(R u16 Z2469 16),(R Z7029 u116 116),(R u16 Z2469 16),(R u16 Z2469 16)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z992 u28 28),Z5270,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1946,Z6618,Z1946,Z1946⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7276 u116 116),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4271 u26 26) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1199,Z5425,Z1199,Z1199⟩,⟨(R u121 Z2115 121),Z6795,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7617,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z493,Z4691,Z493,Z493⟩,⟨Z1490,Z5737,Z1490,Z1490⟩,⟨Z2332,Z6888,Z2332,Z2332⟩,⟨Z3382,(R Z7817 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1758,Z6198,Z1758,Z1758⟩,⟨(R u121 Z2547 121),Z7063,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3987 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1082,(R (R Z5333 u26 26) u90 90),Z1082,Z1082⟩,⟨(R Z1975 u118 118),(R Z6710 u116 116),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u120 Z2914 120),Z7367,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4308 u26 26) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1280 121),Z5508,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2177 108),Z6815,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3202 126),(R Z7690 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z546,(R (R Z4768 u26 26) u90 90),Z546,Z546⟩,⟨Z1578,Z5978,Z1578,Z1578⟩,⟨(R u62 Z2365 62),(R Z6915 u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3449⟩,⟨⟨(R u65 Z845 65),(R (R Z5125 u84 84) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1808 107),(R Z6362 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2620,Z7153,Z2620,Z2620⟩,Z3707⟩⟩,⟨⟨⟨Z141,(R (R (R Z4125 u26 26) u84 84) u90 90),Z141,Z141⟩,⟨Z1116,(R (R Z5357 u26 26) u90 90),Z1116,Z1116⟩,⟨(R u71 Z2013 71),Z6735,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2951 121),Z7513,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4420,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1376,(R Z5587 u96 96),Z1376,Z1376⟩,⟨(R u107 Z2235 107),(R Z6840 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3255,(R Z7738 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z599,(R (R Z4797 u26 26) u90 90),Z599,Z599⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6038,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2428 107),(R Z6980 u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3521⟩,⟨⟨(R Z913 u84 84),(R Z5172 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u108 Z1849 108),Z6446,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2668,Z7209,Z2668,Z2668⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z968 u84 84),Z5210,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1919,(R Z6550 u28 28),Z1919,Z1919⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z7255 u28 28) u116 116),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4231,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5396 u26 26) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 Z2068 120),Z6763,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3022 57),(R Z7589 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4567,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,Z5664,Z1447,Z1447⟩,⟨(R u108 Z2287 108),Z6866,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3339,Z7777,Z3339,Z3339⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4853,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1734,Z6134,Z1734,Z1734⟩,⟨(R u108 Z2485 108),Z7046,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3611⟩⟩,⟨⟨⟨Z35,Z3895,Z35,Z35⟩,⟨(R Z1049 u53 53),(R (R Z5315 u26 26) u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1951,Z6630,Z1951,Z1951⟩,⟨(R u120 Z2856 120),(R Z7281 u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4283 u26 26) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u120 Z1212 120),(R Z5436 u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6800,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7636,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),Z4708,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1498 u125 125),Z5777,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2344 u125 125),Z6892,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3388,Z7822,Z3388,Z3388⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨Z1762,Z6222,Z1762,Z1762⟩,⟨Z2576,(R Z7097 u28 28),Z2576,Z2576⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4004,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1098 u30 30),(R (R (R Z5340 u26 26) u90 90) u96 96),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1984 7),Z6718,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R Z7381 u116 116),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4318 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1362 u28 28),(R Z5516 u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6821,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u126 Z3209 126),Z7705,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u16 Z557 16),Z4777,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1592,Z5994,Z1592,Z1592⟩,⟨(R u126 Z2380 126),(R Z6922 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3472⟩,⟨⟨(R u65 Z853 65),(R Z5132 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1821,Z6378,Z1821,Z1821⟩,⟨Z2651,Z7158,Z2651,Z2651⟩,Z3713⟩⟩,⟨⟨⟨Z164,(R Z4131 u84 84),Z164,Z164⟩,⟨(R Z1126 u118 118),(R (R Z5363 u26 26) u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2021 71),Z6740,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2956 121),(R Z7522 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4448 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1384,(R Z5597 u96 96),Z1384,Z1384⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6845 u28 28),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R Z3260 u125 125),(R Z7745 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z638,Z4801,Z638,Z638⟩,⟨(R u1 Z1672 1),(R Z6062 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2434 107),(R Z6994 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3545⟩,⟨⟨Z917,(R Z5181 u84 84),Z917,Z917⟩,⟨Z1857,Z6462,Z1857,Z1857⟩,⟨Z2675,Z7216,Z2675,Z2675⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z974,(R Z5235 u96 96),Z974,Z974⟩,⟨Z1928,(R Z6566 u28 28),Z1928,Z1928⟩,⟨Z2825,Z7265,Z2825,Z2825⟩⟩,⟨⟨Z270,(R (R Z4259 u26 26) u90 90),Z270,Z270⟩,⟨(R u71 Z1171 71),(R (R Z5402 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 Z2072 120),(R Z6769 u28 28),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z3046 121),(R Z7594 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z470,Z4649,Z470,Z470⟩,⟨(R Z1471 u30 30),Z5691,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2310,Z6871,Z2310,Z2310⟩,⟨Z3353,Z7797,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z722 7),Z4896,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1744,Z6158,Z1744,Z1744⟩,⟨(R Z2504 u80 80),Z7052,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3947,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u117 Z1058 117),(R (R Z5321 u26 26) u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1957,(R Z6646 u116 116),Z1957,Z1957⟩,⟨(R u120 Z2860 120),(R Z7292 u116 116),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4287 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1248 57),Z5443,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,Z6806,Z2136,Z2136⟩,⟨(R Z3119 u116 116),Z7653,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z525,(R Z4754 u84 84),Z525,Z525⟩,⟨Z1553,Z5852,Z1553,Z1553⟩,⟨Z2348,Z6896,Z2348,Z2348⟩,⟨Z3425,Z7831,Z3425,Z3425⟩⟩,⟨⟨(R u16 Z778 16),(R Z5097 u84 84),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1787 u43 43),(R Z6254 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2586,(R Z7126 u116 116),Z2586,Z2586⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4021,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,(R (R (R Z5345 u26 26) u90 90) u96 96),Z1103,Z1103⟩,⟨(R u7 Z1992 7),Z6722,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),(R Z7491 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4364,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1366 u28 28),Z5531,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6826,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R Z3232 u64 64),(R Z7716 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z580,(R (R (R Z4786 u26 26) u90 90) u96 96),Z580,Z580⟩,⟨Z1598,Z6010,Z1598,Z1598⟩,⟨Z2401,Z6948,Z2401,Z2401⟩,Z3500⟩,⟨⟨Z864,(R Z5138 u84 84),Z864,Z864⟩,⟨Z1828,Z6398,Z1828,Z1828⟩,⟨Z2657,(R Z7172 u116 116),Z2657,Z2657⟩,Z3750⟩⟩,⟨⟨⟨Z189,(R (R Z4140 u84 84) u96 96),Z189,Z189⟩,⟨(R u7 Z1132 7),(R (R Z5368 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2035,Z6745,Z2035,Z2035⟩,⟨(R u121 Z2963 121),Z7546,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4464 u96 96),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1389,(R Z5633 u96 96),Z1389,Z1389⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6850,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7749 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R Z647 u78 78),Z4825,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1695 65),Z6074,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u107 Z2440 107),Z7004,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3550⟩,⟨⟨Z926,(R (R (R Z5195 u26 26) u90 90) u96 96),Z926,Z926⟩,⟨Z1871,Z6490,Z1871,Z1871⟩,⟨Z2682,Z7231,Z2682,Z2682⟩,Z3818⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35014 ok35014)
