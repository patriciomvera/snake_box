import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s41681 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 8191291207615796346916) (lf 57349)) (node (lf 56628003266595) (lf 1144034161448697946) (lf 56628003266595) (lf 56628003266595)) (node (lf 97926681115943859833552900) (lf 8412616123096857378880) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 140202699612367) (lf 909820588183601160) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 221195) (lf 3391829) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 1144008871808172072) (lf 1433647) (lf 1433647)) (node (lf 8043708269824413548682) (lf 134701314785288) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1892581) (lf 6493947545257412608012) (lf 1892581) (lf 1892581))) (node (node (lf 5570224147) (lf 9060024331) (lf 5570224147) (lf 5570224147)) (node (lf 105015777091751) (lf 7527172396562072010796) (lf 105015777091751) (lf 105015777091751)) (node (lf 14027448521) (lf 1103489671851704356) (lf 14027448521) (lf 14027448521)) (node (lf 111830139851395718072385586) (lf 7674584206371291693076) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 761877) (lf 14227767303) (lf 761877) (lf 761877)) (node (lf 106115691405495) (lf 125358956118106) (lf 106115691405495) (lf 106115691405495)) (node (lf 1646745) (lf 101164465094664) (lf 1646745) (lf 1646745)) (node (lf 140204310388927) (lf 882806692101259286) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1335429) (lf 3178801) (lf 7453367402570055188518) (lf 1335429)) (node (lf 26940786663433) (lf 7084324427007554584600) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172895966150788) (lf 8265060189303468556360) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17248821457) (lf 130854232637448) (lf 17248821457) (lf 17248821457))) (node (node (lf 7527046280383705464964) (lf 3375457) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226795) (lf 1144014369366392872) (lf 12819226795) (lf 12819226795)) (node (lf 121510062301387) (lf 1103466580496564236) (lf 121510062301387) (lf 121510062301387)) (node (lf 15168258218) (lf 6494001588452941152268) (lf 15168258218) (lf 15168258218))) (node (node (lf 954846693886673028) (lf 819738704125280280) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653869361651826838) (lf 116560447045686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5704933395) (lf 1103503965637296166) (lf 5704933395) (lf 5704933395)) (node (lf 2007269) (lf 7305703368091958116372) (lf 2007269) (lf 2007269))) (node (node (lf 12819095703) (lf 16643981323) (lf 12819095703) (lf 12819095703)) (node (lf 7084410014100092207262) (lf 7822257256844736544822) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 122610379350171) (lf 909808493555515400) (lf 122610379350171) (lf 122610379350171)) (node (lf 17248821441) (lf 7674755344256643710998) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630585349) (lf 3326271) (lf 1071957878195994672) (lf 4630585349)) (node (lf 12550791339) (lf 6863008534118911098904) (lf 12550791339) (lf 12550791339)) (node (lf 1646665) (lf 9371981927318366765128) (lf 1646665) (lf 1646665)) (node (lf 13134604257418382426180) (lf 1071967769371164680) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1433745) (lf 3285391) (lf 1433745) (lf 1433745)) (node (lf 11879702701) (lf 1008918473160097832) (lf 11879702701) (lf 11879702701)) (node (lf 5436465223) (lf 1103478675661520916) (lf 5436465223) (lf 5436465223)) (node (lf 1958063) (lf 7305766414088694906892) (lf 1958063) (lf 1958063))) (node (node (lf 10671562903) (lf 100059182333963) (lf 10671562903) (lf 10671562903)) (node (lf 11585104749883086422042) (lf 139650460008506) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 102762974726246480931749908) (lf 134704134553680) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577781943) (lf 7453376399873705295892) (lf 16577781943) (lf 16577781943))) (node (node (lf 2886000675) (lf 918836587893719098) (lf 2886000675) (lf 2886000675)) (node (lf 869299194305118384) (lf 9371846809433940754486) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510321749) (lf 738675003700232200) (lf 6510321749) (lf 6510321749)) (node (lf 3260681) (lf 882806692369694746) (lf 3260681) (lf 3260681)))) (node (node (node (lf 188423) (lf 3490121) (lf 936857586492899398) (lf 188423)) (node (lf 11068532859376786243596) (lf 8486403077401597247512) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14027399365) (lf 9371954912317672259668) (lf 14027399365) (lf 14027399365)) (node (lf 13208400242012120989734) (lf 8191020978444014092300) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 5435957261) (lf 3187075) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 105564659515436) (lf 12550824083) (lf 12550824083)) (node (lf 14966972615) (lf 1103492969447112726) (lf 14966972615) (lf 14966972615)) (node (lf 16040730801) (lf 6125012668180596998164) (lf 16040730801) (lf 16040730801))) (node (node (lf 1269787) (lf 11543863340) (lf 1269787) (lf 1269787)) (node (lf 12953559227) (lf 136352864600136) (lf 12953559227) (lf 12953559227)) (node (lf 2023575) (lf 1103496271203270726) (lf 2023575) (lf 2023575)) (node (lf 2105565) (lf 7305649325995941199894) (lf 2105565) (lf 2105565))) (node (node (lf 55528357437477) (lf 981896878281670732) (lf 55528357437477) (lf 55528357437477)) (node (lf 13624729795) (lf 7822284280641524072506) (lf 13624729795) (lf 13624729795)) (node (lf 69825364451407) (lf 936838887815544840) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277079) (lf 7305703376888051138596) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548869) (lf 3326247) (lf 7231916401692590342182) (lf 548869)) (node (lf 88859811084653856798556166) (lf 1117015861950873696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907840311491) (lf 7822338327135587500096) (lf 125907840311491) (lf 125907840311491)) (node (lf 9371954918371161129118) (lf 882802288551657480) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1269899) (lf 3539285) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 13422362664) (lf 7449485359) (lf 7449485359)) (node (lf 59928551710789) (lf 134703328296968) (lf 59928551710789) (lf 59928551710789)) (node (lf 2040037) (lf 7305604284502109274124) (lf 2040037) (lf 2040037))) (node (node (lf 14161191059) (lf 105562176487435) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 9371846803936382615596) (lf 135802102669479) (lf 135802102669479)) (node (lf 114912724066449) (lf 936838890701586468) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007219) (lf 6494001592850987663380) (lf 2007219) (lf 2007219))) (node (node (lf 253975) (lf 14630469643) (lf 253975) (lf 253975)) (node (lf 106115691372719) (lf 125359358771296) (lf 106115691372719) (lf 106115691372719)) (node (lf 14295834777) (lf 936825693675814920) (lf 14295834777) (lf 14295834777)) (node (lf 1153061708849987774) (lf 7231979443291280621590) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 1597575) (lf 3309873) (lf 7453376409769309945894) (lf 1597575)) (node (lf 1333091880732508168) (lf 100065759117336) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 56630151028807) (lf 8043735289215570313288) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504023779) (lf 936853181466918920) (lf 15504023779) (lf 15504023779))) (node (node (lf 385041) (lf 3514795) (lf 385041) (lf 385041)) (node (lf 16040583343) (lf 1144016568389681192) (lf 16040583343) (lf 16040583343)) (node (lf 121509793849485) (lf 134702523580428) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315497005) (lf 7453232280287582666764) (lf 7315497005) (lf 7315497005))) (node (node (lf 116558434312324) (lf 918817895927611416) (lf 116558434312324) (lf 116558434312324)) (node (lf 136901614297241) (lf 126456051843126) (lf 136901614297241) (lf 136901614297241)) (node (lf 14698586323) (lf 1103512761998884906) (lf 14698586323) (lf 14698586323)) (node (lf 8121147495) (lf 855785094202769428) (lf 8121147495) (lf 8121147495))) (node (node (lf 532511) (lf 837769595577647158) (lf 532511) (lf 532511)) (node (lf 9371810785588483047582) (lf 7379562420672666271798) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 122610245001371) (lf 693636807732150280) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227907) (lf 6493992588950267789338) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483200005) (lf 3440961) (lf 7453376415266868084784) (lf 2483200005)) (node (lf 26941055131685) (lf 7084387477402337886232) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120437257) (lf 9371927886321861476428) (lf 44535120437257) (lf 44535120437257)) (node (lf 13134604257418382180388) (lf 5534689831825006821388) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 1695883) (lf 3359091) (lf 1695883) (lf 1695883)) (node (lf 11879686289) (lf 981901273039798312) (lf 11879686289) (lf 11879686289)) (node (lf 6375989323) (lf 1103490770289606676) (lf 6375989323) (lf 6375989323)) (node (lf 17114718383) (lf 5682272796012252938260) (lf 17114718383) (lf 17114718383))) (node (node (lf 12282224791) (lf 109960223064104) (lf 12282224791) (lf 12282224791)) (node (lf 103916399648939) (lf 119859653066816) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832804037) (lf 1103489673596534846) (lf 14832804037) (lf 14832804037)) (node (lf 206716307161204) (lf 7674755343157132083220) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 11476967587) (lf 1035930178205564986) (lf 11476967587) (lf 11476967587)) (node (lf 1153027620231119024) (lf 8265096208204882935862) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 761941) (lf 891797393312530440) (lf 761941) (lf 761941)) (node (lf 3195149) (lf 7674728324857902694426) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1368199) (lf 3293515) (lf 1071971072872398928) (lf 1368199)) (node (lf 103915460059301) (lf 8265060162915189489688) (lf 103915460059301) (lf 103915460059301)) (node (lf 50032947060803) (lf 9150593986731289870426) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040911047) (lf 6124994649384040972300) (lf 16040911047) (lf 16040911047))) (node (node (lf 401425) (lf 3416479) (lf 401425) (lf 401425)) (node (lf 30239992635415) (lf 119858310889516) (lf 30239992635415) (lf 30239992635415)) (node (lf 1712209) (lf 1103473178505953306) (lf 1712209) (lf 1712209)) (node (lf 17248690353) (lf 7010456383720266088468) (lf 17248690353) (lf 17248690353))) (node (node (lf 120407194820755) (lf 1026915282100977708) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564735) (lf 123158993305676) (lf 1564735) (lf 1564735)) (node (lf 14966907031) (lf 1103503968053215306) (lf 14966907031) (lf 14966907031)) (node (lf 1810621) (lf 828753600967917590) (lf 1810621) (lf 1810621))) (node (node (lf 125905692565637) (lf 1026932874555457612) (lf 125905692565637) (lf 125905692565637)) (node (lf 15235375299) (lf 9150449853951027707962) (lf 15235375299) (lf 15235375299)) (node (lf 12913288357382577569822) (lf 101166210138120) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244315) (lf 891813892295540772) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548875) (lf 3162411) (lf 882806693175001126) (lf 548875)) (node (lf 127005875364007) (lf 1144039659006836836) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377247941) (lf 9371900858127027437632) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510321745) (lf 999895880608120840) (lf 6510321745) (lf 6510321745))) (node (node (lf 5167751181) (lf 3490139) (lf 5167751181) (lf 5167751181)) (node (lf 4228243495) (lf 15033172008) (lf 4228243495) (lf 4228243495)) (node (lf 44535388872717) (lf 134704133701640) (lf 44535388872717) (lf 44535388872717)) (node (lf 136354878750920) (lf 6125057699778824273932) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 12013756563) (lf 123154362793995) (lf 12013756563) (lf 12013756563)) (node (lf 105015642742935) (lf 8265123224305089069100) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101206729) (lf 1103478676869480486) (lf 15101206729) (lf 15101206729)) (node (lf 1859795) (lf 7453232284685629177876) (lf 1859795) (lf 1859795))) (node (node (lf 4228112411) (lf 15033171979) (lf 4228112411) (lf 4228112411)) (node (lf 140200686117023) (lf 126459138850916) (lf 140200686117023) (lf 140200686117023)) (node (lf 1794139) (lf 693635708220506120) (lf 1794139) (lf 1794139)) (node (lf 2105599) (lf 7305793441184017317910) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1335443) (lf 3522871) (lf 7305703380186586021930) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 112160387203096) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12027736546106405347334) (lf 8265123239698251857992) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1892579) (lf 936856480001851400) (lf 1892579) (lf 1892579))) (node (node (lf 647179) (lf 3457381) (lf 647179) (lf 647179)) (node (lf 35737416605737) (lf 1144019866924613672) (lf 35737416605737) (lf 35737416605737)) (node (lf 121509793800333) (lf 1103492968776024076) (lf 121509793800333) (lf 121509793800333)) (node (lf 1648386740300070958) (lf 7231916387398939181068) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 84022336846697872777953286) (lf 1026904286984699928) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136351858475160) (lf 109963645616186) (lf 136351858475160) (lf 136351858475160)) (node (lf 1728707) (lf 1103490772168654896) (lf 1728707) (lf 1728707)) (node (lf 7986798647) (lf 936849887495585812) (lf 7986798647) (lf 7986798647))) (node (node (lf 532497) (lf 981884783653765174) (lf 532497) (lf 532497)) (node (lf 175926223028272) (lf 9150449851752004452406) (lf 175926223028272) (lf 175926223028272)) (node (lf 999920078253801626) (lf 101165136265224) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3350935) (lf 7305658335394219212826) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3227973) (lf 909831590682116158) (lf 11074117765)) (node (lf 59926403964941) (lf 7527136356769936703512) (lf 59926403964941) (lf 59926403964941)) (node (lf 1477224663142137864) (lf 9150611993433217990732) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1099004218327990436) (lf 6272559594774731063308) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1433759) (lf 3252619) (lf 1433759) (lf 1433759)) (node (lf 3959873587) (lf 1026940568519524392) (lf 3959873587) (lf 3959873587)) (node (lf 7449862223) (lf 936830094608564244) (lf 7449862223) (lf 7449862223)) (node (lf 17114718415) (lf 828744804740546580) (lf 17114718415) (lf 17114718415))) (node (node (lf 13745439023113) (lf 119855827861544) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911276699) (lf 136352327729216) (lf 105015911276699) (lf 105015911276699)) (node (lf 1827027) (lf 1103490773510832196) (lf 1827027) (lf 1827027)) (node (lf 2039993) (lf 8781587009179482718228) (lf 2039993) (lf 2039993))) (node (node (lf 12013854883) (lf 1035933476472012864) (lf 12013854883) (lf 12013854883)) (node (lf 5033730115) (lf 8486484158687564480566) (lf 5033730115) (lf 5033730115)) (node (lf 14832853197) (lf 1071941381091704840) (lf 14832853197) (lf 14832853197)) (node (lf 3211535) (lf 7231871364596804927524) (lf 3211535) (lf 3211535)))) (node (node (node (lf 40134926016521) (lf 3490125) (lf 7674737351848366751806) (lf 40134926016521)) (node (lf 97318390243469) (lf 9371954879332323426328) (lf 97318390243469) (lf 97318390243469)) (node (lf 12175256455500754599946) (lf 9372063005305799114848) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15503777959) (lf 7305586270103599759372) (lf 15503777959) (lf 15503777959))) (node (node (lf 14026940557) (lf 3539325) (lf 14026940557) (lf 14026940557)) (node (lf 11437260579116744491030) (lf 136350985551916) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53331750363153) (lf 1103490770692259866) (lf 53331750363153) (lf 53331750363153)) (node (lf 974931) (lf 8191048004439824875540) (lf 974931) (lf 974931))) (node (node (lf 981871590588432522) (lf 12482723851) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 69823350956087) (lf 139651667968076) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843413) (lf 1103512765488545886) (lf 1843413) (lf 1843413)) (node (lf 69826438225983) (lf 8191102048734865047574) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 125355399856260) (lf 1026937269984591883) (lf 125355399856260) (lf 125355399856260)) (node (lf 55531042021443) (lf 9371900854828492554298) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025195679) (lf 909818389160312840) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391773) (lf 7305766427282834440228) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326251) (lf 999900283486847014) (lf 77978150488493595035746308)) (node (lf 1035927981531652230) (lf 900803493189976088) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8412670172896167502018) (lf 9371972915721065496640) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101321425) (lf 108863999754248) (lf 15101321425) (lf 15101321425))) (node (node (lf 112711552868493) (lf 3277151) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702695) (lf 837769590141796392) (lf 11879702695) (lf 11879702695)) (node (lf 100344827939109294114947084) (lf 666609718516678668) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15235375275) (lf 7231862344203410636812) (lf 15235375275) (lf 15235375275))) (node (node (lf 5704425491) (lf 774702707851493400) (lf 5704425491) (lf 5704425491)) (node (lf 7010591510958326464662) (lf 102266795671606) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8265082710607389065360) (lf 1103489671985922086) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 991349) (lf 7231889370199221420052) (lf 991349) (lf 991349))) (node (node (lf 6375858207) (lf 15301959780) (lf 6375858207) (lf 6375858207)) (node (lf 140200551866543) (lf 139653412798566) (lf 140200551866543) (lf 140200551866543)) (node (lf 104576584825608357357895706) (lf 101165002031112) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018081) (lf 8781532967083465801750) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1089541) (lf 3162431) (lf 855785096081817648) (lf 1089541)) (node (lf 11745468587) (lf 125354526933016) (lf 11745468587) (lf 11745468587)) (node (lf 15503794375) (lf 8412724213885960978504) (lf 15503794375) (lf 15503794375)) (node (lf 1859747) (lf 936857579513495560) (lf 1859747) (lf 1859747))) (node (node (lf 81605370723245044590002182) (lf 3424615) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215841098488869093392) (lf 1026930672914726952) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 990904631520952460) (lf 1103464382010146836) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13503584176538181550126) (lf 891813890684928012) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 87421443301523) (lf 1105960) (lf 87421443301523) (lf 87421443301523)) (node (lf 34638576050203) (lf 123157785346106) (lf 34638576050203) (lf 34638576050203)) (node (lf 1744981) (lf 1103512762401538096) (lf 1744981) (lf 1744981)) (node (lf 17114783975) (lf 7453367392674450538516) (lf 17114783975) (lf 17114783975))) (node (node (lf 10625756967207314849808) (lf 1035927978913873974) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 141300197744825) (lf 8265042165009354391606) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510321755) (lf 909809593067159560) (lf 6510321755) (lf 6510321755)) (node (lf 3383707) (lf 828759098794573850) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221798021) (lf 3260743) (lf 909834889216999492) (lf 13221798021)) (node (lf 11068262641749675245580) (lf 7822320290746845429784) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027399367) (lf 8486484175180238897236) (lf 14027399367) (lf 14027399367)) (node (lf 65427854647335) (lf 7231790286609372577804) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1187857) (lf 3449251) (lf 1187857) (lf 1187857)) (node (lf 12550856883) (lf 1035953265466703912) (lf 12550856883) (lf 12550856883)) (node (lf 16040730831) (lf 1103478675795738646) (lf 16040730831) (lf 16040730831)) (node (lf 2105583) (lf 7674521155976508391444) (lf 2105583) (lf 2105583))) (node (node (lf 10268893333) (lf 126453166161960) (lf 10268893333) (lf 10268893333)) (node (lf 855787295844221082) (lf 119860189937736) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 2023647) (lf 936856482887630916) (lf 2023647) (lf 2023647)) (node (lf 1007725) (lf 7674539171474529533974) (lf 1007725) (lf 1007725))) (node (node (lf 8338730055520019054755) (lf 981894679258415176) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 9371972910223507357750) (lf 13356277955) (lf 13356277955)) (node (lf 1008927827197329612) (lf 855774093314916360) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3326223) (lf 7010528450110397169700) (lf 3326223) (lf 3326223)))) (node (node (node (lf 79791760605864921497911300) (lf 3260753) (lf 8191264204709729747014) (lf 79791760605864921497911300)) (node (lf 792728653582860428) (lf 900814488306286632) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13758980291) (lf 81372115009544) (lf 13758980291) (lf 13758980291)) (node (lf 135805726941351) (lf 8781325796003048243212) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1543675923) (lf 3441023) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503480342) (lf 7527136367765052981292) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12396644407632502259728) (lf 1103475378200330276) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1007667) (lf 828752501322055700) (lf 1007667) (lf 1007667))) (node (node (lf 221205) (lf 13422878792) (lf 221205) (lf 221205)) (node (lf 96111964126363120197550110) (lf 126458065109076) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1843401) (lf 738667307118723080) (lf 1843401) (lf 1843401)) (node (lf 14093884496544365527102) (lf 7305703369191469744150) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 30239321546787) (lf 1008926169741606923) (lf 30239321546787) (lf 30239321546787)) (node (lf 55531042086981) (lf 9371972912422530613306) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202833862815) (lf 792726996127137800) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277089) (lf 7674728330355460833316) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 90117) (lf 3227943) (lf 828755801064947750) (lf 90117)) (node (lf 56628540137507) (lf 1026943867054456839) (lf 56628540137507) (lf 56628540137507)) (node (lf 112713432342723) (lf 8486403099391829803072) (lf 112713432342723) (lf 112713432342723)) (node (lf 140202699612319) (lf 936842186350477320) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 352267) (lf 3424597) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 12214255656) (lf 3288719403) (lf 3288719403)) (node (lf 1679437) (lf 134701985955848) (lf 1679437) (lf 1679437)) (node (lf 2040039) (lf 828747003226963980) (lf 2040039) (lf 2040039))) (node (node (lf 10134659219) (lf 100064886702087) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 8043681230626878980140) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101206735) (lf 1103490771363348516) (lf 15101206735) (lf 15101206735)) (node (lf 2023669) (lf 8191093040436098662420) (lf 2023669) (lf 2023669))) (node (node (lf 1279072873453092876) (lf 14228185172) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 106115691405487) (lf 126458467762266) (lf 106115691405487) (lf 106115691405487)) (node (lf 2039961) (lf 882782497342062600) (lf 2039961) (lf 2039961)) (node (lf 140203773386943) (lf 891813891356016662) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597573) (lf 3211569) (lf 7674728331454972461094) (lf 1597573)) (node (lf 26940786647049) (lf 7527046284777389129752) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670172896167501956) (lf 8412634141893413404744) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1153045214564942032) (lf 882809985133166600) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 918828891648401546) (lf 3408225) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040452267) (lf 864793387331960872) (lf 16040452267) (lf 16040452267)) (node (lf 114912724082829) (lf 1103472078054785036) (lf 114912724082829) (lf 114912724082829)) (node (lf 130857051963562) (lf 828753600296828940) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 116558434312338) (lf 819738704393715736) (lf 116558434312338) (lf 116558434312338)) (node (lf 9076653868811560468630) (lf 119858981978166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6107586627) (lf 1103512761730449446) (lf 6107586627) (lf 6107586627)) (node (lf 2007253) (lf 7453277320681902964756) (lf 2007253) (lf 2007253))) (node (node (lf 14966579351) (lf 16644137080) (lf 14966579351) (lf 14966579351)) (node (lf 9371810785588751548590) (lf 8264979114614571089974) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 121510733439179) (lf 936830091722391560) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162371) (lf 8191291199919214952470) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 7305766433879904206896) (lf 1409392645)) (node (lf 12550758563) (lf 7084369463003828371480) (lf 12550758563) (lf 12550758563)) (node (lf 44535120453701) (lf 8265096220299510841420) (lf 44535120453701) (lf 44535120453701)) (node (lf 13134604257418382426148) (lf 999913472794427400) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1695889) (lf 3309935) (lf 1695889) (lf 1695889)) (node (lf 12953460911) (lf 1026932871938015272) (lf 12953460911) (lf 12953460911)) (node (lf 6376005711) (lf 134702523645972) (lf 6376005711) (lf 6376005711)) (node (lf 17114718439) (lf 7305793435686459179020) (lf 17114718439) (lf 17114718439))) (node (node (lf 12282175639) (lf 102263641554984) (lf 12282175639) (lf 12282175639)) (node (lf 105016045559987) (lf 109964048269376) (lf 105016045559987) (lf 105016045559987)) (node (lf 12544308438262509764628) (lf 114361558327376) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2023607) (lf 7674737328758622568468) (lf 2023607) (lf 2023607))) (node (node (lf 3422904355) (lf 981886979388424203) (lf 3422904355) (lf 3422904355)) (node (lf 9445602264933595545776) (lf 7822338321638029361206) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6510321741) (lf 747682203089190920) (lf 6510321741) (lf 6510321741)) (node (lf 3293449) (lf 891813891624452122) (lf 3293449) (lf 3293449)))) (node (node (node (lf 319495) (lf 3162443) (lf 999907981276201030) (lf 319495)) (node (lf 97318390292645) (lf 9150485864056349065240) (lf 97318390292645) (lf 97318390292645)) (node (lf 1646789) (lf 9150611997831264501844) (lf 1646789) (lf 1646789)) (node (lf 16040911075) (lf 8781316788803793485836) (lf 16040911075) (lf 16040911075))) (node (node (lf 139273) (lf 3219847) (lf 139273) (lf 139273)) (node (lf 837769598262853778) (lf 109962706092076) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16040714439) (lf 1103496267982045206) (lf 16040714439) (lf 16040714439)) (node (lf 2105553) (lf 6272586620770541846548) (lf 2105553) (lf 2105553))) (node (node (lf 3959644179) (lf 819749699509993516) (lf 3959644179) (lf 3959644179)) (node (lf 12685107373) (lf 139651399532616) (lf 12685107373) (lf 12685107373)) (node (lf 14967005383) (lf 1103503967784779846) (lf 14967005383) (lf 14967005383)) (node (lf 2105533) (lf 7674584207470803320854) (lf 2105533) (lf 2105533))) (node (node (lf 10773096719422698307588) (lf 1008918476045942860) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14161600707) (lf 8043645209526441345082) (lf 14161600707) (lf 14161600707)) (node (lf 69825364451359) (lf 999889283538255880) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293463) (lf 7674638258362913259556) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548871) (lf 3408169) (lf 7305703377987562766374) (lf 548871)) (node (lf 88859811120682653817520134) (lf 1117015860944044043) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377182403) (lf 9150503900445091135552) (lf 125908377182403) (lf 125908377182403)) (node (lf 1843297) (lf 891809487940616200) (lf 1843297) (lf 1843297))) (node (node (lf 1400971) (lf 3359067) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 13690830888) (lf 3154468903) (lf 3154468903)) (node (lf 42336231399437) (lf 134703462531080) (lf 42336231399437) (lf 42336231399437)) (node (lf 1876169) (lf 7453178237092054122508) (lf 1876169) (lf 1876169))) (node (node (lf 10403111059) (lf 112159246352395) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841255) (lf 9150503889449974857772) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101206733) (lf 1103503965503078436) (lf 15101206733) (lf 15101206733)) (node (lf 2023651) (lf 828753600833699860) (lf 2023651) (lf 2023651))) (node (node (lf 516127) (lf 14630871130) (lf 516127) (lf 516127)) (node (lf 106115691372703) (lf 126458870415456) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101141145) (lf 999876089398525960) (lf 15101141145) (lf 15101141145)) (node (lf 1153061708313116862) (lf 7305766419586253045782) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 1204363) (lf 3359031) (lf 7674737338654227218470) (lf 1204363)) (node (lf 1333091880732491784) (lf 102264782405656) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 12027628456416746422278) (lf 8265096218100487585864) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1876195) (lf 999903577189629960) (lf 1876195) (lf 1876195))) (node (node (lf 647185) (lf 3375461) (lf 647185) (lf 647185)) (node (lf 8781505959783715651750) (lf 954868679756480552) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510062301381) (lf 101164466003980) (lf 121510062301381) (lf 121510062301381)) (node (lf 1957999) (lf 7674593209172499939340) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 954846692946640920) (lf 1237015) (lf 1237015)) (node (lf 105565532897432) (lf 136351656640566) (lf 105565532897432) (lf 105565532897432)) (node (lf 14295916739) (lf 134702523875376) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 882806691967041556) (lf 8121147447) (lf 8121147447))) (node (node (lf 794655) (lf 864791193341919286) (lf 794655) (lf 794655)) (node (lf 9371806279240076607646) (lf 7822284278442500816950) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 120410684874907) (lf 738672804676943880) (lf 120410684874907) (lf 120410684874907)) (node (lf 3252619) (lf 828752501724708890) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 7674737344151785357360) (lf 4630683653)) (node (lf 26941055131661) (lf 7379535382582227583000) (lf 26941055131661) (lf 26941055131661)) (node (lf 1477224663142154308) (lf 8412724216084984234060) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 15369789637) (lf 5682263784414951669772) (lf 15369789637) (lf 15369789637))) (node (node (lf 1302663) (lf 3391859) (lf 1302663) (lf 1302663)) (node (lf 12953460881) (lf 1008922871206674472) (lf 12953460881) (lf 12953460881)) (node (lf 7449731147) (lf 1103492969312894996) (lf 7449731147) (lf 7449731147)) (node (lf 17114718439) (lf 6051207677487115059220) (lf 17114718439) (lf 17114718439))) (node (node (lf 6715326495144419672198) (lf 112159246352424) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 103916399648923) (lf 123158187999296) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832803989) (lf 1103490773108179006) (lf 14832803989) (lf 14832803989)) (node (lf 206716307161204) (lf 8191264177221939052564) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12013838499) (lf 1144016568389681163) (lf 12013838499) (lf 12013838499)) (node (lf 1153027620096901296) (lf 8486457137089800208438) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 761933) (lf 909811792090447880) (lf 761933) (lf 761933)) (node (lf 3244301) (lf 7453376403172240179226) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1630343) (lf 3342667) (lf 7305793463174249873470) (lf 1630343)) (node (lf 95119232770189) (lf 8412634115505134338072) (lf 95119232770189) (lf 95119232770189)) (node (lf 99739700883462732043010058) (lf 8486529214475047567450) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911015) (lf 6493929530858903093260) (lf 16040911015) (lf 16040911015))) (node (node (lf 663569) (lf 3441021) (lf 663569) (lf 663569)) (node (lf 34638307581975) (lf 123156845821996) (lf 34638307581975) (lf 34638307581975)) (node (lf 44535523156041) (lf 1103478676064174106) (lf 44535523156041) (lf 44535523156041)) (node (lf 140753461969072) (lf 7231817312605183361044) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 120409073901723) (lf 1026915279751708683) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356244535) (lf 125358016593996) (lf 35738356244535) (lf 35738356244535)) (node (lf 16577716375) (lf 1103512764146368586) (lf 16577716375) (lf 16577716375)) (node (lf 140753864720572) (lf 7231871356900223533078) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 94569074278532) (lf 981901276328181844) (lf 94569074278532) (lf 94569074278532)) (node (lf 8338874188302428700867) (lf 8265042167208377647162) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321435) (lf 855775192826560520) (lf 15101321435) (lf 15101321435)) (node (lf 3277083) (lf 909828290805055524) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 286739) (lf 3195179) (lf 891813892429758502) (lf 286739)) (node (lf 819750800901554310) (lf 1117019160485757030) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117111747289221) (lf 9371927879724791709760) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457348688) (lf 1071953475719790600) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 81000834017446539126980612) (lf 3539291) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 15301640232) (lf 7449468967) (lf 7449468967)) (node (lf 59928551661581) (lf 114357464334344) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040878283) (lf 6272631652368769122316) (lf 16040878283) (lf 16040878283))) (node (node (lf 14161240211) (lf 126452897726475) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322663) (lf 9371927868729675431980) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709085524113) (lf 134702523793446) (lf 123709085524113) (lf 123709085524113)) (node (lf 1859763) (lf 7674593213570546450452) (lf 1859763) (lf 1859763))) (node (node (lf 6375596059) (lf 15033524320) (lf 6375596059) (lf 6375596059)) (node (lf 105015911309487) (lf 136354743648356) (lf 105015911309487) (lf 105015911309487)) (node (lf 52232909840411) (lf 738671705165299720) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249067233) (lf 7453367393773962166294) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1597587) (lf 3359035) (lf 882806693443436586) (lf 1597587)) (node (lf 10994466657705893576714) (lf 116558433779736) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12027736546106338197510) (lf 8412697192288196706376) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15504007363) (lf 999906875724562440) (lf 15504007363) (lf 15504007363))) (node (node (lf 385055) (lf 3506533) (lf 385055) (lf 385055)) (node (lf 26941055115281) (lf 918844280247222312) (lf 26941055115281) (lf 26941055115281)) (node (lf 990906280989769924) (lf 1103496267310956556) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1648378493358686254) (lf 7305703363693911605260) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 10256524826167014998022) (lf 1035911486239457304) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1116998273120780440) (lf 112162668904506) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1728659) (lf 1103492971191943216) (lf 1728659) (lf 1728659)) (node (lf 17114800375) (lf 1071957876316946452) (lf 17114800375) (lf 17114800375))) (node (node (lf 794641) (lf 1008906381418037302) (lf 794641) (lf 794641)) (node (lf 106115691421881) (lf 7527172402059630149686) (lf 106115691421881) (lf 106115691421881)) (node (lf 990912328639266970) (lf 855766396733407240) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3449251) (lf 6494019610548032061466) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221601413) (lf 3162439) (lf 936853188446388286) (lf 13221601413)) (node (lf 26941055082509) (lf 9150449835259330035736) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614661) (lf 9371972922318135263308) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 6493920523659648335884) (lf 1892455) (lf 1892455))) (node (node (lf 1695903) (lf 3375481) (lf 1695903) (lf 1695903)) (node (lf 3691405331) (lf 1144034160575987752) (lf 3691405331) (lf 3691405331)) (node (lf 14027448523) (lf 1103512760522489876) (lf 14027448523) (lf 14027448523)) (node (lf 17114718383) (lf 7231799298206673846292) (lf 17114718383) (lf 17114718383))) (node (node (lf 1677910025) (lf 123154362794024) (lf 1677910025) (lf 1677910025)) (node (lf 105015911211163) (lf 139650862661696) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728711) (lf 1103492972534120516) (lf 1728711) (lf 1728711)) (node (lf 1040507) (lf 828747003898052630) (lf 1040507) (lf 1040507))) (node (node (lf 15235080355) (lf 1144019866924613643) (lf 15235080355) (lf 15235080355)) (node (lf 5033746499) (lf 9371927874227233570870) (lf 5033746499) (lf 5033746499)) (node (lf 15101305045) (lf 747687700647411720) (lf 15101305045) (lf 15101305045)) (node (lf 3244303) (lf 7305658340891777351716) (lf 3244303) (lf 3244303)))) (node (node (node (lf 40134926082057) (lf 3178833) (lf 8191246189211708604484) (lf 40134926082057)) (node (lf 103915728511117) (lf 9150620972045170425880) (lf 103915728511117) (lf 103915728511117)) (node (lf 120410416455883) (lf 134699569741832) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407143526599) (lf 7453160222693544607756) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14027202705) (lf 3359103) (lf 14027202705) (lf 14027202705)) (node (lf 11437512784544503578662) (lf 139649520484396) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 101553310987325458780586000) (lf 1103492969715548186) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974899) (lf 8781343814799604269076) (lf 974899) (lf 974899))) (node (node (lf 981886983952621706) (lf 12483387450) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 69823350956063) (lf 119860995244116) (lf 69823350956063) (lf 69823350956063)) (node (lf 1745097) (lf 666609712007053320) (lf 1745097) (lf 1745097)) (node (lf 14093884496544902529118) (lf 7231889371298733047830) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1026915284114751620) (lf 1026937272601968724) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 46734412161093) (lf 8486484160886587736122) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114603743) (lf 936839987327189000) (lf 17114603743) (lf 17114603743)) (node (lf 3522845) (lf 7674701308757696561188) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1106053) (lf 3391789) (lf 1071957877524906022) (lf 1106053)) (node (lf 8486322024707295297670) (lf 1008889885857480728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7822338331541218279556) (lf 9372062987713613070400) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17248821471) (lf 111063023042568) (lf 17248821471) (lf 17248821471))) (node (node (lf 112711552835717) (lf 3293535) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819243183) (lf 864791188308672552) (lf 12819243183) (lf 12819243183)) (node (lf 100344827939107644646129676) (lf 1103463281961631756) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15973761226) (lf 7305649320498383061004) (lf 15973761226) (lf 15973761226))) (node (node (lf 5704458261) (lf 10200743943) (lf 5704458261) (lf 5704458261)) (node (lf 9076653869361651925158) (lf 105565330604086) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728595) (lf 1103490771497566246) (lf 1728595) (lf 1728595)) (node (lf 958565) (lf 7305676346494193844244) (lf 958565) (lf 958565))) (node (node (lf 10671579287) (lf 15435874311) (lf 10671579287) (lf 10671579287)) (node (lf 140200551866527) (lf 139654620758136) (lf 140200551866527) (lf 140200551866527)) (node (lf 104576584816600607743361050) (lf 855765297221763080) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17249018049) (lf 7453376400973216923670) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 872488965) (lf 3244351) (lf 882806693846089776) (lf 872488965)) (node (lf 102815948431523) (lf 126454038577176) (lf 102815948431523) (lf 102815948431523)) (node (lf 15503777987) (lf 8486511190180933402696) (lf 15503777987) (lf 15503777987)) (node (lf 1876069) (lf 999907975236206600) (lf 1876069) (lf 1876069))) (node (node (lf 1187979) (lf 3457383) (lf 1187979) (lf 1187979)) (node (lf 11215908654132681342992) (lf 1117002666804314152) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 990906280989720716) (lf 1103466581033435156) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1958119) (lf 909828289194442764) (lf 1958119) (lf 1958119))) (node (node (lf 100615582834835) (lf 327691) (lf 100615582834835) (lf 100615582834835)) (node (lf 11585104751532957909034) (lf 125356808634426) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 46734814781461) (lf 134702926594110) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089207) (lf 7674728321559367811092) (lf 2089207) (lf 2089207))) (node (node (lf 1335331) (lf 1116992772475125814) (lf 1335331) (lf 1335331)) (node (lf 141300197744817) (lf 8412616117599299239990) (lf 141300197744817) (lf 141300197744817)) (node (lf 6241869909) (lf 936831191234035720) (lf 6241869909) (lf 6241869909)) (node (lf 3178761) (lf 7231916395095520575514) (lf 3178761) (lf 3178761)))) (node (node (node (lf 882795696851353733) (lf 3293511) (lf 936856486981271620) (lf 882795696851353733)) (node (lf 11068532859376786292772) (lf 8043681219631762702360) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14027399367) (lf 9371927890719907987540) (lf 14027399367) (lf 14027399367)) (node (lf 13208400242012121219142) (lf 7305577262904345001996) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1140957193) (lf 3473785) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 1117019159478976552) (lf 12282388643) (lf 12282388643)) (node (lf 13893198023) (lf 134702523662358) (lf 13893198023) (lf 13893198023)) (node (lf 1958097) (lf 8191029990041315360788) (lf 1958097) (lf 1958097))) (node (node (lf 12416393367) (lf 136348502523944) (lf 12416393367) (lf 12416393367)) (node (lf 855787295844155546) (lf 123158724870216) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1826967) (lf 1103503967650562116) (lf 1826967) (lf 1826967)) (node (lf 893021) (lf 8191048005539336503318) (lf 893021) (lf 893021))) (node (node (lf 1351717) (lf 1026930675263766600) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 9371981917422762115126) (lf 13624713411) (lf 13624713411)) (node (lf 1826911) (lf 882795691481792520) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 828759099465662500) (lf 3162391) (lf 3162391)))) (node (node (node (lf 79791760605869320014209030) (lf 3293521) (lf 8781560015069509140550) (lf 79791760605869320014209030)) (node (lf 846773498580123788) (lf 918828887084204072) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14698520779) (lf 134700240912392) (lf 14698520779) (lf 14698520779)) (node (lf 131407143297191) (lf 6051225687487578062860) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812111379) (lf 3506559) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091763) (lf 7822284272944942678060) (lf 105015777091763) (lf 105015777091763)) (node (lf 114912858317001) (lf 1103478676735262756) (lf 114912858317001) (lf 114912858317001)) (node (lf 811091) (lf 7010501419716539875348) (lf 811091) (lf 811091))) (node (node (lf 221197) (lf 13690830855) (lf 221197) (lf 221197)) (node (lf 96114251527134608856825886) (lf 136353669906516) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 2040033) (lf 747674506507681800) (lf 2040033) (lf 2040033)) (node (lf 141304358887615) (lf 7674638250666331865110) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 30239724216359) (lf 1008926172627337306) (lf 30239724216359) (lf 30239724216359)) (node (lf 55531042021381) (lf 9372062984415078187066) (lf 55531042021381) (lf 55531042021381)) (node (lf 14967070927) (lf 101166478606344) (lf 14967070927) (lf 14967070927)) (node (lf 3359011) (lf 7453376408669798318116) (lf 3359011) (lf 3359011)))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 7305676356389798494246) (lf 155653)) (node (lf 56628540203047) (lf 1026943869671735392) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907571876035) (lf 9150485886046581620800) (lf 125907571876035) (lf 125907571876035)) (node (lf 17114587343) (lf 101166881308680) (lf 17114587343) (lf 17114587343))) (node (node (lf 614411) (lf 3473749) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 12482723880) (lf 3288719399) (lf 3288719399)) (node (lf 44535388921925) (lf 16443179016) (lf 44535388921925) (lf 44535388921925)) (node (lf 1892553) (lf 7010456379322219577356) (lf 1892553) (lf 1892553))) (node (node (lf 10403094675) (lf 100064618266635) (lf 10403094675) (lf 10403094675)) (node (lf 135802505339063) (lf 8265042159511796252716) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709085556937) (lf 1103492970386636836) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007267) (lf 8781388850795878055956) (lf 2007267) (lf 2007267))) (node (node (lf 1302559) (lf 14227767307) (lf 1302559) (lf 1302559)) (node (lf 106115691405471) (lf 136354072559706) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101239497) (lf 891789696731021320) (lf 15101239497) (lf 15101239497)) (node (lf 1153061708850118878) (lf 936849887629803542) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 1204359) (lf 3244337) (lf 8191237165519779430438) (lf 1204359)) (node (lf 1333091880732508196) (lf 8264916047727113371672) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1630279) (lf 8486421118188385828936) (lf 1630279) (lf 1630279)) (node (lf 1859683) (lf 891817184522125320) (lf 1859683) (lf 1859683))) (node (node (lf 918828891447050372) (lf 3440993) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819226791) (lf 954865381221548072) (lf 12819226791) (lf 12819226791)) (node (lf 121509793849541) (lf 1103473177566429196) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315693645) (lf 7231871351402665394188) (lf 7315693645) (lf 7315693645))) (node (node (lf 954846693886673028) (lf 864774700399067160) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115288719513) (lf 123157516910646) (lf 106115288719513) (lf 106115288719513)) (node (lf 6107586579) (lf 1103478677137915946) (lf 6107586579) (lf 6107586579)) (node (lf 2023543) (lf 7674638249566820237332) (lf 2023543) (lf 2023543))) (node (node (lf 14966841503) (lf 17046683659) (lf 14966841503) (lf 14966841503)) (node (lf 9371810785588751548574) (lf 8412553067204515938358) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 121510733373595) (lf 999880487445102600) (lf 121510733373595) (lf 121510733373595)) (node (lf 3187075) (lf 6125057707475405668378) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3375425) (lf 7305793455477668479024) (lf 2483134469)) (node (lf 6862972516324592599178) (lf 7379517368183718068248) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 40136939708425) (lf 9150539935839179931724) (lf 40136939708425) (lf 40136939708425)) (node (lf 13134604253569890156580) (lf 1071971067906097160) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1302667) (lf 3342703) (lf 1302667) (lf 1302667)) (node (lf 106114751766673) (lf 1117004865827602472) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449747535) (lf 1103486372243030036) (lf 7449747535) (lf 7449747535)) (node (lf 16040911023) (lf 7674728317161321299980) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615985488019) (lf 102263909990440) (lf 100615985488019) (lf 100615985488019)) (node (lf 105016045559979) (lf 112163071557696) (lf 105016045559979) (lf 105016045559979)) (node (lf 14295916741) (lf 134705074077790) (lf 14295916741) (lf 14295916741)) (node (lf 2039929) (lf 8191246162823429537812) (lf 2039929) (lf 2039929))) (node (node (lf 87650737709102135901454371) (lf 1026922976333217803) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1153027620231151800) (lf 9150503894947532996662) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 794717) (lf 101165404733448) (lf 794717) (lf 794717)) (node (lf 3326217) (lf 999900282681540634) (lf 3326217) (lf 3326217)))) (node (node (node (lf 581639) (lf 3195211) (lf 1071965575314260038) (lf 581639)) (node (lf 103915728511147) (lf 9371846792941266337816) (lf 103915728511147) (lf 103915728511147)) (node (lf 1712329) (lf 8412724223781565628506) (lf 1712329) (lf 1712329)) (node (lf 15504007367) (lf 5682272791614206427148) (lf 15504007367) (lf 15504007367))) (node (node (lf 3288473609) (lf 3375485) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 112161729380396) (lf 1499191) (lf 1499191)) (node (lf 16040845519) (lf 1103503964563554326) (lf 16040845519) (lf 16040845519)) (node (lf 2105521) (lf 6493947549655459119124) (lf 2105521) (lf 2105521))) (node (node (lf 6107389979) (lf 837764098019508268) (lf 6107389979) (lf 6107389979)) (node (lf 12953559213) (lf 116561923440716) (lf 12953559213) (lf 12953559213)) (node (lf 14161600663) (lf 1103512763877933126) (lf 14161600663) (lf 14161600663)) (node (lf 2007261) (lf 8191093041535610290198) (lf 2007261) (lf 2007261))) (node (node (lf 88255274378863047984037892) (lf 1026932874287022156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15235342531) (lf 8265006138411358617658) (lf 15235342531) (lf 15235342531)) (node (lf 12913153249393756454942) (lf 765703198936973320) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326231) (lf 855785095276511268) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 155659) (lf 3457321) (lf 7674638259462424887334) (lf 155659)) (node (lf 88859811120685952419553286) (lf 1144037459715145824) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 125907840344261) (lf 8043735284817523802176) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510338141) (lf 909823886718533640) (lf 6510338141) (lf 6510338141))) (node (node (lf 1663115) (lf 3391835) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 14227767336) (lf 4228243499) (lf 4228243499)) (node (lf 59928551710733) (lf 134703730999304) (lf 59928551710733) (lf 59928551710733)) (node (lf 16711983305) (lf 7674539165976971395084) (lf 16711983305) (lf 16711983305))) (node (node (lf 12013723795) (lf 116557292929035) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 9371864818334892130348) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709085556881) (lf 1103512761596231716) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023635) (lf 7231871355800711905300) (lf 2023635) (lf 2023635))) (node (node (lf 778271) (lf 15033171975) (lf 778271) (lf 778271)) (node (lf 140200686117047) (lf 136354475212896) (lf 140200686117047) (lf 140200686117047)) (node (lf 16711950489) (lf 1071933684510195720) (lf 16711950489) (lf 16711950489)) (node (lf 1148553160883421374) (lf 7674701301061115166742) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1335435) (lf 3408183) (lf 8191246172719034187814) (lf 1335435)) (node (lf 1400875) (lf 105563317338136) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 8412670170690432434248) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789635) (lf 1071961172301299720) (lf 15369789635) (lf 15369789635))) (node (node (lf 253963) (lf 3391845) (lf 253963) (lf 253963)) (node (lf 1450033) (lf 1008911876090232872) (lf 1450033) (lf 1450033)) (node (lf 114912724033677) (lf 1103489670241091596) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438291535) (lf 8781397853597086302220) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 30238247673875) (lf 981868290710913048) (lf 30238247673875) (lf 30238247673875)) (node (lf 136352328261814) (lf 139650191573046) (lf 136352328261814) (lf 136352328261814)) (node (lf 14295916691) (lf 1103486374122078256) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 891813891221798932) (lf 8523800679) (lf 8523800679))) (node (node (lf 532505) (lf 918834388870463542) (lf 532505) (lf 532505)) (node (lf 1581121) (lf 8265006136212335362102) (lf 1581121) (lf 1581121)) (node (lf 999920078253867210) (lf 747680004065902600) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260675) (lf 7305649328194964455450) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 882809992917844030) (lf 4630814725)) (node (lf 59926672416811) (lf 9371783742546483036184) (lf 59926672416811) (lf 59926672416811)) (node (lf 1477220814650114056) (lf 9150593979034708475980) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 15369789605) (lf 6051198665889813790732) (lf 15369789605) (lf 15369789605))) (node (node (lf 1433735) (lf 3424627) (lf 1433735) (lf 1433735)) (node (lf 864788446912544912) (lf 1026937269984591912) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6375989319) (lf 936830094205911060) (lf 6375989319) (lf 6375989319)) (node (lf 16040911055) (lf 6124994653782087483412) (lf 16040911055) (lf 16040911055))) (node (node (lf 1253401) (lf 116557292929064) (lf 1253401) (lf 1253401)) (node (lf 103916399583387) (lf 125357211287616) (lf 103916399583387) (lf 103916399583387)) (node (lf 14295802005) (lf 1103496270666399806) (lf 14295802005) (lf 14295802005)) (node (lf 25233924212) (lf 8781559987581718446100) (lf 25233924212) (lf 25233924212))) (node (node (lf 15235063971) (lf 918839886160166976) (lf 15235063971) (lf 15235063971)) (node (lf 1597507) (lf 9371900852629469298742) (lf 1597507) (lf 1597507)) (node (lf 15101305051) (lf 936833390257324040) (lf 15101305051) (lf 15101305051)) (node (lf 3293453) (lf 7674737332057157451802) (lf 3293453) (lf 3293453)))) (node (node (node (lf 40133852209157) (lf 3391821) (lf 7674728344649111994430) (lf 40133852209157)) (node (lf 103915460059277) (lf 8412697165899917639704) (lf 103915460059277) (lf 103915460059277)) (node (lf 12175202411205714526218) (lf 9150621008329054142554) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16577781959) (lf 828744804203675660) (lf 16577781959) (lf 16577781959))) (node (node (lf 5436219409) (lf 3473789) (lf 5436219409) (lf 5436219409)) (node (lf 65425170161703) (lf 125355869110316) (lf 65425170161703) (lf 65425170161703)) (node (lf 53331750412361) (lf 134702523695130) (lf 53331750412361) (lf 53331750412361)) (node (lf 1007735) (lf 7305604288900155785236) (lf 1007735) (lf 1007735))) (node (node (lf 120409073868947) (lf 12214255627) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356244527) (lf 126457528238156) (lf 35738356244527) (lf 35738356244527)) (node (lf 16577519767) (lf 1103503968455868496) (lf 16577519767) (lf 16577519767)) (node (lf 2089087) (lf 7305658333195195957270) (lf 2089087) (lf 2089087))) (node (node (lf 125355869642914) (lf 1008922874092453972) (lf 125355869642914) (lf 125355869642914)) (node (lf 1613893) (lf 9371846811632964010042) (lf 1613893) (lf 1613893)) (node (lf 123710025195727) (lf 882796790993436680) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293467) (lf 936849888569327652) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 548883) (lf 3244331) (lf 909828290939273254) (lf 548883)) (node (lf 1035923583015338118) (lf 10200875032) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125907840311429) (lf 9150593972437638709312) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101321437) (lf 104465953177608) (lf 15101321437) (lf 15101321437))) (node (node (lf 95117487743109) (lf 3162463) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449600047) (lf 16643981352) (lf 7449600047) (lf 7449600047)) (node (lf 100344827939109294114947140) (lf 134705073340424) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040878251) (lf 6493992581253686394892) (lf 16040878251) (lf 16040878251))) (node (node (lf 7748434236364146507923) (lf 83571943735320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322647) (lf 9150611975841031946284) (lf 135802505322647) (lf 135802505322647)) (node (lf 14027399313) (lf 101166210834470) (lf 14027399313) (lf 14027399313)) (node (lf 1728691) (lf 8191102047635353419796) (lf 1728691) (lf 1728691))) (node (node (lf 4228112407) (lf 15301640199) (lf 4228112407) (lf 4228112407)) (node (lf 105015911309471) (lf 139653278580836) (lf 105015911309471) (lf 105015911309471)) (node (lf 104576584825608357357961290) (lf 747678904554258440) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17249067201) (lf 7674728322658879438870) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1597603) (lf 3391803) (lf 7453376411968333201450) (lf 1597603)) (node (lf 10994520702000933650442) (lf 119856968712216) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13490512067) (lf 8486484168583169130568) (lf 13490512067) (lf 13490512067)) (node (lf 15504007331) (lf 1071964470836232200) (lf 15504007331) (lf 15504007331))) (node (node (lf 647199) (lf 3539301) (lf 647199) (lf 647199)) (node (lf 35737416572945) (lf 954873077803057192) (lf 35737416572945) (lf 35737416572945)) (node (lf 936861435992506508) (lf 1103503963892465676) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1648386740299874350) (lf 855785093665898508) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 10256632915856673923078) (lf 1116976279532273688) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 136352328261784) (lf 116560715481146) (lf 136352328261784) (lf 136352328261784)) (node (lf 14698569923) (lf 1103496269726875696) (lf 14698569923) (lf 14698569923)) (node (lf 2040055) (lf 7305766418486741418004) (lf 2040055) (lf 2040055))) (node (node (lf 794689) (lf 1026920777309929483) (lf 794689) (lf 794689)) (node (lf 106115691421873) (lf 7822320307239519846454) (lf 106115691421873) (lf 106115691421873)) (node (lf 999919527894007962) (lf 882787994900283400) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3514795) (lf 828755800259641370) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 3211591) (lf 1071961177267748926) (lf 11074183301)) (node (lf 59926672416805) (lf 9371810764144247308312) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490512069) (lf 9371981929517390020684) (lf 13490512069) (lf 13490512069)) (node (lf 56631493189671) (lf 828743704692031500) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1695919) (lf 3408249) (lf 1695919) (lf 1695919)) (node (lf 3959840803) (lf 1026943867054456872) (lf 3959840803) (lf 3959840803)) (node (lf 14027448519) (lf 1103472078725873686) (lf 14027448519) (lf 14027448519)) (node (lf 140203773452495) (lf 7305586274501646270484) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1677893641) (lf 125353386082344) (lf 1677893641) (lf 1677893641)) (node (lf 102816351084699) (lf 112163608428616) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728663) (lf 936856482484977732) (lf 1728663) (lf 1728663)) (node (lf 1007707) (lf 7231817313704694988822) (lf 1007707) (lf 1007707))) (node (node (lf 12013887651) (lf 1144019867797536832) (lf 12013887651) (lf 12013887651)) (node (lf 5570617411) (lf 9150593966940080570422) (lf 5570617411) (lf 5570617411)) (node (lf 15101305037) (lf 792723697592205320) (lf 15101305037) (lf 15101305037)) (node (lf 3260687) (lf 7674593222366639472676) (lf 3260687) (lf 3260687)))) (node (node (node (lf 79790579942186610048679940) (lf 3211601) (lf 8191291225207982391364) (lf 79790579942186610048679940)) (node (lf 103915460010125) (lf 11543085096) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893214411) (lf 81371712356360) (lf 13893214411) (lf 13893214411)) (node (lf 127008828350631) (lf 7674521151578461880332) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 114361021636748) (lf 3383707) (lf 114361021636748) (lf 114361021636748)) (node (lf 11437512784544503578646) (lf 7379517379178834346028) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12396576851988690042896) (lf 1103496268250480666) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1007715) (lf 6125057704176870785044) (lf 1007715) (lf 1007715))) (node (node (lf 981886983751221386) (lf 12885426187) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 69823216705591) (lf 123159530176596) (lf 69823216705591) (lf 69823216705591)) (node (lf 2040021) (lf 675616911396012040) (lf 2040021) (lf 2040021)) (node (lf 14093884496544902529086) (lf 828759098526138390) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 125355869642884) (lf 1035944471588290644) (lf 125355869642884) (lf 125355869642884)) (node (lf 55530505183301) (lf 9371927876426256826426) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101321375) (lf 999890383049900040) (lf 15101321375) (lf 15101321375)) (node (lf 3178785) (lf 8191210142822503530532) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 7305766428382346068006) (lf 1138821)) (node (lf 26940786663461) (lf 1116976278524985368) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412634141899923931268) (lf 7822338331533634011208) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345490641) (lf 114361557975048) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 774698310208405636) (lf 3318163) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040468655) (lf 954863182198259752) (lf 16040468655) (lf 16040468655)) (node (lf 100344827939109294114897932) (lf 666609718919331852) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15973761194) (lf 7674584201973245181964) (lf 15973761194) (lf 15973761194))) (node (node (lf 5704425477) (lf 10201653272) (lf 5704425477) (lf 5704425477)) (node (lf 9076653869361651925142) (lf 109963377180726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6107603027) (lf 1103492970520854566) (lf 6107603027) (lf 6107603027)) (node (lf 958549) (lf 828759098391920660) (lf 958549) (lf 958549))) (node (node (lf 12819095707) (lf 15435874315) (lf 12819095707) (lf 12819095707)) (node (lf 140200551833775) (lf 7379535399074901999670) (lf 140200551833775) (lf 140200551833775)) (node (lf 104576584825607806998102042) (lf 882786895388639240) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2105569) (lf 7674737329858134196246) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1409359877) (lf 3277119) (lf 891813893100847152) (lf 1409359877)) (node (lf 11611234467) (lf 136349643374616) (lf 11611234467) (lf 11611234467)) (node (lf 15503843527) (lf 9371954905720602493000) (lf 15503843527) (lf 15503843527)) (node (lf 59930162520133) (lf 1071965570347876360) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1187975) (lf 3162479) (lf 1187975) (lf 1187975)) (node (lf 11215908654132681310224) (lf 954875276826345512) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1695823) (lf 1103472078591655956) (lf 1695823) (lf 1695823)) (node (lf 2089199) (lf 936849886958714892) (lf 2089199) (lf 2089199))) (node (node (lf 10268893331) (lf 1138728) (lf 10268893331) (lf 10268893331)) (node (lf 11585104751532957909018) (lf 126456320278586) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12544308438262509879364) (lf 134703329247300) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17114783927) (lf 8191237155624174780436) (lf 17114783927) (lf 17114783927))) (node (node (lf 2617548835) (lf 1144014370239397942) (lf 2617548835) (lf 2617548835)) (node (lf 106115557171377) (lf 8486403093894271664182) (lf 106115557171377) (lf 106115557171377)) (node (lf 6241869901) (lf 999881586956746760) (lf 6241869901) (lf 6241869901)) (node (lf 3211529) (lf 7305703371390492999706) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3342663) (lf 999906881764573252) (lf 1105927)) (node (lf 11068532859376786292748) (lf 8265042148516679974936) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1646791) (lf 8412724220483030745172) (lf 1646791) (lf 1646791)) (node (lf 13208400242012121219110) (lf 7453151215494289850380) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 139277) (lf 3506553) (lf 139277) (lf 139277)) (node (lf 12282388627) (lf 100067101294636) (lf 12282388627) (lf 12282388627)) (node (lf 14966972619) (lf 1103489670912180246) (lf 14966972619) (lf 14966972619)) (node (lf 1958065) (lf 8781325800401094754324) (lf 1958065) (lf 1958065))) (node (node (lf 12416393365) (lf 139646432772107) (lf 12416393365) (lf 12416393365)) (node (lf 846779546229620890) (lf 125357748158536) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 2023623) (lf 1103512763743715396) (lf 2023623) (lf 2023623)) (node (lf 1711434936395595868) (lf 828752501456273430) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 24741763391523) (lf 954875280248963148) (lf 24741763391523) (lf 24741763391523)) (node (lf 14161584323) (lf 9372062982216054931510) (lf 14161584323) (lf 14161584323)) (node (lf 69825498701915) (lf 891802890870751240) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211543) (lf 7010555471708161441828) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1138699) (lf 3342673) (lf 8191291226307494019142) (lf 1138699)) (node (lf 846771849111306380) (lf 1026915279751708712) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698537163) (lf 134700509380616) (lf 14698537163) (lf 14698537163)) (node (lf 135805189808295) (lf 6125012663782550487052) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1812127763) (lf 3539327) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957927) (lf 8043645201829859950636) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085573325) (lf 134702523777060) (lf 123709085573325) (lf 123709085573325)) (node (lf 811059) (lf 7231862348601457147924) (lf 811059) (lf 811059))) (node (node (lf 761883) (lf 13690830859) (lf 761883) (lf 761883)) (node (lf 96114251527134608588390430) (lf 139652204838996) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1843353) (lf 765688905285599240) (lf 1843353) (lf 1843353)) (node (lf 141304358756543) (lf 8191147084731138834454) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 56628003282983) (lf 1026940568519524363) (lf 56628003282983) (lf 56628003282983)) (node (lf 97926090784102505085681668) (lf 8043681241621995257920) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114587355) (lf 882798990016725000) (lf 17114587355) (lf 17114587355)) (node (lf 3195173) (lf 7674737337554715590692) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 828759099599880230) (lf 286725)) (node (lf 88858040197222780681601030) (lf 1035951068658057312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111747289283) (lf 9371846814931498893376) (lf 117111747289283) (lf 117111747289283)) (node (lf 17114587295) (lf 855780690384781320) (lf 17114587295) (lf 17114587295))) (node (node (lf 1155211) (lf 3490133) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 12885426216) (lf 4228259887) (lf 4228259887)) (node (lf 44535388921869) (lf 134702925594632) (lf 44535388921869) (lf 44535388921869)) (node (lf 16711999689) (lf 7231817308207136849932) (lf 16711999689) (lf 16711999689))) (node (node (lf 12013707411) (lf 102263909990407) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 8412616112101741101100) (lf 101717107859607) (lf 101717107859607)) (node (lf 14027432137) (lf 1103496268921569316) (lf 14027432137) (lf 14027432137)) (node (lf 2007251) (lf 6272640663966070390804) (lf 2007251) (lf 2007251))) (node (node (lf 253979) (lf 14228217940) (lf 253979) (lf 253979)) (node (lf 140200686117051) (lf 139652607492186) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101239449) (lf 909804095508938760) (lf 15101239449) (lf 15101239449)) (node (lf 1153061708850118846) (lf 1071957876451164182) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 1335431) (lf 3260721) (lf 8781532975879558823974) (lf 1335431)) (node (lf 1333088032240467976) (lf 8412490000317058220056) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 56629748359235) (lf 9150503904843137646664) (lf 56629748359235) (lf 56629748359235)) (node (lf 6913040483) (lf 909831583300042760) (lf 6913040483) (lf 6913040483))) (node (node (lf 253969) (lf 3490145) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 981886979388424232) (lf 16040452263) (lf 16040452263)) (node (lf 112713566560397) (lf 1103478675124649996) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693613) (lf 7305658327697637818380) (lf 7315693613) (lf 7315693613))) (node (node (lf 116558232961156) (lf 900803497418096664) (lf 116558232961156) (lf 116558232961156)) (node (lf 136902151184567) (lf 125356540198966) (lf 136902151184567) (lf 136902151184567)) (node (lf 1745107) (lf 134702523826218) (lf 1745107) (lf 1745107)) (node (lf 8523817079) (lf 8781442893991406600212) (lf 8523817079) (lf 8523817079))) (node (node (lf 999903581552459926) (lf 17046790270) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9371810785588751483038) (lf 9150422830154240180278) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 122610245066955) (lf 1071938082556772360) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195139) (lf 6272631660065350516762) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630618117) (lf 3408193) (lf 7674728336952530599984) (lf 4630618117)) (node (lf 1417261) (lf 9371765728147973521432) (lf 1417261) (lf 1417261)) (node (lf 44535120453641) (lf 9150566957436944203852) (lf 44535120453641) (lf 44535120453641)) (node (lf 107598678076771388835266596) (lf 1071978764487606280) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1433739) (lf 3482023) (lf 1433739) (lf 1433739)) (node (lf 12953460909) (lf 1144026463994478632) (lf 12953460909) (lf 12953460909)) (node (lf 5302214727) (lf 1103489670777962516) (lf 5302214727) (lf 5302214727)) (node (lf 17114718415) (lf 7674737324360576057356) (lf 17114718415) (lf 17114718415))) (node (node (lf 12282159251) (lf 105562176487464) (lf 12282159251) (lf 12282159251)) (node (lf 105016045559963) (lf 116561118134336) (lf 105016045559963) (lf 105016045559963)) (node (lf 14295916693) (lf 134706147819630) (lf 14295916693) (lf 14295916693)) (node (lf 206716307161204) (lf 8781541973183208931348) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 11208532131) (lf 1026922978950807610) (lf 11208532131) (lf 11208532131)) (node (lf 1153027620231151792) (lf 8043735279319965663286) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6241820749) (lf 882790193923571720) (lf 6241820749) (lf 6241820749)) (node (lf 3178765) (lf 7305793443383040573466) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1237127) (lf 3244363) (lf 936859785516154954) (lf 1237127)) (node (lf 97318390292621) (lf 7822338305145354944536) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 8486511200076538052698) (lf 1663051) (lf 1663051)) (node (lf 15504007335) (lf 6051207673089068548108) (lf 15504007335) (lf 15504007335))) (node (node (lf 5435957257) (lf 3391869) (lf 5435957257) (lf 5435957257)) (node (lf 34638307680295) (lf 116559775957036) (lf 34638307680295) (lf 34638307680295)) (node (lf 8781650092566125297862) (lf 1103512760656707606) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1712305) (lf 828747003763834900) (lf 1712305) (lf 1712305))) (node (node (lf 85232590957989897410068490) (lf 954857688062918700) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105565801365676) (lf 119860458373196) (lf 105565801365676) (lf 105565801365676)) (node (lf 16577716423) (lf 1103496271471706186) (lf 16577716423) (lf 16577716423)) (node (lf 2007229) (lf 6494001593950499291158) (lf 2007229) (lf 2007229))) (node (node (lf 125905692565667) (lf 1026932871938015243) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161633475) (lf 8412580091001303466042) (lf 14161633475) (lf 14161633475)) (node (lf 12913288357932668928030) (lf 792724797103849480) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3195163) (lf 882806693040783396) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 286731) (lf 3522857) (lf 855785095410728998) (lf 286731)) (node (lf 88859811120685952352403462) (lf 1144039658134208523) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713432342661) (lf 8265096213702441074752) (lf 112713432342661) (lf 112713432342661)) (node (lf 6510338129) (lf 936845484885409800) (lf 6510338129) (lf 6510338129))) (node (node (lf 1155085) (lf 3440987) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 14630469672) (lf 7449468971) (lf 7449468971)) (node (lf 59928820162629) (lf 114357061681160) (lf 59928820162629) (lf 59928820162629)) (node (lf 2040009) (lf 8781343810401557757964) (lf 2040009) (lf 2040009))) (node (node (lf 14161207443) (lf 119855827861515) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 8265096202707324796972) (lf 100617327796375) (lf 100617327796375)) (node (lf 14027432081) (lf 1103475378334548006) (lf 14027432081) (lf 14027432081)) (node (lf 2023603) (lf 7305658332095684329492) (lf 2023603) (lf 2023603))) (node (node (lf 2080595991) (lf 15033491552) (lf 2080595991) (lf 2080595991)) (node (lf 140200686117039) (lf 139653010145376) (lf 140200686117039) (lf 140200686117039)) (node (lf 1117015867118911640) (lf 675621309442588680) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 17249067257) (lf 8191210135125922136086) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1597579) (lf 3424567) (lf 8781559997477323096102) (lf 1597579)) (node (lf 32438613270563) (lf 109961363914776) (lf 32438613270563) (lf 32438613270563)) (node (lf 12027736542807803314182) (lf 9150539933640156676168) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15369789603) (lf 909834881834975240) (lf 15369789603) (lf 15369789603))) (node (node (lf 385035) (lf 3424613) (lf 385035) (lf 385035)) (node (lf 35737416622121) (lf 1116998268757737512) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510062301325) (lf 1103490769752735756) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826438291503) (lf 828759097855049740) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 30238650343447) (lf 1008889888475185176) (lf 30238650343447) (lf 30238650343447)) (node (lf 1116998273120780440) (lf 105565599039546) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1794259) (lf 1103489672657010736) (lf 1794259) (lf 1794259)) (node (lf 8523800631) (lf 909828289731313684) (lf 8523800631) (lf 8523800631))) (node (node (lf 794649) (lf 954863185889493046) (lf 794649) (lf 794649)) (node (lf 4362592305) (lf 8412580088802280210486) (lf 4362592305) (lf 4362592305)) (node (lf 999920078253867162) (lf 792716001010696200) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3318163) (lf 828753601236353050) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 3195205) (lf 891817192172601406) (lf 10000375941)) (node (lf 24741897609229) (lf 7379562404179991855128) (lf 24741897609229) (lf 24741897609229)) (node (lf 1477224663142154248) (lf 8486529206778466173004) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 15369543845) (lf 6124985642184786214924) (lf 15369543845) (lf 15369543845))) (node (node (lf 1695879) (lf 3473779) (lf 1695879) (lf 1695879)) (node (lf 1466419) (lf 1144030862041055272) (lf 1466419) (lf 1466419)) (node (lf 7449731143) (lf 1103496267847827476) (lf 7449731143) (lf 7449731143)) (node (lf 16040911023) (lf 6493929535256949604372) (lf 16040911023) (lf 16040911023))) (node (node (lf 1677910037) (lf 116553870016523) (lf 1677910037) (lf 1677910037)) (node (lf 105015911276715) (lf 126456722931776) (lf 105015911276715) (lf 105015911276715)) (node (lf 9003002017000365523092) (lf 1103512763341062206) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2040055) (lf 8191291198819703324692) (lf 2040055) (lf 2040055))) (node (node (lf 11476983971) (lf 981890281211904064) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 8412697182392592056374) (lf 4765294659) (lf 4765294659)) (node (lf 14832853205) (lf 999883785980035080) (lf 14832853205) (lf 14832853205)) (node (lf 3162383) (lf 828753601907441700) (lf 3162383) (lf 3162383)))) (node (node (node (lf 22541666230281) (lf 3457357) (lf 7453376422963449479230) (lf 22541666230281)) (node (lf 103915728511141) (lf 9150593950447406153752) (lf 103915728511141) (lf 103915728511141)) (node (lf 12175256455500821782538) (lf 9150621011627589025888) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16577781927) (lf 7231799293808627335180) (lf 16577781927) (lf 16577781927))) (node (node (lf 11879456909) (lf 3506557) (lf 11879456909) (lf 11879456909)) (node (lf 65424633159703) (lf 126455380754476) (lf 65424633159703) (lf 65424633159703)) (node (lf 53331750395977) (lf 1103489671180615706) (lf 53331750395977) (lf 53331750395977)) (node (lf 974947) (lf 7674539170375017906196) (lf 974947) (lf 974947))) (node (node (lf 837756402512576650) (lf 12214951990) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823350956091) (lf 136353133035596) (lf 69823350956091) (lf 69823350956091)) (node (lf 1108007568218308758) (lf 1103512764549021776) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 69826975227999) (lf 7674593214670058078230) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1026915284114751620) (lf 1026937272333533268) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 55530505150531) (lf 8265096210403906191418) (lf 55530505150531) (lf 55530505150531)) (node (lf 140202833862875) (lf 891803990382395400) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326235) (lf 1071957877390688292) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 548899) (lf 3309867) (lf 936849888703545382) (lf 548899)) (node (lf 1035927981061849222) (lf 864774695634141208) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377182341) (lf 9371954901322555981888) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025212113) (lf 107764488110088) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 112709673787525) (lf 3244383) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702699) (lf 17046683688) (lf 11879702699) (lf 11879702699)) (node (lf 100344237589254090412032012) (lf 134706147213320) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040681643) (lf 828752500785184780) (lf 16040681643) (lf 16040681643))) (node (node (lf 1220629) (lf 83565568262155) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 9371972904725949218860) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101206673) (lf 1103486373450989606) (lf 15101206673) (lf 15101206673)) (node (lf 1108019663920054450) (lf 8781397857995132813332) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 6375596055) (lf 15301640203) (lf 6375596055) (lf 6375596055)) (node (lf 140200551866551) (lf 136354877866086) (lf 140200551866551) (lf 140200551866551)) (node (lf 104576584825608357357961242) (lf 792714901499052040) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105593) (lf 8191237156723686408214) (lf 2105593) (lf 2105593)))) (node (node (node (lf 7158066364012550996100) (lf 3522875) (lf 7674737340853250474026) (lf 7158066364012550996100)) (node (lf 102816082665643) (lf 123155503644696) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893181639) (lf 9150566955237920948296) (lf 13893181639) (lf 13893181639)) (node (lf 1859779) (lf 909835981346619400) (lf 1859779) (lf 1859779))) (node (node (lf 647215) (lf 3359079) (lf 647215) (lf 647215)) (node (lf 91880723694654925561987088) (lf 981894675969933352) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 990906280989769868) (lf 1103512759985618956) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13503584176538181550126) (lf 882806691430170636) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10256632915856606773254) (lf 1143997877296545816) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1531963) (lf 119859250413626) (lf 1531963) (lf 1531963)) (node (lf 14698569875) (lf 1103503966308384816) (lf 14698569875) (lf 14698569875)) (node (lf 16712130743) (lf 7305793440084505690132) (lf 16712130743) (lf 16712130743))) (node (node (lf 6510092313) (lf 1026920779927552054) (lf 6510092313) (lf 6510092313)) (node (lf 106115691389105) (lf 8043681236124437119030) (lf 106115691389105) (lf 106115691389105)) (node (lf 1810525) (lf 891795194289242120) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 7305676349792728727578) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3227975) (lf 891820490707484740) (lf 13221666949)) (node (lf 59926672416781) (lf 7527172385566955733016) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490512069) (lf 8265123246295321624660) (lf 13490512069) (lf 13490512069)) (node (lf 61029808136231) (lf 7010429357724455305228) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7600842271574581133446) (lf 3424633) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959840787) (lf 1117015860944044072) (lf 3959840787) (lf 3959840787)) (node (lf 14966989007) (lf 1103473178237517846) (lf 14966989007) (lf 14966989007)) (node (lf 140203773452463) (lf 7453160227091591118868) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 101715094462613) (lf 126452897726504) (lf 101715094462613) (lf 101715094462613)) (node (lf 855787295844221098) (lf 116561655005256) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1827015) (lf 1103496271069052996) (lf 1827015) (lf 1827015)) (node (lf 1007675) (lf 7305604289999667413014) (lf 1007675) (lf 1007675))) (node (node (lf 15235113123) (lf 918844284206678088) (lf 15235113123) (lf 15235113123)) (node (lf 6644359235) (lf 9371954895824997842998) (lf 6644359235) (lf 6644359235)) (node (lf 14832804045) (lf 101166075904008) (lf 14832804045) (lf 14832804045)) (node (lf 3293455) (lf 6494019616045590200356) (lf 3293455) (lf 3293455)))) (node (node (node (lf 79791760533807327459983364) (lf 3244369) (lf 7674755370644922777670) (lf 79791760533807327459983364)) (node (lf 846773498580123812) (lf 837764092583575592) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 120410282221763) (lf 134700106678280) (lf 120410282221763) (lf 120410282221763)) (node (lf 135805726941383) (lf 8191029985643268849676) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1204243) (lf 3408255) (lf 1204243) (lf 1204243)) (node (lf 11437512780695877238806) (lf 7379562415175108132908) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12396644407632502292496) (lf 1103473179177041956) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1007699) (lf 6493992585651732906004) (lf 1007699) (lf 1007699))) (node (node (lf 8043618172539877081226) (lf 12886040640) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 69823216705567) (lf 125358553464916) (lf 69823216705567) (lf 69823216705567)) (node (lf 1745049) (lf 693631310173929480) (lf 1745049) (lf 1745049)) (node (lf 14093884496544902398014) (lf 7231916392896497319958) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1368103) (lf 1144030862913814612) (lf 1368103) (lf 1368103)) (node (lf 55531042054213) (lf 9371954898024021098554) (lf 55531042054213) (lf 55531042054213)) (node (lf 140202833862863) (lf 1071947978161569800) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244321) (lf 7305793448880598712356) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1204357) (lf 3522861) (lf 7305793449980110340134) (lf 1204357)) (node (lf 22542605918217) (lf 94568200896536) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 8043699260418551283784) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101305041) (lf 122058139484168) (lf 15101305041) (lf 15101305041))) (node (node (lf 918813498284261508) (lf 3342687) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11745452199) (lf 1035927976698888232) (lf 11745452199) (lf 11745452199)) (node (lf 114912724082885) (lf 1103464381473275916) (lf 114912724082885) (lf 114912724082885)) (node (lf 15973564586) (lf 8781388846397831544844) (lf 15973564586) (lf 15973564586))) (node (node (lf 83572884127876) (lf 10201686040) (lf 83572884127876) (lf 83572884127876)) (node (lf 9076626847213796245654) (lf 112162400469046) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5704933443) (lf 1103496269055787046) (lf 5704933443) (lf 5704933443)) (node (lf 2040053) (lf 7231916391796985692180) (lf 2040053) (lf 2040053))) (node (node (lf 14966579355) (lf 16643981319) (lf 14966579355) (lf 14966579355)) (node (lf 140200551833759) (lf 7527109351664846848054) (lf 140200551833759) (lf 140200551833759)) (node (lf 122610379350219) (lf 891794094777597960) (lf 122610379350219) (lf 122610379350219)) (node (lf 2105537) (lf 8191246163922941165590) (lf 2105537) (lf 2105537)))) (node (node (node (lf 2483101701) (lf 3309887) (lf 936849889374634032) (lf 2483101701)) (node (lf 12550774955) (lf 139648178307096) (lf 12550774955) (lf 12550774955)) (node (lf 8486430125394151096454) (lf 9150611991234194735176) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 59930162274341) (lf 936859778536783880) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1302673) (lf 3244399) (lf 1302673) (lf 1302673)) (node (lf 106114751783085) (lf 981896874993221672) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436465227) (lf 1103473178103300116) (lf 5436465227) (lf 5436465227)) (node (lf 1958095) (lf 999900281742016524) (lf 1958095) (lf 1958095))) (node (node (lf 100615985504407) (lf 100064618266664) (lf 100615985504407) (lf 100615985504407)) (node (lf 11585104751532957843482) (lf 136351925076026) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12544308438262509879316) (lf 134703463465030) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023655) (lf 8781532965983954173972) (lf 2023655) (lf 2023655))) (node (node (lf 2885984291) (lf 918836587625283642) (lf 2885984291) (lf 2885984291)) (node (lf 141300197695665) (lf 9150485880549023481910) (lf 141300197695665) (lf 141300197695665)) (node (lf 761947) (lf 1071939182068416520) (lf 761947) (lf 761947)) (node (lf 3227913) (lf 855785094605422618) (lf 3227913) (lf 3227913)))) (node (node (node (lf 73735) (lf 3457353) (lf 1071964475802632260) (lf 73735)) (node (lf 11068532857727317475340) (lf 8412616101106624823320) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027399365) (lf 9150593983432754987092) (lf 14027399365) (lf 14027399365)) (node (lf 13208400238163494748198) (lf 7674512144379207122956) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 3288473613) (lf 3539321) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 102266124582956) (lf 12550824099) (lf 12550824099)) (node (lf 16040714443) (lf 1103490770423824406) (lf 16040714443) (lf 16040714443)) (node (lf 17248936145) (lf 6051225691885624573972) (lf 17248936145) (lf 17248936145))) (node (node (lf 101165338640532) (lf 11543085067) (lf 101165338640532) (lf 101165338640532)) (node (lf 855786745484361882) (lf 126457259802696) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1630359) (lf 1103492972668338246) (lf 1630359) (lf 1630359)) (node (lf 2105589) (lf 7231862349700968775702) (lf 2105589) (lf 2105589))) (node (node (lf 24741763391493) (lf 954875280517398604) (lf 24741763391493) (lf 24741763391493)) (node (lf 15235326147) (lf 7379562422871689527354) (lf 15235326147) (lf 15235326147)) (node (lf 69825498701903) (lf 909817289648668680) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227927) (lf 7231916400593078714404) (lf 3227927) (lf 3227927)))) (node (node (node (lf 106507) (lf 3375445) (lf 8191291228506517274698) (lf 106507)) (node (lf 846773498580074636) (lf 1116987273641295912) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698504387) (lf 134701180551176) (lf 14698504387) (lf 14698504387)) (node (lf 9076870067985174806694) (lf 6272586616372495335436) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3422740499) (lf 83571943604235) (lf 3422740499) (lf 3422740499)) (node (lf 101717107957911) (lf 8265006130714777223212) (lf 101717107957911) (lf 101717107957911)) (node (lf 14027448525) (lf 1103486373316771876) (lf 14027448525) (lf 14027448525)) (node (lf 679987) (lf 7305649324896429572116) (lf 679987) (lf 679987))) (node (node (lf 172045) (lf 13691347020) (lf 172045) (lf 172045)) (node (lf 96114251522628260181950494) (lf 123159932829786) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 2040009) (lf 792710503452475400) (lf 2040009) (lf 2040009)) (node (lf 140204310388959) (lf 855785094336987158) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 56628540153895) (lf 1035947770123173978) (lf 56628540153895) (lf 56628540153895)) (node (lf 97926681079912863791333380) (lf 8265042170506912530496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967070879) (lf 891806189405683720) (lf 14967070879) (lf 14967070879)) (node (lf 3162407) (lf 8191246171619522560036) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p41681 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35a8f0c0f309ae035a3ffc7ff0125215e04187aa8fa702e43e988d110ae46ca8dac8530f751f3e05c91b50f9d1ebe02f80850f5e46da8efc7e710a9477607e818f0f55432602f90c8a1fb015c87e47d1817221943e851dba2e206e28ecc3d308e144be89780b8a2130a2c88451d781e6474a8eac85510cb238c43251d381160a5c06b51d180be02e43e788e10f7601e400381f4a39f0b2406b51cd8ae2106a8e5c0690532035a8e4c44909e547160c880812389471e1759110a38b03f48e1c2eb0f5544ee05c87d311a2215c89d51c18cae1f5a8dfc03b01251f5e05c87d7237b227446186b6a377453440a50c9844243228dbc4bf00be0f4c8db51b980be46de223842ca193432488451ada35a02e28dac8e110e613d28d9c05f088e10c28d8c50f01ad46be078827ea35b1f4c8a680788fb31f6405c51ab8ee217a21bfc77106fd04ce02f81530265429e30790a6a353453443b51a78f9e02e28d2c68103d9468e12382b883eb07d410450c9a1920af2465c751065d201e47488cb0e011f363e6880695330dbc54c51a180aa467e0ae811ea33b017c10f803f00e9466e8a68824a333054c0718221050a44428cbc3af0579465630784f8a223017c89b889d100e081c0098007222144de02f87c30fc644da897d12f0419464e02f8153026920f6460883ca323091c166518f8fbe1fa288dc0190172446c3d34817913a205a428c8d110a146360e4827aa317040c8a8485d908621723ffc7ff01714626028826b230f07240f551858fa202e2853c0b909f2429c3e7518381de0b328c0c2c704f545fe8a687caa2fb03f40984231867208c287fc06921fd45ee14d83a6a2f3020c118480d901a45928bbd16711b5459638c9164901b203446d517586de0ec2406c8c7101a08928b9c8f7106b23a441a51718fbe1fda8b7c055038e0b1c0f5516d80aa047a3e6c89d0f9945ae07782710599444e04380ef04e2444a8b4c29904251d263a4875d11aa23a44735167918e20328acc08922b11d2e38c874a8f6b1ed444350ff853243fa8b2c7270e912236474888ca2c71f7c40a48d791b2235a8b0c7d70171457e38c87270e971d2c28e85bb11aa14fc440c8e91101457628586eaa2b706741d55159820a05d28abc2d106ea0cf2479c8f511e643828aac4d901ad454e2728608a2a3019c0d083030295453e11988138172446c409481191c22042401c8d11005453646887bea28f018c1109146a297018409947ab80c21eaa419c8f51065452606983aaa28f00f403a47c991c61f2284ed10705711ee6380875d213a23223bbc7b90eed451638c87b921c144f64718812a25f44bc401512980c644f23ffc7cf11c21f1a3d8c0df04a60ae23d7c85d01721ec43ec47a58ffe201c3d287af0f76216c89451438fa602e2894d12900f145064688856a27f201c44e885aa27b0704104513b8cae44e61e98432a26f01d40028130a26b1f244718822a267023426980d6a26344c405c512da25a02e23efc8d10fbd44c63ef912f91a21f4a896c7d5217a04c23d5c0b90fa61eac3ef8136a25702e43eb82bb10531ebc4145129801210b23edc8e10fb5445e0309116a24f018401f80e302a6449603a9105817244143dd47eb91821faa886d10d0ffd448e0c78130a24323843ff47e791c61f9a429c8e110a5447e05c87d30f56215c215511d81721f9c88dc8e30fa1446605f82cca22f03f488ac0b90fa61eac3ef8132a227014404e47e18fc223044025111826201d4887c7db221b23843dd510b8f5e201a0fac80701721ebc3eb41ed83da00840fa4173811205ca884c1c1040d441e05c8821220b23843e75103817e03041d5510180d20a9487fc1c7042543f62a68124a1f71c9c87a8774a1f3008c01a81eaa11f1dd43dcc8f30f722396472875c82ef02240bb43a58e4e423a1d1c3a501a20e8a418c7910d861e1a3dbc7b7106143de0e881d30e2d1ed63da88dca1eb23cc3dc88d30e8d43ce0a1831ea1e31ca43a350e18e4e43a2424d0e110651ece46b87b310920ec2877c2ad076143b68588036a1d71cbc3bb4845908a20ae47a882aa1d31d4c3bb50e78a1e1baa441c8d9110543963998786a1c721fc445c8f51115438647a88d2a1bf165c466c701111e236446650dd85960b0c06b50db8542091286cc5d108f612ca86bc61321ab235c46c88a4a1a71cbc1b882f2a1a3007c019841a8397072c0e4835ca19f07241348244a19b0e1c1ac50cb8ad2158c08a50a587c24292864c7ff11c22082863c36306b920e64708838a18b1e54861c3650ed54306035873f087d42fe42c90bd91821f8285dc06b09b642e621f86650cda1c5a85bc0c9019e00da85ac71b0c9242ce3ae88af11b223aa858c1cb039a1c5a857c4e501ad42b62ea84b6a15712fc27b489591c22252854c5d50975429e4708872a14b023426d84808c3b187430b876aa14302341ed90a0a1471354035845307b210fa850c49f09a6120284fc75d0762239c4748846a13b23d4472509b839e091284cc7190e92190c46a88ad91d222b284bc25b103b1d7440e88c711d942562ea876a8b3b1d542f0859d09961dca849c67b210542462dc8596a11f1d243ba908d91a6422e47a88f2a113044c0b8474d8e321d32843c7190e561d2a296c52b0a5a00da842c75705a20dac19d5083839e0a7c10d508183fe08923a3c7190e8d) (ReplayFast.packedGroup 6 0x4ade2e885b28e03197445d8700a56b014c04f52b3885a46d403c52b180c223ac85f8136a55f0a1c1d78378a55b1c840f852ab8c621a6a954c287075e458441f8378808f037c24580470ffd4a9e0208445085a4a968da8076a547038c06e8d86a54300940b8529f8bf614bc2d6529d8336042c0b7529b8e761e1a94cc19505d604c28e4c0e504420a2c0e091c8a52f193c231841ca52b14bc2e685eb0b594a4e07080470922024a904c16f02e6044c2d6507f807e01e283cc639241141de83c84c3099a41da83cd07f098241e233bc6730cee1c5a948c2730ed54a3e39e8784a51b0f941f18716a5172174215481381060a3419c8812a51344f411a52878baa12ca942d10d041145f6175917d0fc2081a941c4d5087d4a0628e8594a4ff091c0f6527d837a46748868206a4f71e7c1e2527988ae10fa93bc4c3115149d603381a101ad49ce39081eca4e30ef43b5526f8e761e4c2f98788a4db1b943b54845908a0ec2935c6d10f0949a6139809ca4cf1af434f522d851607040418063228645844018817245949962dc87faa4c713143e746e98dd21daa930c0d50a31497e3ca8786a4bb06941d0525b8bae1daa92cc7510b1d495e1d482d906b949561c280d6a4a70a6c0d291e0a15f06948575251879e10aa927c6bf01ad493602c841aa4170684033920aa49746fc20f5249862a0c3438b50af855242ba923c62b0d4149163f0820ca487193438b5241806a07c291fd0bd003148f626a8518a4771b8c3b5523984ea1daa91bc0f1095e027a8f1d1e30f7548d6172832ca46722a43ec87bb10ba01e4004842aa2e345c48a55223a4460e82918c02703d548be12380a0a45b081c11a82e524570cdc1d051c9849600ec8e45229a16207ca913d14d00f1489627183d9087d46ae0c791aaa4470aa43c252218e761e1290fc103029548760c780fd2295486e0f581cd0d4148661ec8457083d485e85e914aa42b1e0c15483a8a42742cc32352118c9e107a8f9c337075a0e828f1c7db026547661ec841ea39308cc8dd8074a38b1f7c8a551bf87be0f7438b512380ea443c89151b98f261cec2f98784a3571eec3ed914aa34f201485e8136a333054c891519781e202728cac7430645455e3a1831aa28b1f7c09b431986321c3c190513fa27e10b289cc0fd026d44be0c991168fff01fc3ff41f580c607d2893c063225d1dde3a98776a17301ac85c47af898e1eba864c28521911e9603287a4a1f7062489350bb87c242ea118c083046143ae07391c8a123130c8ca48f5850e465a478c08523b123be26891aa91db0a448e248eb899244e2474c75322890e963a983a491c706248f948e180d6478a099c189026523660c4919891a313048dc48cf80fe46fa463c75722ad23163a990fa91871d4c875407980be01e203ac05f00e901de02f807680f7017c03d45998eaa16622cac7550b29191638d86448c8f1c6c323420780c6081a049c07f012508ce041823282cf02040b3442f80ca10ba216c065085911b6042846c88570194215443380ca10ca218c0650861082e031820a841f018c107420980c60822106c063041904de0308136826b018409a413180c204c2235c08508d511be042846e8a871c742a145418e3a150229fc71d0a7d08d6041823488e3021423847738ea61dca19dc7570675166e3aa859a8b2f1d542cb48c18eaa42421a0c75706810cfe3ab833e867b1d5c19e453d8e3a14f23bac7530ee91de63a987788c931c6c32446418e361902321c71b0c8522e646c88b8905f236441748af91b222ba45ec8e9119d21b6474886c903723a440d47f191d21fc23d4c8d10f5122a647091a68f4723843d1486391c222f2426c8e110c5212e426884a906f213441b481f909a207a407c84d101d1fce42687f2914f22a4453489191522242443c8a9110d21c6454887090c322a443048bb918e22ea437c8c710dd217e463885e9163231c45847ad91ea1eb20e2c8f5038922de47a88b69087210c462489f9086227a43ec84310f9227644e88c29133230444c47f991821fe23d3c8e30f4d213e471884e8ffb238c3fe475d91e21d72473c8ef0eb9233e473875c919323b43ae47fb91d61d72380c8cf0e011eb64648700838b1fec0e240198f5a00623d4c7a900311e9e3d380188f471e8c00c520f867206441468378a213018c884512381fa0184891516980d245a286dc08b21b5433e04590ce8903023424040a5810e0292050c0870141424e0349092842701a4109421b80d2086a10bc069042d08560348214843301a410c42458116091284dc08b213510fe035843e8297019c0a5409f810e027a04ec0870139028e04380a28ca31c84328454f8e46153a844c089211105c6044817082df02240b74175811205d28c5c1572315420e0349082a41b1e4c3b5520b85524552904c637006d1efe3df88d1104a0af2903c221232d451e0729146a40b0d9413b5203850e03a41d782b6a403087415c517d8322018c175917ca3ff21cc27b51fd8c1247ee29785b2a3f31af48fbc7910f1520fe44e883e87931d843b483c287830f243b183c090d7210c43551f589b212da8f9c0f9029e04c28f8c033084147be044819f23c147b60e391eb854e47a6034866b04291f560e381f0827704ec08a40b981721f5446088990bc9204e4098234a3cf135c37551e58faa02e28f1c0f309aa)) (q (ReplayFast.packedGroup 6 0xb4439587570e3225cc0468087003a022c01692470d4218940f787b9012224f474b47b993d2277c3dc851d13c1278e2db82d10e561c643ab808d011627b44f185d113f6147492386a1140a189435387b893c725cc4f1809113da0234043802f003a022c9238a0508420fe475b4a11910e14f24dbc5c512c21c643ab808d01164e5c9ce872b0e8e235446988bd21161a9c9c0869f142226dc9cfc6ab0ee94e762e2871926d64e6e45e939991aa1d329cbc08d0116491a9cacee702f639529c9c5cd26e53efe8b881b892e725cc7df4505897212dc282841ea6eb1cac9b0c7190e913efe65d896093ab021c00e808b005a07c413e49bd937a4d8419c89d499770d947df4973997625ca7d9c4cb0fad3e9e44e91609dc705ec72643a58e320dd41d249b7936e0dd45084cbb811a022c7718cba93ab021c04489d526c132ee65d87690ec2031c06283c71d274e041d54e818e421daa65dce810f3e32ea740c087011602241de8e931f4e3ecc0438089049e09247404fa7876605949ba939313793a4e1d983bd048e007401681eb1f4e0594749937527270ce49b05375a6ea4e469c4898a927b24f40f08998a71f0234043850b096d4dce04680890bde16c24dec9bd02f626f4043808b02f23942749c087011605ec7494cbb811a02243b5870726e616cc4c5808701120594650817f197527a6046808b0d4e27a29c6c51d0a7d4e2604680890b9e4e229c5d2951361261e48f811b130d3b26764817b1c913ece73f82531f653e9e043808b011239ec7d3824b1f514e2629485b293ab27541758ec902fe39929c3c03b00e94e163ca878892df25bc01580c5270a052a331c6630e2d4e162c189a293ab021c0448ee102fe39f24e7d2ad04f926ae46488b10c8125be4e7896f06d2023404589ab13aa3b8e36e869e93ab1da43b083c6937b021c04580891cfe05fc77149ab92e625bc9c089d5137a0dbc4d549d586d60dd44ea537f94020dd44d853798c521c5a9afc27d2303007401681f09f7f021c045918093d3491c4f4496f818a031c4b989cf1f7e4de41d5937f12de4e142db812b0e321d5c45e875d105a20dc19e816526be26c29c2c08d011214bc2fe85b4a7071d5c45e537f939e25cc7df937f02560b449bb5381811a022c933537f8ed2021c045936b2302258a9bcc02b018a052c9b087690ec2055c1e2535f8e560bd27dfc0c5018e0e84015814b010e4d840ab935f01123efa9b0c08701123a169b08e84939f25cc01580c5029605640ad9379139d25be168896e939f00ac062814b0ac205642ad936f12e604ac4d889cf0f3e0b449bb836906ea1e2450053778e564dda4e7c97313621cac168812b018e031404383a1139e0dac17a9361067a4df641a882ca6f71edc17a537982ca021c0448e8302fe3b9a9bbc2f50e8e1ede3db88dea6eb00ac00e8126a6d7023404586a726d523a62ed837511d14dce015801d0e46049a9b8c5dd0b2d4dbe046808923f54db601d807722fe233a9b5d247136d3a360bf81791d194da61b282c707954d9e981853ca6cb1da41e553638d7a1baa774c7190e8e235445688bd0dea190a742cee902fe3a129b0c17902f6395a9afc17b1d694d7614f81cf04294d6e8878130959b0a649aa4ab5959a2af41fa8ab4a6b307540eb8716a6af020c1419160a6ab071c10a5353898e0f4c21991d508e11e8e03181bd0f4549e61ec9278a6a3132c1e9934f8cae10ca9a6c65708614d2e04284c911514d2614881992285078e10f81bd03c54d1e07280e71fc50286077826701414d160ce835302dd4d0e3968774a6830a5c13189e583920912479c8f311a5276e99a80d701120d724ebc9db13ae0fdc4f249db87f20fcc4ed533f890e121472c52a5a54a10aa17cc4e30f090bc617886f305f13c5e14282891e2d19ce2ab83e50f0a19cc21f533d80aa049299dc29b07414ce607384bf22294cde804902701ca132c88a533581160a8406b533381f203f4725511580c244528ddd1bb22f14cc60e09178a65f016432781f0a65b016401b532b8f261e12994c6330e821c5a993c2c506ca026413d5325850606fc12482328847136c21153239db6155c76a532183124c7e8988134a63b06741a982a107414c6e1a990da914b17044528612a63315c42bc841aa62f0e0416c8356a62b0dd4843908d21d14c4e3138642a623229c47d530f910623e2986c5d30ed504a6082816e824704a400f8122a6170a8c867442387c210fa20cc4190046108a984c7970ed54c1e07880a0a60b014c25383db08354c0e44388e6a6032204456864125ff1bec29e52fd8b8e0fe424d52fb8a52153a97cc36f067d4bbe2e887270c5611ec2d692ef0d354bde208854ea5eb050c979c7430add4bc63a1831ca5df1aac2ed8772a5db104432852eb88f64a52974c74302860c72973c23f218d4b96315869aa5c70da41ac52e18ba211ec2d650d5a1aa1d1a96fc5dd0b314b7644388dd0e8d4b6e15083a6a5b323543a348a59146229444088d70a7e1bc43a352d787da190296ac62f0c5a00da969c6f30e8d4b4629485aca59f14bc2d751cf8582473a966c3630ed54afe2dd92bea5971b2406b52c9847e1a72963c23f06ad4b1635e8786a587235c3a352c189ae145c06b52bf8a3a166a8adc2a106a6456a95ec06310b645048859143001e082295dc085099622a295cc01f03d5) (q (ReplayFast.packedGroup 6 0xecc1d3834702f2373a1a1c3210b1e00a400d841f0c961c8420d80cf019a032c03380250aa2156430487170ba21dac98f8343074e0ecc093815ea63f163c0a693e100d2019c02e8de91b624f5470a93d1032a0bac98f53e1819e032c30485510052006c20d93e105b211ec065802502de4ada9f0c025004e0b8c1b0832ca7bb033406583b30751241602e82eb0522241499053d78a9215349eb844727ba0c842bb83349bc701a46fa8de3043a38429efc2eb22594f76391876b019602f4012801b138e0d9404e816f27b74f646b9817b1b214f660bf81791aed4f5e22184471c2e153427684f1276e01a46f493d100ce36c46cc80f903124f4a9eac07f010a242c6c084a71c354f4e88a857711fd4f4614982851c421b7470253cfa7863862959c017000e4aca9e6c11702bd0c863a8857506414f162418420924f010403b83ff109e1ef2128c6a704a10c869e28583279a0c842bf806b0052006c493844708921a2420f9056a78b15fc4bc93cd0052006c2c1892b0d12107c9e28930a79b009400d814d0ea215d409293b6a79301ac9e493cb888e112479b53c980d64f1e6cf84431b394ede03393b6a78b0fdc70b412d825e04b488d53c3888e112482b53c18f76214c21553bfa33a1eec10288a8a54f0f3c95353bd80d601a46f78fd30446402a7eac0691be63f54806c22320194eee8cd82b8a773088449c432180ce0c840a685750ea224849dbd1a71b32019c9dac14f1b61469e0a981551da1250e8d3820e9243009400d81248e9f019c6de82eb1c550c862bf93b50e9e1d444a1806900ce00a400d85830aea24bc49b892712561cb42e086131142422c87483690642248434489151262107c0ff83f720214ed62c1868312654ece45385c50c254ec607c9114a75f054c0aa8ed892871d444a153ad84c60b324c1c361078d25264c1891c928715fc2ba8942928f01ac0338f8302a638624a1c58300d601a4014801b004e1a2420f81f11286418480b8e1d20b63fb4222821f1291250e00d80270e661a240f886830f1e1c7c36d86e721ca1e142a885fd12860e344a389512756375c10e8e0492a301a46f4900704463f3a4a1c6e70036009c0f88025275e0e1c17187170c4a4eb44a6895112ae24fc4a1871d0a3a1cc44e453af8dce006c01381f1128e4eb60348067275a4eac7b4815312394eb6012801b024a019c6d88d99029e24724a3c94712294eae110821f1fb54ea60fa93a7802e10ca9d2c2211229251e4a981b7128d4e8e0338f8502a638729d0c06b1c32088481e539d8036009c0f85391819e00a4250938f8b4a12024e7c767139d4e2e3e08859088e10ac0048076a55f062c9575389a21e04d29c2c28525794dfe14281f48f4b1e94104537385b20d8c1ac536b837a4c5e1498208a44f489c43b50b7a16e10fa985c4e3087d4a1631886a2a43719c49aa51f18f2249aa89cc4a721bf0f6c2404feb8e7a1e1a7dac28901be450a7d9d0f7042521a623686b3113a21a27d3c59302cd0dfe0cc829506fd3d760c791389d2f01840cb91609d2714c41f487169ccb16a48524a058516083a1bdc76d0f0638a41d7837a9403065409b49fb8ba211cc94f42b380ca195c04281c1056608244f9c9f310110ace15989f7846620644f9c8430d650ace15989ed9f4e1aca4f5c41700aa19424f4c361262d278e51c811b16ed260e08d898293c301a410a802d01ad277e46a88ad0c8127262df875505a2059486f49c786c21daa4e0c6c30e721e124dec52713771d0c38b49ad8d4a26b24dbc7a1218526ce0a187430b0226ba4d8c73d071a4e124d7c52f0b5a108c2b749ad87ea19024d4c3f7260114ee37d853b0c8d25ce315924726161a6a4b7c47b0971259631582390d39258e3548091127b2324437849c8b2b16e42ee85949247007c8f842618d4e07841588260920f014c0524903a0be38842229064906337a4808844520251ee665d811c845f4a1403c411d92e604744b289a912de031c043801d005a084c4a2822f03f607fc4e48681138e07bc0f08dd71d2e036c7ae80891f5602347f589c9120e26a406380c500fa0bac7f283ab031e1db43618fb31fdd08be4b2808d010e0074045802d20063a8c80a824b049e401c7e786e703de193c25a9017202212144e0411d823a08bc4d145058e7220c2128c1e10c9108be2ba8251045e25bc06380c5005600742c181211d2626f2234c4691cea12147374469890e122c7ca4251818e00b4109422f823a26ec11789b30b0606bc491422f92e608bc0b2850512c508be046938a823b25cc4b7808d12c226dc12889b30f724e2c4d785c926d6240c38c8757010e01f4045808902ca1d7447287f311164afc47489ad012211a473f8e65030608bc08e8119247e238a474c5d5271d1ee69c489b102ca14160468087003a022c0448fb51d06093c90d8faa84a325bc4b989610a0a4e4438c80c7010e022c01680890b7e059416887571f6a3a0c7a982510eba20dc19e82eb04263eba282c9b7132625844b9893d011a021c04580890f72491c28289f313be1a9c04885cb1d0605944f593730b6223a44fb47b992c225cc49e85c90a0a0b4439587190eae0234043808b01121a7c35086ab0e2218942d987b90d52024474186bd11ca05949bf8a0121161dd2282c08d0116491c043802f003a141249ec961136e278c2ea85cd0b6e) (ReplayFast.packedGroup 6 0x12403581fb1c32019c7c18151022e24526d9c64f273927d60bf89b982f23a221a1c7db026107ee1a1844900921104190806b00ce07ec4dc820102a63e424dcc1fb06860124033861182aa054c99141fb8686112402484ed09de13c4220806b00d2019c014801b004e184448a857703f6107c9e48f91203e03e409987dd217a1f243e0919d228e3fdc82289b903dd07ee4fa84410052006c0fd841a93eb1124035806900ce006c01393c91f22407c07c81330fba42f43e487c1233a451c7fb904503d626e61238271119e3b0a0fdc4410e420c8406680bd00d601a4033864b0c9e07ec7b6902d1e1e15642a8803d01f21c5c09987dd217a1f243e08075277a26e419282cd048e1b944678ea709624a424dcc025004e0b8c035806902f20cb47d883bf138e24c62e8893e83f7193c325872100d6019c012802703f64c8c7cf8f610ab2154410f919d0e2e1eec4988f8b05f60b8c1a881791ead24c602e818b0522240445441fb8e4218ec035805d031224c412381fb233a3ffc77f85590aa203e48a3871702663f843ee87c9119e26e474d8ff1260a1d3c0428ffa93730bec1db832c83f701ac02e87bb0f7a1f6c3fe914b026a0034002801301f222a477f81fb03c924c606680bd00d624c43dd919d1dfe451c7f082cd064a0edc4828ff0926301ac02e80270fb6452c09a800d01f203f417588a91dda3cd4145931b1e352456224804909de1104190893512521d3446a88db11a622b445d908b122a24c42c789338a4e175c97b4915922a24cc4dc86ab0d8624dc4e8c7270ee5245639486270cbe191410f8914937301ac034873f0c6219fa492c47b0d3518461a18449009213b427784f10642057449a89290e9a23544698881211623fc08b84e9019a02f4035806900ce0174308854312561c8c2eb854d20e63e4425d901f0e9e41ac87089370f221e0c3b586eb0766243e13982cc8e9f0bac1489320868701240358e3b0e9e13b42788343029a05746cf806b00ce36dc0c480f900d237bc06680cb222a0a4c1458291050a38f46ff8e251c161e0c1db83a706a61f460bc8dc88e9f01ac04280811c6e37242d4893e8687012403580671b6e062419084410b1e01a46f784ed09e223346cf80f9029e4f4c14982851c7a1b74705420182ba15342c7404989e213bc276844700921e7c36c86e508821d843c88343121e1f443a782008fa31644034806700ba37d46d68df71bce16a41448df1010a0f4c235886b03121f623a7c52f0b22019c3a785a90fa236fc4fa8db88e9f0334065806b00ce391c2b786570e861cfc1d4874f13711f462c88029003624942bb841f0d0206243e88657036a27423e8c05d1c263904142808507a61f4423549258642163c2a6892493eb0f4c9a891d508d524964fa81b5124927fe1b790e093eb053c6d38da1139b0a4c32b886987a621a2100c443088e13b427784f109d20c8470b8e33040216a42bb84b3125206dc4e6490f888213c42768447088601243b0879f0f221b641a180cf019601a403392cf23fa243c6f68db51c6a371c1498db2921f019c487854d13ea27fc1498dbd1b1e373e0bc8da89b7b36cc6c8818901f2053c9e94db38102063c0d7911693ff37440bc8da693eb01a46e181791b29243e014801b08f6106a1a1c0cf019601a4033805d0c1237d46de8e470526195c1a18dcf0102063c4f64343819e032c30480691bea391c32b806b00ce0d0c3a7890f0ade1d0c39f89b8921f01ac03480670e1a1c4438a867f064626e21a1c025019605dc066806b00ce0d4c1d487430ade1c4434e40498886111c27684ef09e20c8406780cb004a012470b8e330402243c30483430eda019c6da80691bda0174040818f11da388c3c18e3505264702487c025003614a42e7919f0a9d2336012801b023d08062218067088e36d4220858f029a05749e4818901f2452c3ee8865040216440bc8dc70b5238bc1e9846a8403019c6da818900d237b406780cb004a1824100834382e2371a100c08111da445c71182930f0638d2024c44709da13bc2788441064201a403393d70b1e05341a180491bd2387c6d893d527a217f449f8dc5015f063c88b4049a7ae110419084f109de13b422383430e76163c0a680290036107c32786810c961c84034806702ba378c2a885fd0e2e0b3c49f80491b2a363c6c888cd031223b488b8d9b05261e0c6d34049859e00a400d8441083e193c340844709da13c403480670c2202bc6d68dab119a01240de890f1b5203ec1008293050a36fc36e8dae927f032c950490f8196019c0128187031636a46d9835102ed080602e91850fb21e9c42e8427121d02be220806900ba03e40c4914b0fca1f7c42e890f084e08046e980af228601fc0428d7b260a37c2057c049031203e48a590bd019601a402e8025015e00640df8de502f2370c1aa8176840303e48a590bd059e23341009114921f27d450984330e9a0f4c469888b250227fa100c29100ba109c10281fd0402006449f804905f63762466c0850102244c486890f257e195432c871d0eaa14744664de380d2019c02e87851bea36f46d286dd031203e47088de322960a14480913086870c842c7814d0052006c20f8721083601ac03480670686387c6fa8dbd02ba36949f0876b263e38ac482874306461c542b753e1819600942e884b102e24f6298fc0cd0196)))) (q (q (ReplayFast.packedGroup 6 0x275c4ee83f513dd3b5e2dd938c849f057472340b1816236fc1274e478ae2248263cc54d18f136fe2b881fa98f305744904a078a9a21860ae812085df087c7f640b18162263a127c24f05de01ac6cf80b118f202c4177806b10c23d0c127857700d6367c9e480691e1e11046de8a071dfd093e177806b1b3e21847a1844901ce4f246648f4500ce3b540348f0f0162110405e80290036185430d818902a636fc2c38dbd083e3bfc3b5863b007e06f410f919d0f7a1f043fe87f903ca06e412383ad06ce027472d817b049e3bb41a68f1a9b7f01ac6cf80671daa3d140a98f2d0ea224d42b8892b0be617ac49b892d22ca16ec6d2c8d51102150a430c06b05de3d1430c88609b3701ac63aceed02f6396a430c0b105de01ac6cf80691e1e1b9c6498f2085df0bbc22280b10882218463a88690f99324e110895298eb11142238c751e7531e6497807312a531d663a8db31e0131d60348f13140f087c4a9486188820bbc222844700d2019c02e8029003615c44308f4f1e2a3b6c79e857d263236f40a9849f1e06038c8ce88ff252a3d2c01f81bd0f7a24fc1e98ef101fa1e9a430c57100d2019c2f586191db23c4c79d8dbd1e0224fc77780e3275e03f4331d1e323390bbe177857b06410bbe0588da505de15f45048911029a31e40348d9500ce363c63a8c7708820334065805d0052006c45286631b464f242608577083e15442ac864b0e2e0624075874f2642445c1748d9b05ca36446d3878306a20eaa331c14d191d0bbe0348d9500ce363c63b8d990aa2156417785f30bd6185430c861b1b46062407584c1114a24fc3b58d91010203f447687ab1b360b949ee42ef98f201a46ca80671b1e31d4220805d122228244308da32792130433180eb05d2369c17786530dba365c0348d9512a61a4410e864f1b250bbe48882ef140d198e03381891b1d0bbe4528c7900d236540338d8f18ea31dc02e82e905de369c1678662914b01a46ca8293050a369c36e8d9685df450c8a08433002a0f5c1ea87ab05de2292174c6570526450c8a08433002a0f5c1ea87ab05de0ba4452c7470f5a234a058c60b0092229419080b11b4621840a68da3191f019c6c7818900d236540358d9f00ba1b9c36d8d971b4e3c5c07484cf0cae27342198011002a44524e6c859228242f48a1800d2295218622080cf017a14640348d9500ce363c0358d9f00ba163c2eb85270a9e127c25681891b4235cc04284c701ba1b9c36d8d971b4e3c5c89d40b18c16229403580b11c7a3862058c8cd0642012445280b100d2057470e8de91bae1b6c7108657139a1a049ce46598e9a24d2058c8a501621b6c3738e3d0cab01a40338de91b62388470281bd0312133c32b821d01d224049bf42018e9a1144080c86111b902c60248e431c3a3244220832104020574718858f079e01342a581010162383c1bdc6e50ed60ef419a40b180ce36ec0c480691be606f46478c93043a03a405880fe820306bc47f40ff850a01748c2916126fe1e9c88586590caa03fc08082070f5a04b44698747126902c60348df3050a019c6dd8189019e032c02e80250162133c21484c71c8a082471f8801100a1e9c41e80fd1b9a16a43048177066e0dea452c8a51b7e38f60ae88cc9c6f189c3204e1f8522471a6ecc79f138d27366ec8a12914b012445289cc9c23128c72d49cd80d201ac7878f430dce4ee479048a58092110422288690f9a3cec45289cd1c224e747804e1180d23c4c10f83211bb2256a4e6c0691e260c84208864f1e02087c4a5c95b12961d342e190d6914b110422288690f9a3cec0348f13064236f4780821f114921a6014801b0e461c8420f8cc68f9b033c05e851909061b9c36d80690036009c4e68f0d1e7e3c7c26787cd10d23ce425084a3247639641b1807f1c6e094c0f58efc90d301a478686570526133c06780bd0a32120c43447cd80d23c3479f86570526133c24187cd10d23ce23e6c0691e1a1b9c78f822101ca3cfc1498483019a009c2518e5900fe38f41228f19049644a43e688ce939b120c373849f095a12ac91d8e11139a387a71ec0cb004a091c0b78e371ca605ec7724e3780ce01740728221050a427415c88230f92233c715c1891c91387e034806700ba3c247668f111c9e039478b84c70076387c12381890ffd387e0668027048a1a7a708c06900ce01744e68f091d9a3c4472780e303123c5c263803b0ffe05ec1258ee1069a3c1a4e6c06700ba273476e8f271e9a398c0728221050a054c0c48085098e37d601d9124939b019c02e84cf139a4a8c76b8f231cba054c0c4822100fe00ec03a914d1f6936fe0248441019e02f403580691b7e3cc47968f0b0a3211142418f2b093e1b6c7978f33139b131c4e64dbf88820c840338dbf029a251c222858f0a9a378e0a98f809b7f01241908dbf126a37663a693b311b9374e0358069088a0104809903d0526038c03a87c3105206d415e4dd1a0c23726222905a9b7f15dc0fd4dbd8052006c9084951a7562542452c95b114a25326dcd385002210ca48ac06b00d2404c37393a083f7009400d812680931104190806b00d2019c01480250036009c278804903f634fc70c90131f06418c9e189151e5a15342c7841f029a15642a8864b0c9e062438b8fe9233a1eec3ed8133026a03f417282eb1f860b8c1a8904e922b07ec033811702be) (q (ReplayFast.packedGroup 6 0x3a41428869025a38f46ce412d8196017401283cf120a0d8c6df816f1b2635cc6c881bd009a01fc8ee812d222d241648c85710ca2259c1fb896890d336fc6c982531ae50ba60fd80691bd2093c6ca41fb80d601a40fd82e9202638f478742e983f602c4035886905d206344828dbf1e592416310861f00d6019c71e8cc91daa1dac482891519920efc1d98f210f9a3cd248ac06b017a006c04e8e5b00ce3b540a9895b01c61b9c1b38f210442471c0bd8f35068e3bb2482c06b00ce3b540a9895b1992038c06680cb136e0d8c3738f21044223648e382e507423cd2174c86908820ba402081fb016201ac02e80e3031a241448a89470db61b9c03a90651ba61eec2688293122222a2482c18d01c6033c05e851900d6019c02e8e3d1daa054c4ad86db0dce3d1c79084d1044201d43dd934b11523d0403f8e1090d30ba422481fb00d6418471e8f428f9b0bac46c46558e7e15ba2a3c25301250ba6035806d03f6415c71e8f368407236c3a641fb83f6111403680670406054c7694203840607ec0a68e46840707ec0a68447088a01b4220854683f7111c22280b1099a01b4035806900ba080c0cb81fb1ba2404436d86e7120640ec32b80e5044236e479f41fb888201b4222844703f605742be82e883f711040368445088e07ec2a3850b1c8e3cea2a3c8cd05d321a43e68f3a8407019c7c08e3d1da507ee223844500da02c422080cf017a01ac10181fb02ba15f428c8dd084071334034806700ba3cec7698f0d032e1b9c7838f1f1cb2054c03f8f3e83f702c42ed8447088a1334036844100d601a403381fb20b63e546ac8d5520461d440cb8e470b1e151c2b787430e760174071815311fe24d448282e9126d07ee06780bd1c8e1462036c4410052006c036841b0aee006c220802900da07ec3a8841b0a8a02c42ed806b00ce15bc3a1833080db07ec012801b140e01b207fc06901d637ca036c92901fe01b42858da280db07ec3a880b10caa24a407f8203032e175424184cd08823b6c034892d18f2368425684a71e2633446668f251e9202141e9806c9b4301a402e8e5f1c9e394c24f8e5d010a054c79f4c7988823b6c26684830baa080c0cb892d0a163684792492d9e9a0efc3738e5f0076036c78e4203890613340338ed9095a39240c682030dce3b3a101c0671b1e036c01d80691d9a017400d802704420a1477287ff18f23b2a07fc9290162195426681fb08823b6c1f6806900ce24b43a887cd1db23c4c6688ccd032e369c72f84b1094e3d241e98f4d1e4a0214036c2850442039402e8f3f22860534036914101fe10cc00982030f553d3606680bd077e0b3437292909b4f110476d83ed0f9a120c01d80db1b423c946d38f1d077f0efc9384f1d80d23c4c06680bd00ba0b3436e82471ea20a4c3ff4da7819600942e8817102f63bba6d0c0db007601a4789805d0036009c11082851dca1ffc7808c79848e193c0f7492d899a019c6d18d8f125a127c25681971b4235cc0348d9500ba1b6c3738da71b2e4d448a08fb4925b01fc0428d73094e3682494c655088e02c424184cd125222940338d8f032e033c02e80eb09ee21cc44a934b115217946d0807f0b2244e46b949298c1e02c232ac0b100d619544948f430c1e01ac6cf895b00ce3b540cb84c301ce01a4787844100ba00a400d8c79125a1f6443e8f1d083a120c27b4f1d8c9e3bfc10f90fa9da31f6443e84f698f316440358d9f12b6019c76a81970986039c02e8c790171369644f85e49b3706f41034c79817a01ac00d807f010a396c7a084a7013d256e034806b1e1e0a141498f210dba3d1a496c0cf00d601fc0428e5b22723d02494cc7903f524863da874c923301ac03387110e1615ba32ac1fb0882195463c861f00d63b6c310876b019602f40338029004a006c6cf8ed502a6142c04f841b1cb6161c6cd892902de02441b189188cab110403581fb0162176c06780bd00ce1464255849f18f23b547a08197099219542a285ad0aee01ac0338ed51b3e176c2b781530e7624b449785dd126d195603580cf017a146463c84ad1cb61d440358d9f00fe019c76a80691e1e01742c7814d1e7e1b9c79041fb80d63d3c7a681fb08823d3c4908dbd0db61b9c32a8dd692433b440fd84410052006c7a7841f07da36f449086890dce25444a6895b12a61d342e08da4924315f44904ed183f61104014801b1e9e106c2568483016201a4033805d1da23c2c72a81970076036c6de8ef9043e3b9478e4f4f83f602c403580670a9a3cb476884cd032e01a478580671da2366402e815302be23fc79f8f1d8dce3c720fdc06b03f61534798cd991e5a111c79841fb81621104034806700ba3d3c26681fb1c3a3e1480b81971b7a3fb49d1803f043e038c03a87bb10a61f6c09a8133001a00549df843283f73d3c22381fb1b313d3e0358f4d83f63cb27a5c7150e1e15ba7a2c0cd01961e843c983a89e7f039411082851e7b22a488a87bb000a01d2174c2e911893cce6b08f2f88923542793c65726d53c8e0e081f49e370a2c8944f19843e49f278bc2ad04424ef2479c8f322c93c562ea841a9e230d8c0b74f07817a006c04f4ee5850a06f41298ee49de302f400d809c9dcb1ffc04984290f96200c1044edd843a4dfa6f2c069050a0a0c6f24edb8052006c3918721083d27be71f848b1b11277616c835893af) (ReplayFast.packedGroup 6 0x19c012801b02fe05e4058902b1f3a3b1c7e68189013a05bc12383370c36444c1338ffd206e46740de828b2375186e01280cb02de0cdc033806b1f3a01a4815904b1b3e451c11091c70f7641c44089345266240da058c06d02fe02c43e8815501c601ac05e806900ce017400d84491ab2186c66f8f6d1ce23e4404f809d0962129c123926d1f363de46cf8085097e451c11087bb0f8622a441481a9056d186e01280cb00da1f442248d5902de05c40bf80b102aa01ac22080bd00d2006c07c81890c36346c753901f1b42027c93684a7201640a404284bf1b72259c1a98c791fa6407414390fa9b7301ac0349029010a368468d926d2016401414193388c3701b407c80cb004a1f442248d5902e205fc058815500d6110430d8ec3195e36849368eb31b4f478c8a34da18052006c2e88d9d8a92106a6aac5d1096d186e065802502e202c44b487d100d601b408b80bd00ce006c04f85d11b3a368469f815f1aaa4f0c3b589490c36129c2a285ac9b4317442208da11db63d326d0c06b1e663d326cecda11b3e02f400d809f019600940b885d1031205bc19b844902aa038c03584a70b523ccc82290730ed6088446c860f0986471c1728d9d20d63d144884da19b3e02f400d809f019600940b885d1031205bc19b815501c601ac22084b31db61dac6d08d9d098a12fc36c907a9b43020c042903520920d4c11091c720dd367e0358025050a0a441459043268a40c26cec0bd00360274123818901f20554071803d00d601744549185225a1eec89e8075228e31e40fc896722f240c26acc17902aa038c03580bd00d2019c02e801b19e227d47d88fc31eae3f1c04f81890962129c7e58f4d010a12fc7de8c93a28e0a1488240b192d21f44036806b017a01a4033801b0ec61d9c3b480b10c46281c0bc8d590892324c4fa8fb11f8e027c04e84a704da09d47e58fc31e9a3edc7d68085097e3d5c63c828b21f535660358ec713ae3f32649c5eb127d02c64b48d55192601b403589f519261da43b387630fa201b40588d590092254c63c83bf121d356603581791f99324e3e8806b00d2275c5038ec71d4e01246ac8c931d65363e06680cb068e0e826acc06900d63a9c3b48767019a02f41df8953059a087c1378e9a9aab25a43e8806d02aa045c035806720c2057c024892e940f05fc03649d7819602f4012801b1e2202724b4c0cb00d6019c01289690312061c0c58f571f1607ec4b4818900ce01ac0c38f57140e019c0358cdf0882033c05e8519126324c491d49698fa201b422080cf019602f4035802513ae14644b48d551ab2363c91d85d102e227d26c8c7df01f2238c0fc87a89b1f01ac0bf8cae9ab3033c05e84410a320554035806700ba128c257923b19be357c04286e70db634c46b284cb1e7d355606780bd08821464035806d00d2346c0bf8cd19d4e26e6257923a92d31f44036806b00d225a466886e700d626e4110817f1d6526e60aa80e3007a0334065806b00ce017403a87bb0f861f6c414817f1ce23acc47188f5050a0af41728ec1075a0e841a389b899a305fc7534ccd81f204ca4b4c0cf017a11044eb85190fa201b425684a312d1243e06680bd121d31e678b806b277a087c7f049d7817a006c4eb886918f1218630f886098f31f4403681550fee45340bf8c78991f006c9184c7980d601a475391470dce3aca4ebc60b0fa201b40aa80e3019a032c05e806b004a06e40bf83ad13ae27d40b78a0706c60d1c76083af059a3aca503c0cb004a01ac03687d113ae27d40b885cd02fe01ac657886093af05e406580bd004a006c04f85d5095a128c4b489d7252a05c24ebc06b19e221824b4c0bd003602740bc815501c600f4065806b00d2019c02e802504da09d41b1816f1f963eb47db8fc71f623d5c1e8919d01f2256c3de47d180d601b40bf87d11b09012630780488fa301ac0338db7031203e40a7914b0fc620a405e801b013a091c3e889691bfd1f4603580671b6e062407c814f22961f7489e80691bde032c012828b038245e419b816f0fa125a605e801b013a091c034806b1bde259c1338ddd1c16087414280e90571259e05e801b04d602724adc08303821e9a4a3c76d07512416065802503f70d1c0b7412d8052006c2e98f148163006c013923903d501b603681fb025a24140588441019e02f428c87511c7a323c0a689198b1e0ace2eb85270a9d02c6067812d017a1104482851903f601b4058806b00d2019c02e801b190a38646f48db11c2e13340cb83cf0db61b9c9e889031c0a195c219885d1232360491b84a32476386c77882b304da37ea482c1fb00da01ac4828e191c2e110c70e490580da07ec71e8904926f110c6f9492d9b12110c6c149299c12110c707491980fe0a1406f87d8825b07ec0968dbf1b3122969a28dc4825b07ec035812d1c7a367a430c6210ed504b603681fb025a009400d861f0ba6218448242e980ce36d4127c4431b7504b6058806d03f62294174812d0ed618841278904922b11044eb4905a792368a452c02500361c8c4308c76825b019c0968dbf1b1d04b6266818d025a24143b4876700ba006c01387511c7a35cc45281eb00fe03744db91e5066a0cb485e814d05ca04d2482c01b004e09d40f5412d8bb61da43b18623099a063405e801b025a21a6285809e825b1da43b18623025a1b9c6df8d96825b))) (q (ReplayFast.packedGroup 6 0x372a49bc26b02fe361a485c345219d07ee31080b10c3601b406680cb017a017400d84c707a6242c1d981fb013e120c49b83a105ca36743ee88e2926f02f400d8363013924c60c48d58925b062463c41fb819600940fd93d8921b07ac328490b8162186c0508909003205340368441019e02f4485890d0a3212e42e88dd0921b187c2c3923b0e42322425c89149217131c07c80691216243430c8861192a32046418929832e3562486c441019e02f428c84af031224a448680e9190624c2494c069247632041428c82921b131c88a490b88822434034861910c232546408c8318fa065c485490d819e02f40348519095e48ec6408c8318fa0624485c0e9050a445a484c9291212021448584af0946323491d490b9212110406780bd0a32242c2c38861121a0fcc644492992120204042807f18e635dc6c3939124752426040807f0106032c01289091aee35f41a6816e9213020404280bd0036275c04f84a31b95028630d80b10142242403f8081125a275c6e684431b8d242605080b10c3624dc0c4814d00da03e402e894b128e38c448483cf0096256a484c05d1c62380c1e7804b0f4e06f46f08269191d0286058861b126e006449486210312053403680f900ba251c71883cf00960284484894b12b61e9c0bf8e03037a24b44b38de09213020c04089091c0637343cf83250dd60f1c35e915a81430ebc0508e28929b1e443c240a19c62012c1e78189126e03e402e894b12b60284701494b8fba452a4a3c0b10c3624dc00c8929050a03a40c4814d00da03e405e805d004a006c22184c10092251c1d78e2302f2371c9a28dfd010605fc768892d0906027a4a3c0e903123efa487c2e5263902860128179268a373200cc61b0c4202c403686e700320ef4487817f12590066058861b00da188437386dd12ae133c49b86570312053407c801b003238c464480eb009249b44a3808300fe24446fe8d830baa02824a3c293019a032c02e912d0fb20b9417588431c46244e35b83b7128d0066058861b00da188437386dd12ae133c49b86570ea20ab40a680f908860f3c648926d12261a0450980191b7242fc21940198162110c30d8e430c2a00644a9895512960fdc2eb894c9427006c041807f010a380c6c48e3f0952028200cc06d009602c41e784cf0526062430d814d00ba00646c88a090366450a4abce45088638d2489c0b10c3601b431086e7126e1d440c482ad029a03e402e84cf0cae0a4c48989571426006471880eb222900661498657099e03e41e7804b1b2222fc35b916511b6459c11581bd003242f46dc929911e524de03489371bd9198e06780bd0052006c28c85870835186e30d80b1088a01b40a68441019e02f4331861f0a3212ac2578da70fa2374a331c61b01621114036814d0cc61f4466686e712d201b4697923b13ae05e47dd4ccd8fa211146e987d101c6333485e87c102fe46743738db31d29374e0bf86e71d6121a605e801b10d1198e30d80b1088a01b40a68621088215f43318da7019e02f428c849f031201a436d86e71c7a374c0bf8ea09ba701a470d8e111ba538f626784c7205d386e03f80851d513846034828902fe3ab26e9c0e3007a01a402e9143229a05fc6d9807504463a426d3c06902fe3a92331c0cf017a14640c480f900d212b42518d1920421b6c7a68085204e402414493368c3702c4223844500da00f4310814d088201a46e98e1101c6198c6d390230c3601d47a68db31fa9369e0718441088a111c6e987d11b4e186c8ce8f4d1fc5369e2208445088e374c07c8db31e9a369c8234663888a111c331817f1b663b12331c0f902fe038c22380691d56198c74e4e11829a37ee058844700da03e42208dfb0a92254409980e3007a01a485e87c102fe01d4755821f1b7a3a726fdc0b1088e111403680cb004a37ec2e8817102f23f226ffc8810a7937ee0588445088e01b405e801b013e05fc7624dd39db6355a6e8c93f27b136c62518d829ab30a1463cc0e9222923fe3c8876a914b1c3438a83228c4301b408b93b70c4231e470e80b1098201b40338db101f2045c0af88ff031203ac8e280671b6206240348de900ba00948a18291051605e470a88a51bf531e63108c791ab21f9442e80b11c2e0f3c0348de900d61b6c48184cf269d3566310806d00ce36fc6d84c7980da019c3108db101f201a46f48c85016231e4241849f0956386c26383d31b3a1f7494c8d591c2a063c6e2890524753676432846c9ab3188403680671b3e36c263cc441019e02f4014801b18f1188631080e501b602c422384451ab240fc81d89691d5d3566373862101b602c42238441017a01ac00d8dd11a823af44a886e524d21daa4a8c029003612c46ce46218162111c03580690c4225446e89017233a36cc7f6495180da1884058844500d2254480891470dce40ea4a8c06d007a188403a86e71b662542310cd590c4201b403387bb0fb602c42238f851b7f06246cfc0f922951886036806708823b6c06780bd0c4214642568d9f02fe39b2310c06d00ce188430f876b1b3e05fc0bc8e6d13ae3d4a6dcc1972295367e30d806c9ab302c422280692022111c82d87bb10c601ac36d86e7120640ec267865705121aca63cd1cd0a3125a605e801b095a027a3e8c0f91b4d012630580488c3703e48f140b192d21f44036815501c6032c05e806b00d2) (q (ReplayFast.packedGroup 6 0x46743de87fd02fe07949178e7480930064036806705d2006403380691b5a31ec07d812d0c4202c422081fb030236ec4a884c100921d449368a091b5e0a14213806700d236b42208029003610743278dab043a254a213c4830ed62444075805d0f223b445068201831a062c47941fb80ce31ec22080cf017a26e428c40fb803202c4036806701f611140fd806705d103ee3108019016201b407d820085d305fc6ba42018032019c100806c81f71da43b38067022e01a401e844705d206047b78db31ec6087c9d780e3233a1eec07d8f7b1e9a0d1e0bf8e7481f7448403380691ede06f41428209084e05fc73a89d71eb2020407d87a285d30ba4033896900d21b9c6d986db068e196410f82231ecd19660aa80e3007a01a403380750f7644840bf8e691e4e39e21a3c06702fe399a174c067019a01a47b580e302aa1b9c36d8f771f32088414291470cae1eec3e19121105244a49b588f51ee63d7c4858f88825b006431080b100da110409682e9088a0d1c430837b80ce3b6c66e4347888a186406680cb00d2019c1bd80b3014e05540c3818b031a3e5c7ad8f8f1ee21b9c6d9834707660e847be8f6505ca088493e437b888a1864034806700ba038c0aa817f06f619647cb8f6b1cde133437389d71eee3d5414291470102441232cc06700d201744b4849f1cd239dc73986e7099a02146498e6a86f702f403380290036027c98c8e6e85d304b4033801900da31ec43082018402281c6ba420180ce07ee4eb8dce825b00640fd8067016206040968db31b5504b6033801903f6110431080b103023b6c09687510afa0dec6d780691b5a087449c41fb888202c400c8181025a019c310806d022e01a4014801b088e3dbc3a893af01c607ec2c3841b1b7a120c7b1919d0f7621340bf8e75260a3e8426383d308d907ee00c80b100ce111c22081811db618840fd837b1ef507ee00c80670162111c03493a51edd060603382e9088a111c7ca401983f6188410081810cb21d4403681510032045c220858f0a4e37ec2a74659803201b40c08621022e110406780bd0cb2146415992588e9f175c2a7465980da08040a880b1088a060403486190312196481287d110d2374a32cc60b00da08040a880b1088a006407c84cd1b7215c43f2857b1256227c49a85e50e9e1d322a2c4431c8508060c080190c4201b422081fb24b2045c06580bd004a006c293854f0bae173c0b8809f27b107ee00c85711211060600c862100da0fb40fd8751029e24d410086210ea20064036814f03f611040358067126224bc2c786590a8a237445381810c260cc42ed92f29263182c071806d0c421d4400c814f031203e48a587df0fee06e41d68334925316ec28e853c92132524036474f91aa16ec28e8dfe8c3743d43b941fb803201b4014801b029e01244979319003201b40fd8411129107ee036814f00321104024892f0052006c2b8841e81ff06f476e40a19b3a21d200cc06d0882186c00c80ff011e02846d08dd0814301b405886210c36028400c81fb01fe023c27484410aee00a400d84b7083503fe058806d0c42186c00c80a103f6130427484411db601a43a780ff1be235ec042895112123d346f3490980d206240a680f9004a44541438de51bd605e49a28dc28e9f15f4058806d0c42186c00c80a103f613040a680f900ba160c0c480eb0092452c4888a090fbe1d3c88a87f7050a06e4331c7b30e9907ee0bf814d01f201a40fd89691b0e35ec04284c70dce24c46bf41fb88823b6c6c4895103f63d3470741fb9c7e131c04280691be605344a340a180321104014801b014215dc20d40a1888200640508edb0c3618840368483094a129c0fd866302fe186c058806900ba36246bd84c101d601240c486dd1da20a4c6c64663877e033405e808300fe35f49368265059907ee00c84a70882028430d806903f601fc6c48d7b1afe012448885871b7a35e410e890083f7006425384410142186c0a6806d01f202c40348a071b1235ec6bf84c1126103762d481708143127c33140198c3618840a6806d01620064050890903f6037422080cf017a14642518929099e05fc36d8d8c9253033c05e851909460624034817f1af635fc14280e92761245638387030add03760a6890901ba03e430c8587129624a448a89370e422182494c4a3125213340bf8d8a925324a40bf8d7e925303e4034817f1af624a46c54937817a006c04f8936929706240348ded1c1238cc14280e9099a445249bc0cf005212041d98767122a4f643158d8f0b560c1417d871681bb03e42208937079e037405a80ab099e45c48a587e3107e25544a586db1c25252e034894b0db637da4aac6db1c59252e06780cb017a00941d782eb255e06e419b860b02fe05e40b78519094635da49bc0f90882033c05e8e091c46062407483af22e206e4305817f1b6214620fdc0b10c3602844848019029a01b407c806900ba07ec49b84c707a603746f68e091c460a140c480e927bd037602580f900d201740c4894b1c0e379c94c82eb05221f7489687a712b603740de8df91afe46246ea494b81f201a44a38deb050e24b24a3c0f9126124de034805d1be23834713818901d20a14175912d099e1b6c72041fb8162186c0508909029a01b407c806900ba009c0fd8df11c5e06241e7804b12961e9c4ad81bd1c02377c49b931b02f2) (ReplayFast.packedGroup 6 0x13bc29e849510de2212812c5db1b1140861f98928a03b435c3a3500b8a3a2302804c1432329106e0108035083540163788f449e8f1c847a34ffb983a170c6154ff18a3a4dc27f1c22d011e097a5e5c72b0e522f2a7f0c2b107613f562e085429fa73f1c1ab4bdb8e4e1cac3948bda9f9b170c2dc8b669f970d641ad808b1f8d3f26044808b06b53f1e16f82e1006d362e6c58fbe9f871a5438b4fbf8f2a0e1c3c44fbd8e4223fa649c74319253c7e3c78f1e9f771d4c39386a526c1390e83a907d088a390a634c6a700d9311e62385bd0b723132623cc690b86311a7dbcb690b7a2dfa7dac71927353ec62e285bf16fd3eb639185d71bb13e9e27786129f471c4c1ab4f9f85b226f262ac7270e523152495c73f12553e6e2e28b8c9f33172c2e28c4c9f2f17142e58c4a9f1f17142e58b689f1b172c5b54f8b8b9e14a402c80550a9d3e262ee888f11f236ac870816125c53e16069817098af16fc2e28c569f030ab43d9c7b30e8d3df635582ad0dd53dee86b91649ef30b641af4f778d4e22f2508ca1111653dce3b4817106b93dc62dd85c716cd3dbe109867e9edb0fdc29e4f6b80b2107a7b3c3f926013d8e3b18ef29ec3046c51f4e95a2ca3a527adc68516c53b3e0b88ecf06b53d6639b8327063522de45b88d29eaf189c39490989eab283454a4f51917a23548784f4f8e522ca27a6c36921dd3d0638e8f409e8f1d0c9bc4f458e3a4d9a7a0c5c10e913cde0918cbc9e6b142c3114f33836a3c960d68a369e43172438e8dd29e3f1ccc3c24f1d8e621c6c3a44f0d8b923c3278bc4e90d561baa78ac05101490fa601a802307d1126e048849a9e270fe40584f1181e60b32787c7fb115e02c2786c5cb16c93c1e1b082d907020d62779c2cd1db1207640e825e921b0244473887109350fa61f483db12193bc6328868b08353bb62e485c50b96310a772c051013d3b7615682769be34c046f84edb9de605ec7314ed989a6137c3754ed58a6e05b42d74d8b8e1e362a769c3970e7a1e22768d3030a853b3e0b892569ab335643c44bc7978e0dc462d4ecda18e3b2e1ab819d02e13b1e85986429d8b020403f899d26ba195c73e4ec38e7e1c5a4e9c3af0ee2274a760c5730d213ace372827e9d6309943754eaf81a60ea2756c73b0e2d3aae2bb811e9d53041408f4ea18e321c6c5c94de78f1e379a74ec19d074d3a6e019802302493a568788b989cf300c40bb4e778a12035a3ccc71f0f321daa73ac33519f939c639783710ee939be3ca87849cdb1cfc33f4e6b8e7219fa6ffcdff11f139a60cd810b02e1399e2c181229c8f052c2b74e458a3a1652720c03705c238fe29987169c7b0da44794e358e22051c08a4e2d8a660452713c5dd11e5386e38f93089c27046c3a54e11804607c2706c79d0c45381e96e85429c071054700c1e90ca137fe46b91649bfb1c6438e8b7a9bf70b1c4884df98d022e2a6fbc0612641377e3858dde9be323548b24979803225e26f5c0d102dd379e39987889bcb04140934ddf8c5226ba6ead1730ee9374e3a987270e913746393872b1659258e2e589628ce715743394dcf8e5e4c526e5c059252d204e0c888129b8f039c9c54dc380fe3ed26dec0ed057936ee03193489b67065c9584db1852245f23d7c0e70f5d151e07290c8808b01142a34daf83263e9a4b7c5d112dd26f639189bc83c700fc0f14dad899e4d326d5c5b925bd08c614682309b4f03ac84848f581d223d26d0c4cb08e1367626388f091df066447748eb80ca23aa49bc059126d242625f89088cb3067c32c40dd833e0372096c0ef025936463cf93689b1f0dc44614d8d834a4852471c06111c5233e06d88ce9b170d848664a138f2a284a174c66705d1242e150890a9b131e444e04d7f8f1e43926bec29f21351e9632b87a49af313946bbc2a301ad35d63a988c89ab31c3c1ab4ccd838e084a649c2d9063531e60f0893a94270e347f54a0d83c21a9c9894a0985320862405c1e10d4e089c98988ad1015281e018801f03e1281639d925e93bf071c10b49d7915225a6008842a92cf03943d2495ba21e01da4abc0f10145255612492028f4b4acc3d2495389ca06943c1860892a30704502494b8bfa4b3a4a3c7930f1124fe02a812692730fe41fb8ab2926f098c49ac64f039207ba498c5290b5d24be0cf81288fff038426287fe92571c5c8df86358c6a00da30dc7270c3524463cf86ea92130f44242846a90d30eac1d4836106b91f46334930a8b57044c2d581768efb0e9c94783a08cb313742d486088c43042c8a844ab8c6e11e434d4497807a039403a44278046047a1bdc1a107510d1e11f827685d31c2c382871121ee07ee14c82148303463c0b3412d84ce03ee029809c819f450421540b18d4a1902036c7290c4e277c3a3405d8b86125a024c6a5213100a632b9316803715243b5401981f604b403380190c4202c4036844100921114223837b003600a402e923b068d017603385d1127e01742558e6f02f63d5202ec067068d00a600d844100522544257818080531104222837b2476120c220844506f60554071844700ce033c065806900ba06047b784a71e9a1dac7d08f7b010a131c1e98285228e1eec42688a908d6062c0c685911f1a3e8c3be8608803711040aa80e3088e00f403380cf017a01a4014801b0a3206047b7841d0c76193c7b1821f037a))))) (q (q (q (ReplayFast.packedGroup 6 0x222c84d8772a89b1e549e88788a8971c742e488bc9d0f05e40bf8e869dc33b847274eeb82f63baa770c17b1dc13a0e0bc8e82a8932c9c0f08adca86700fca195447807e01daa22c2211009510e10c8215061243daa20d211023d50fe9ac8244a87b137486f543b87be1072a1cd35921b550de8cd82b6a86b199c38b5433844601d2a18c03b00ed50ae0b7801f285550be168833ca85b067c0b751078106020473f4dbd8512441c6de542b806610728edc1892856476c098542b829e3952a14c1cf053e084aa13c011002e07d2538ca71182e06bc52a4a71836a06b4538542585d22b34328542389a21314309542180c2018c17b523f85ee504c030923ea83f11ec95b541d8b9a17bc2d7541b854e0862a0cc5cf12954eee07293bb00f1505e25f84f483e701640f954158b92046c2a14ee98e363ba437786ed1d8d504e17982f7032a452aa08c73b0f0a17f4a07c4dd0901503676c86bf0d35502e35f869ca8130e2c1e054078d5637ea6e9c7190b96374aa02c365058e44eaa01c0592629373607280ed1b99259e1428966a35b017c8d654018ce249e29ffc1971b3d4ff6045829f01ad4fee26383d30855075e12281d70d354fe608580dca7ef065c09b53f581e2134c251809f004612029f9c62b0d394fc635e869c9263173c49853ef81ca01e29f6c63125914fae2e188bca27f133c0de913ea7d3119c34d489b907e226a9f3c2d105e5263e0b088c6923b24740d7898ea7cb37a432b8e18a7c70b441b582f2a7c31af497252c786c64b1a9efd2c9047e3e8a6dec2891b7936fe0a78dbea0ef176c83b4c578f2214321a3c5c918ad037e1b18346808b037c022538b8b9a4e2a896c06122594aa60c592a8a25f020489749cd80c2273289fc657227e00a2952c449008201da402c8050f8201d400382089b8f054c6e38447217a04cc00a800525494f7604080ae9eef1c6c7bb53118c264c448744ed18e3a3b4215fc2c5057e035a9ecc7930be6188a9ebc5bd0ff54f263c985cd2791048602b90d102411b5e39c86d70f0d4f560b28596a59717e431146c78d8e4b2a9e9c5f723e14f461c8838f01ad4f262f78622a77f177446153bd8d3a35f433f53b9810e023425c53b7811202342d953b588464a0c2595271a39a49c29d9c3050e2d3f36386870f02293ede7e68fb6a75f0dbc5984a4186de29027fdcffb0b82171c61053ab89a614629d2c21506312f765ee8c1aa747403c10f8e14a60718bc98153a1a0de18229cec62b0ca14e6e13186eaa07f1d0c81f539196ea24a45bf5035a06a39129c6c6c126621baa9c5c5eb259d3dc67b88b730b7a2d928d3d1a7276a3662495c52712554e162be833495fb24a457e537b8eae2d029bcc40b0a56153a9b8c6bb0d394da637990e8973f4ce45cf4e3f8e7e38fa9b3c08901160d7273cce7904894c560469314a69f06941ac534d86de0cf29a4c31b20120cd299cd1cd137714bc4dd5337a3fa16c298fc0d5263d4cc614b829d0d394c8e14b8244a0df02fc837511981a24462990c6dd25c94c7e06182cca637066c085814aa633030406a85190dd54c5e0ce8176a57300c495c531587b600da984c3db1db21202981c021006a3bc297bc6b510862102971c2c704fd41de2649076a5bf0f9c24052b3828643cc97892b1854a0852951c4e1087d2f765fd836b17b94a8631592e50d42072492c504b88ee12ca823c47f25c9383e7079047088a412a563c6a9158d2b6e32b8adaa52f1c9c9bd916497631d048e68716974f2e9c5d84aa386de2e7254dcaa115520dac5584a9995462a6454d5295a4b24b92917d22f1bae4eac7e752918d522dc2947c31f021e1c5a569cacf12522b4a940c0c1017e0e9a93ec5510ab242c2938c7431c7d496635086c104892c464948b108e931c645ed8748a39b0b6c92c40cd80d203348e6526d85fe1c5a934c56124ab155438b522fa4aa48ba92fc4d90a31496616e8036a4af135c28c4aa386e20dd45514f3f854e08525f4c0631e7d2ec65f4837517614956111821d1bd131be3a1853305ba1c5a636c5db0c351de63bc934318da177463750f38e8643ca91bd2f50b1d37561b78dd5067d48c61b7833a949b0dac526522fa00e4eac7024be180ae04925d5cbe106ea2eaa5d3c37106de2e9a90ac14925e545ce1b7833b22e61de2908c10702121c5a901c53107d5477616890d383fe434a409c1c11025475656b81ff18dd473603380cb074e0c628e3c5f5029215ba7cac7810e2d3e461c192549b6b3e546da84471f21471606080bf075147065ed8746a3770a6c1d4519f872e14128c7c3710761309e1fc8c26a2fb17cc6c45037a06e23928b8c5db1c19309e1fb8c2684a30fd4128450d87321b243c344fd8a1a13f406b513b8f3e0f1a31ac73f0e2e18ce3198634a263101c2a751298dfe165a88bc0eb0f9d080e1018642a20b053419950f58a0e12ea877c81b108d43963c88786840722c410150cd8c0a1e12864c7911fd54276158825aa1371bc4460509183c2285283ec3f7125141ee1fb90749cef07fc32e44fb89f639da83ad035201541be0698518a0cb0ac484050638d56176c78f505785462812824c5311d5910d6298843507d5410e38c8dd2a07f14c438b50379116165a81ac88f110624a2818c8bd11ee1dca817c8bd11ee1de2816c32525d140a639d8fbea04f1aac488449587e6) (q (ReplayFast.packedGroup 6 0x474c043935e82731c7c163813903ca057419a41e5a9aa007c012802b0592082c8e781e501ce036c6a08ca909fe027a0f2c1390e46048c09c810319b653543908a0719fa082c012802b239e054c07b8033003e1c8c16094d91a82079420f8d3d23c61e8a105c1390e46082c0a68122841704e40818cdb020a33b43908a0719fa535401882c1041606946a28d4f129e34f26a7c0e30066007c39087231246107c22a85071a7e431c6a0494fa9aa04e4081810519da038c66d80f723561e8e95283ef8dce3502105ccdb0e061c2418e8d3b0426344c10f81bd1b6104e6012802b00621c0c384871f0e0e0b2416082c702720cd41f787a3022a336c10580d7033a0c7469d821314520bac689420b8e121c1c3d1811507de5354163871f02720cd43908a0719fa1b9c6a080e701ee00cc00f80310e460b0410547a38e3e0b1c09c833529ae042c0bc8cec87df5354163813902aa535a09cc6e7058200c41f787090e0e04e408a819d0e060b1c38f815f065a0c8c10a819f0eca1d7c39186230ce248dc160803107de1c243838139022a067438182c70e3e057c19683230d0a08521f7c13d01ee1c8450394d50582009401591cf29b2038c25e814d0066007c39183ef1a0e32f466a803d0f46110403b87bb0f8a1f6c43e8db909ea342c24184dd084234142428d008f4712f439087030e461c1c20f8d0108924a943e2887d09ea121468284dd09b615ba1f7c7090e0e045416380f70e42535416080250056473c071814d0066007c01887230f46082e0f2841f097a1c8438f82ad0dba1a441f7820b0f76511c8ce92a5088e34643388d5084171c7c39086910ca612f43ed88630416253c21e86530e0a1c0c7b782e5026202cc0cb81950d6e23cc6a784471e5d353e38f8b60929f194c6ae8d23254e19c46b2420ba2421f6c10f929904164dac78d82e51a9e4c7469443ef8ca6339c66e9493254a19c43dd8cd72242087c9b541e5a9aa00fc25e80f70066007c01887210e460b0415682470882117403b87bb0f7a1f143ed912110fa13d424184210dba1a1410a81e519ce337c66b8657292507960f28d191b72121469084dd1a3907963fe803f00be1c8c10f81bd03ca536c6a883f907de253c3d354db9b7200a46ae8d71090a13746b547a3a9aa00fc07b82c1004a00ac8e794d901c60534019801f0062338ca6d87bb0fb6537422e8d611b7235b426e86851ace085404283d30f46347aa6ec4bd00be1c8438f8723083e355c36e86911ade194c9538d6109b613843388d671ada347c0cb82932695536ea6a8033003e1c8438f8723288e46742208d1f083e1a443388d57088a3582a6cc02500561c0c38388e123c204f42b754d78e3e0cd466154d5858e5354a68815d1909535636e8c770e0a05fc63982670d39534e9ae8acd04f9534638f83351909273e01a8023139d51de0299476a99f0f6c20f54cd8e460534091833502aa330aa65c28f0d69532688a89cd298f005421550c78986371a521d0c7033a0d5a520ca411485286e07884af24ad285e50d8a1697471c4c34a886895fb1a9c1fb8afc955b0dbc1b88ba2943706bc0d68aac942f286c0da8a16a98b182499b80d697e304440b74aa386e22a8a5e6cbcd17e20dac60854c38d52097a580c6a516014c3e9878928a98349f40f554bf894a167ca1e41f3883e00d40f94ec38a4e3b0aa5ec51d023614fa99bc0c9018a02340449336a6cf0d849b35285811a022c942449d81221272771c1531efd3b7e7718edea97745049fd54b985b24d9a63ac08b01120b6486349f593ea31d2a5bc0c7018a04741d054b5811a022c35051df8a9a107a1adc08b01120d8c1ad48eb91d6477c6d74eb18ec61af475893f0a96700d401982e297df17142e48beea96300cc29a92b7285a16b2607c5c5181d52be1b1826705360d740ce80d6a95b0d8ca55823b1fa552ae01b816d1f9552a623985ed0b590b863158033047e0b849649247218e137c0b684809c03105c70054a7847e0d8c06f94a584fa03bc04f54a38bfa4882a50c5c51179527e3388690a93b1ca451d517fa2fe233aa4cd49916f5526e2238d02a9330fe45b75493a926337c66e80e7254d525e3848767005a022c00e808726ce273c08e549581ce039469a549399c61b9c66c54919a0e1b9c67d420b837a087c105548f97262a540f08af0a91b2a445c481e115d5490602c9241083d522e0bf8caca36b46d49fd5489847e27a2a43c1a52669521614982851a71520e00b8208a903026413f547f894e1082a3ec4ad256951ee07392a4a8f318148f854778e421c8c8ec4dbd81da36f2a3ac741064551ce2b78573261551c6318869c9cef1cc473b546f8c621b2c34e4edd86d642141d8822d1db94c0695b892f925e16b296cd30125b10c2e38b867f21ee0a941858212a8db013c052546b8d96284a938d271006d51a639d86070f11519e1ba872b27ce1edc8b24df187e6171c3528df0a8cb139426e92aaa69f067c9a754638a5e4b7a9f3c1ff27cd51862aa8fb2a86f50cc1119436a8bf0e341e0545d8e46173c3b549d18bba2742a2dc5cd02e151663b4827aa8af0dd4168833aa8ab08fc1ad83570e26044406e86a0a8a71c7451953718c624dc2084c105021216ba943c50b250d514635d92aa9d0705fc7414e7d82fe05e473e47a5899e1e92a27c73103fe4f8a84dc5dd2116) (ReplayFast.packedGroup 6 0xcdc0b7547381060a348a151d7850a0a2c72991d71ca1505e10f8e55060e393a996d1bf26594f160348c9b286601d47268039038e010401b91bf1cb14e560ca936d9caa0c1c724535f8dba398a949d1e31ca603b4111803f00f21eec42992931c9e39d49b65293a3c6394c0768223007e01e43e188290f76214c949865326be4db673184df27f639729afce53044603b4144935d05724c961248e50a52746dc72e84df22d6398a913c3b71ca948060738078a3cf03b427c51e3888e35ca8d5c249240122fe7938e4f038e03b445f9141113a133c032916b0ca64d749aa8e51054a4d5c72b81951c92085c8cec3071ca945ae22384cf08610aee1418083264a092440c913d1086208c8c294cb06e60aea7eecccd1c9927de14789f687cf1a5c7318e6109a20a5c1668263047e0f9c7268e4f05261acc45f880326d6087c6b943e7a6ba1b9c72f867107cd16aea14842d860239521f3c29726ba1aec73184c50ca60b3413283e71936396c372876b0b4616ac06984810906129472c83cf088610b442d9141113a21dc35980a909e916ae9ae870d1cb6019435d8e63098a194c0348fdd0b56395c72582950102064435988430fb244360738d729fbb474c96d946523e13c8e0418f229fb30b947ebce51263a392a7a4c55b1c913cbe1108d729e4f35cc73ac0ed052608846d8c4470f4935be44e86b29a9f392467ac5691cc108be001800f045d333e64f8e549997088c7264cb782b63952650c2a90f062e8a64fc1871c96056c98d4c198cae0f3c267843297f3115c3e84be78f22035c36391e723e11de63ba87270ef1289e5138a6b8d5229aa586c6a70d4a2c32511c6a514452f96293947297b343c445b8c9e975f3a0c9ca4ba597b230641b58bf894ab29545d7837517cd29561b8836f174929362ae85530e2d159e2b1856721ed291e5208a4d14a929065208a4697bb2e9c5ee4bad975a0dd45f24c9f8c4e197a5f0c5810669290e1b18a42939f15b438b494fa39a4bc2471ca1f02362b9a467c79128d11ffe99f8f3a8fab1f547a4848b1cbd1f5624884851cb913ae2758fd7050e3f62275c283051a3f721f7c0e7244e33b2013c02729a9079639087d483c7056c64241578cfe1a4209cc8cf195d049e2758cb2804f353c013803f058e078c0f280e70ffe01dc3dd87db024e32a44a7871f065a04e41728c9b02b6238c64f41398e3e0cb4172894f02ae328464f412783ca039c0f18027007e1ffc03b87bd0f92091c9b692930906273c16387ff03c6091c1f781e501ce009c01f80770f7a1f2494987bb0fb604e438f8723065a0b940bf8be1024e055c02b8cdd1943062409a4be18ffe078c12381e501ce4db42438483004e00fc03b87bd0f924a4c3dd91210ece076c13e87210e46331c66584190d2e334c22b86851992534c65f821f1e4d273e39087231b6234f21f7c72307dd1ffe163871f29990fbe091817f29ad079638f82c703ca053419a83ee83cb078c3b3802703b609f409c8723048e07940938057139e036c9b694310f761ffc9a286e702f633d23ffc0db00fe017c3738d4d1942062c0bd8cf50d2e03746b78d6d052a1ff626888a883cb07943738cce83cb1b9c0bf8cb283c71d9c01381db04fa04e43b287210e3e1c8c12384410dce1b74348865303ca32cc6b781e31a3e01a433881cf1ac211146ab8419096e4c5402b84eb82fe333a0f1c21f26d620043fe81e283cb1c7c39084410d221b7401381390e460b1c0738449088e32dc0f284eb029a0cd43ff8d3f17c2535c2af815119b513ae38f87210d22467427586711a7e0cd40ae88cf82fe3322275c71f1a260cd40ae817f197d0796223844908821c8439182470f761ef444a87c9119e120c27784eb090e10646a98d5109b64294035855703ca16446ad81850bc932de329894f196e32bc0a68671194a087c8ce910d26d51ffe38f87fe9943355c2458d66939f1b9c659494f8e3e0cd465447ff866a34f23d1c71f1ce9082e1e8820a8143028427a427180a61c843918f2e841712140508cec804f038c390871f0dce1e8c01384410dba1a4410582711a02341ca3b949a8417110402f87210e46091c1058d011a0e343420c84470906340c2ab86712432342c67b8293194600e40c687fe84171c14131869c804f1e8c37381390e421c8c16082c7048e009c6838d5722d6098c02c820b1966273c9e2936c804f1e8c09c8723129e46ac0138cad02fe24fc66340278e4201640f880270e46098c4e78421090604e41638247041624fc9b68c9b007a01dc3e2887d23c605e465051e39b4e13d465a84bd033e07928d5c7231a02328c0bf8cbd218f015c093494f8f461c8439182711a02014c4a78f2f87b651fa4a7c7a304e2340402982c7129e04e43918d051e5e01dc01e812719793cbe25f87210e461f1443e84f5090636c623184188f471e8c6a7c2670e0a1b7434e494f8e3e253a3e5c04f024d1e8e16386e700820fb409c87650e4612ec3d18cb319461124131820b139e01dc3e2887d1b4e32d43e584e519da32c424085a9194205e449f8c9a99db1214a0b47cb8e0a1a723d1c1390e421c7c16382470f46110422486911a0e098c9b847a380821c7c3d18d0725261f2c8a68077129f053473a47a380821c8c10580770f7a05fc3e4893f2526333a105c723029a055499e94d683cb1c843b382c9239e))) (q (ReplayFast.packedGroup 6 0x505c3e986571c9e2b345048e4d05ca00fc03c94fd1c92531c9fb47d381060a3c2678065221a1f4aa0bc065221a1f6442e9500a5330a3c11949cd939a10aa230c6711c9d0316885895080e335cc062844108c2397c88695151cb601c472780d30892396493c85570ca619a42af8e611cc639243fe9483052653cc9ee8e57033a392a062c4611cbe03142618e612a2a256e2ab8e5a818b03146b946e1852253ca062c4611cbe44340388e4f018a0204001800d1c96066c0ce8e491cae054c4ad9298818b01c472786e11cc653e43708e6308c2397c88680c500e2393c0c291d1044253d2370c4611cbe4434a8a8e5b00e2393c031818529060a4c8a1914d00ee001488a932c840b4d7c72940c59ae6194ca8a8e5b08c2397c0388e4f00c6061406980c52a4a10fc21183d91cba021499f87ce818b01c47278291040a07f472b86e1282e0312a93d2791cb15496a8a952388ba396aa90c0411cb154560388e4f2a2a39240d08e57052206140cd8e4b0102118472f80eb034639840318d73088e429aa8fc44324a154562308e5f098203aca88cdc71ae511862308d728ffb1334a8a8e5a88c31ff472b81a1033a392499984612a1f42f409944618ffa395c0d28e610dc20684724819d2666038c230950f1cb65454725808100e2393c03181852a224792a8ac4d10992398c70f8e5caa2301c472782852935543e3fe8e57033a392c04081a51cc2068472486e100e2393c0c284cd17d2526a230c44108c23964020895b1b711ff63fe949a9c3f0f843e847fd9c3e3924071819b1c9602040d18e6100e2393c11080711c9e0a4403181850db623d473187fd1041387e70f94832a0b1b6c7314e1f80e2393c70f82212935387e0388e4f030a387ca30c0e52935505e887807aa65b157c72446e1834219e60a98e4884f303946b9414585120af2065c0e5286503160d0819d2a1e3922038cd7304f2034464d80712906398c72a8307043219e4a304071818a09e4071805f034639840d08e5700e2061406880750f86453441480cb042650a40e38e511c9a2554a398e5309a2130c73186e11cbd032e8ce8278818b09e406880cb018a326c01f80411c9a39640e3821504261d041878145265929de2168e5684f3505c72442499ca239347298279049229daa0bcd7300e2038c0a995051cc6548c0e381cf1c9a394401f80750f761f0c3ed8829282e548472b5417830a505aa82cd7302a653b4a82803f2a223932a82c15300e2541407181852a2a01d4006935aaa2b520c02f8071030a038ca829123224a392c14a819d1cad01c60388d732a2a392406894831cc63954a8f8307199954566b9815300e1505e8a5819d266516ae2678e6280e303446b9807126aa086472694171c923954180951480e335cc02f81850ca619ac3388e631cb6133c0388e490342066c0d18e571c96398414a87710102038c3eb40718cd6398c3388e5b099e35cc03880d10426071c7268e550b561a0c19645ab9ae639541118e53076e5452038ce5b1cc6194c0c282e5026a1f9442e8431086601c40088015225a0a5414785ab1cad548e06891e8aa432554a7a551f9c9a088ca7a551d8fca2174218551b91322162a41c0d11936054c7248e552906393c1838219042619bc2aa90f6a90753b40a98e490abe396c071818500be068472b82950336392c040914310064504a8d8dad086601cca41551b8cae54662af8e5aaa2f524c729550585ca50a4728828f0106034410981c71c9a08646b990fb099e5412a8acd7301c6395c0c280d100be54541728ccd285208647268e510ce219ac1118e5b1cc6394c2679473229a511c2239492aa2b35cc0718e5701a2326ca888e4d0446394c36e8e63052a545472d8671042a4d747288567010639842688df6aa2b061414a84cf139a37dc041951380223944219865326b954466b980e301a2071c90d93551cb6194c3358e63099e4a9c9978e58aa1f4664725550da8663932a85d42901063942a84c6e11ca5541e1728212aa0b19c472d54db851e398c1418e530cd6536a2d5c5ab1ca1540e14382951ca6398c07984d92395540632991b2a9ff50a472854fd85322b3410c94171c9953ee25f83d108d953e614294f4a9ef1b6c72f5245a48a04d2a7ac6dd1ca51ade73184c501da194c140855f1c9201840ca94f31c9e0a7c7289357113a1adc3b894e8a9e7065403082eb1286450c3d588030026083a4a1c00d001e250aa78c2a51e4e393a9bfc08303823cbc9bf4f5d85020a6414d8e4f1cae0704175820f0fc23d72a77ce6329db133c26894eb9cb653a62ab8e6094f309e4124822314f1539ea6c81b8a9cb0ebc8b0883f05ca0c1c957920f1c920cdc7258153225a03dc0b754e18312062c72483111cad53761418249057133d60798e5f0982130c67a8e5aa9b735cc0798e5f01b20304a6d8e4f29c2537410a54e3a21e464aa70c0d91ae603cc72f94db1c9e0304a718e5b29c20852a71cd7301e6397c06c8dc6a9c303646b980f31cbe536c72794df83a2074c64d8a4ca9bb326c26084c31cb6159c73054db8106054c0c4828b043e3c6487d8e1f05ca130c2628e551cae398473183b71b1953660a6815329ab052c72451f385060924a1b91f322f14a4e9498d72a14f130c85354cd88b6397aa65c0130411526e3738e52a9271b9c72f547f83160a1c45454779c96) (q (ReplayFast.packedGroup 6 0x393c1518e51038202a400f829d1ca63cbc031810b1c960aa472b833904f204341af83150102043c07b80311936092421481670fda1fac40b91e5046213341238e6103de15ac9214429827a0e9c73182a71c9e0a747298f2f0546394423881c1015208246b9806304f20c540858e4b0102164423787bd230a131c26084291cba397c9f790a12a4111be09e83a71cc60aa408582a31c96395c7288339054e11ba238c13d074e398c1538e4f0216392c1548e570546394419c81c101524a2440043a788e204f41d38e530532393c031810b1c960c5404080a90cfa0bb48c244718216392c09e83a71ca60a6c72b82971ca20ce414c846f9c9e07040549288874f0e9c7278e55021a043c018830714ee085a1d3cf2f04f2156c73084d11ae60c54031810b1c96020405491432282458488583a71cb6195c014d3a700510e9e18a810b1c960204054813d01aa043c086803319360e9c1e8c44121710e9e8e891ad0ca60104a93431582160646725819307ad04f6a8c813d1cc611bc015802500e2064406b80d9074e393c0858e4b010202a432b84cf030e4af49d4413d80e204f472b810b021e043464d8471062a1c5c0a38ba2862b11c40c88c9b00e2042c086810f027a395c1e88e5d08de00ac01280d701b2392c05480f7062a0eac1d48337075a437472982bd10461f9c6d7856b1cc10f46349869707a21c5a238c02b004a01c40c880d701b204f472b83a71c9e018c0858e4b0102043c08680a919361db43c087830e2e39840c986931cba13242c991e5113217a2237c191021e04340198c9b08de396c22e90b888df00ac01280710322035c06c813d1cae0e9c72780630216392c04080a908de398c32b8f2f099e394c0c38e5522c20c0c1db889d238a1db435c446f874e393c36e8f2f1ca5115e1818e5487a31e0418a886883230644176d10d1cbe51846b94191827a395c0c88e550606327a0c8c4bd074e393c031810b1c96020405491610fb2227443581911cc60bb426d83d085db042c7258081015212f41d38e4f00c61f64435819105d90f5e2ad8e6085db397473184bd010202a403187d910d6458444e92e505da164c73084e107a3396c32b86b285db12f4019801f08e211bc1e983d10906396c72c84570839064625e84e309ca137c72d8e611cba164c478413d827a0644173810b1c960e9c727810d021e0f5c0318c9b0ad61c5c34a87ac832304f4173810b1c9602040548191074e393c031810d021e0f5c3ec886b05da1fac07b8c9b1cc2204c72e85931b5e0ce472886950e2e11c41e9856d1cb5204e72580630d2e1eb64098e5087af326c1eb8e61099a132472d8e5d0cef1a4c4e743d7993615a472d83d7098e39721ebc6930ad61c5a176c13d05ce042c7258191074e393c0318081021e0434054803323ca0bb473083d7098215a472d43d780660434087813d0216392c0c8808101520e9c727806305ce4794015802500e20bb473088271cbe478472992071ae50f563bf871685db326c26184cd1cb619dca66930a85cf0094015807101b2443406b84d91cbd04f60858e4b074e393c012802b00e2398c09e80d9221a035c72f84d509ae134c72d8e611cba164c9a8951b11dd04f6731810b1c9606441d38e4f00c602040548c99193a369433e91612286442c8a0813d0abe396c32b8dad0866005c1eb83d503ea083c17682e71caa1eb46b988d300e61d1c3a88a729b4b1cfc087810d193618c438b467d821a042c26884cf1cc2432c72d43a7a33a0e9a33ac6750cfa1c5a53bcc9b0e7e50d21d3c031042502a6054828100620e9c10947ef9b5e39721d3c0a9074e398c14a8a76874f02a4140803123d102a6727828b1ca20a4472b80a906a600cc0158025003e3f1c1498e630062326c34a83a71cc214cc720856b02290e9e727828b1ca20a4c73186971cba0a4472b80a906a6392c19b80251f86397c05b80b301ee183c2c98daf1b4a1fba054ce4f050a394c038802b050202a41488e57004a035c1458e510526398c0188c9b21b61a541628c6f074102a60128e4f1f86397c1458e51050a394c1488e570526398c054828101ee01c464d84e51cc2475ca9583ab074e0b9416e83ad076e1a54307928f062a476c724552b8526398c26f8e5d09c6396c1e984e51cc20a2c72882911cae02dc07b833706a6392c2c98daf0fde21ac23851d785261b447314fc38526398c03884d923ad21663c08fc28c431e14385869a86f70a0426185db00e2326c310830322a2392c07b810d0a66157c2b08e5b0e2e111c1bd8e5d0b264fec42a88590fce22646d785e9066e1db41d5437b86060a04a958e53076e0dec3498f1f066554ae14482831cc61a5c72855298332327c1818e56aa1b131426784cb1cbe396c72e808d11c10df63b6818905ca036405d8e53054e01c40a980f51caa0c0472b9503075e0df441d866b229a4d54a86552581ee05bc9995515832a4534030910d28e639443dd800d11520a44727866b26b9538e0ca815329fa538ca80d10d193601dc2238e5b05d22932a7ec19500c244340018009000a00fc0988e4d0fca1f7c566885d0ca6234472d867b1cc653e62628295228553d60c58e56a7df08849f74f498982443495381531e91520e2798483214a505e2c885e4a2ab0a748aa47d3831a111c88684cf00ca0a3c04191e511521f6485e87bb10ba) (ReplayFast.packedGroup 6 0xa940878e49032e0e9c72d80291c96044c08880a901ee00c464d93f70fca217411887ab010602140088e511cba10cc329821b0d320c4c38b4231806208c2173c13d1c9e00c417382ed04f2394c14c82318462194c10a42ed9cae0bb41d38e5b01ee043c72482e727ee1f9442e87df027a393c0cb80291c96044403080a900621eaca3980111ca210cc14f865325e2086a176c3a71cb603dc0878e4905ce4fdc3f2885d0fbe04f4727819700c202a417687ab28e6544a176c0291c96044c64d82791ca60a64a21865304610b9e09e8e4f05ca043c1d385db0052392c08980310caa085a09ec10f1c9204f417582ed1cad04f609e8e53074e396c1738e630cae0ecc0878e49032e02a407b823112861eaa176c13d1ca60e9c72d82e71cc6195c1d985db0052392c0878e49015203dc03882e51caa0edc98e83a91ca23c7c04182ed032e441488a43b3821e392407b82970536394472b82eb07a24fda173c1fb027a394c14e82e7021e39240cb80a901ee11ba09ec13d1ae5092632b8f2f015d04f613c810f1c92065c1d38e5b0152088405786571cc604f40fdc083010a1ae4728413d821e3924054819701ee054c88a40afa57a509c2194029827a00a4731810f1c9202041d38e5b015200940158071053a0b9c0fd80d701e635cc72f8153098202ba0fdc0291cc6043c724818f01020e9c72d8061015212f426f84d90fb2397472f885d03f504f60148e63021e39240c78081074e396c03080a91ca609e423887d910ba04f426f84d91cba397c0fdc3d323c610aa09ece5304f2043c724818f0152020403084710fb2227c8c2913d03f6393c1248e5505d6395c172813d0052398c0b08fcd0066007c012802b00e2326c2b68e610cee394423081fb1c9e07040878e490052398c0c780a9006601c464d876d0ef617a42f385910b2639742408235066e0e841d9876b0c1e128472f4677821e392464d807102c23f340148e631ca604f412482e503f6393c1758e570ada398413c818f0152020403084710fb2227c8c287e701ee19dc3b685e90b261ae634b8e5c8cef01c41d58697066e1fba2b6c02b004a00cc00f80310f06328472083aa88e3043c72481fb1c9e09241758e5705ca394c09e80291cc605841d38e5b0066007c012802b00e213342638e611cba1e0c34b846187563f1c43442499ca607ec727810f1c9223646b9413d84f200a473181fb1c9e043c724818f074e396c05480f700e20aa41518e571ca20bac19c813d08e2059c26684c10b22398472f86d30c32454a014c1fb1c9e043c724818f074e396c0548657099e00a41248e5304f211846b982eb0cee395a124c029074e396c0fd8e4f0cae043c72482971eba3942014c3a71cb607ec7278657021e392407b8025005601c4124802901b2443413c823101ae397c72982eb09ae134c72b8e551cc239741db922b11d500a61d38e5b099e07ec7278657021e39240c7808100c202a48b087d9221621742b68e531e5e00a22b6c10f1c9207ec72784611caa0bac72b83a71cb6133c0c780a9010201848b0889d0492195c038891288c30e9c2b68e5a84930e9c72d84cf03f6393c32b810f1c92063c04080a901ee0b943d58231874e396c0878e4901ee0094015807101b2443406b8e5f09ae134c7308db31cb907ee0188461046209e40fd8e52846305842308231006209242384231874e396c0878031099e398c1538231043519f6216821288c30bb4333866b08c20e9c72d8e630adb133c238c10f1c9202040c780f701521eaa230c2e528521a721d3c10f1c9206240878e49074e15b47278e5505d6395c6b9846108e2194c1728061015200cc00f8025005601c464d86770cfa394c47083b71cbe0ea41d0910d0eda1ce47e386650cd21c5c73181131c9602043eb467d821e39246b984710ca602a407b82790442054c90b88048cef0a6c1508e531ca209e41108f228adb19c423844619ae6043c724856d02a611822b6c4710ce219a47278e6304421314a8b4461815602d42388653021e392405480f7229642f440284608ad7395c99a8e508a67043c7248025005601c492980f31cae472c1758e4e88e300cc238845d087d11c60878e49015203dc25e84e109b613547308e5d1cbe065c042910d08df44540a98d72874f043c72480a901ee0e9c25e84e109b613547308e5d1cbe065c042910d0f550e9e6b983a71ca600cc22e8533087e043c72480f70aae39840cb8137217a054c13c8653021e39240548c9b288a393c33a867b0222398c72584d127b90e9e2378e5f004a00ac03883a701e64554a77446fa9d24434019845d087e194c299810f1c9202a407b8c9b032e130c3d580811286392c72781110ce910a603c8007040d0e9e0878e4900c202a407b8033074e0a6414d82971c9e395c7288195010645148a1910d1cbe116c21f865314020f463f08950874f043c72480a901ee00cc012802b00e2326c06b80d91ae6054c0c48131225a42f404080030f82392c03b811102260f421afc4e109b639842c98e5c862b02a407b80310f560926172821684630b74716413d8fda20fc40b87e9100607041758231040e0ac4907410f815203dc64d810b021a043c7258081027a0c541d38e63053a0aa415182a71ca6395c7288e4f04f20ce403182491cb615a473086771cba36bc264911c849304f41d38e63054e)))) (q (q (ReplayFast.packedGroup 6 0x53d494c829b23210ee62608d73221a017c72a83b71cae53d417594731006254214bc13700e202348e58e4f1cbe396c6b986dd1cc60a4c237821f1c9a0a5c1638c8f21b90a5e6b986dd1cc6397c149846f043e39343728c9b027a0a5c3b5826f27e607b214bcd73052611bc10f8e4d027a39443e98e61074e52fc7a48e58827b0a5c9d641379cb60e9c6b98c9b097a0ee43b4813d08c21b743738e631cbe11c472782e929a610a433786850d02136472e84dd1cc21f4c72883e7026e1c5a26ccd73088e44348db914110ee33b427a8e590906152420c4471848e12f46b9829308de087c72682631ca207044fb446f9ae644346d84461858e04f2214d42921fe09f209ec3a70dba398c6b986e71cbe111c886931f097a017c01280710852393c1e88e4d1caa0edc72b813d031650a4a6c8e51288e4534a3944299ae6111c25e82931caa0edc72b818b0f5e397426e8e611b4e1dc48de887a87a3469456643b999360f441dc931e87a3091c1d384bd19361b7473186e50ed609941378e511c9a06fc4fb43b9877e39521d7c44724010e9ea4983af0dba398c1d38e4f0cae396c329845d08463974265808500d60a4c6b9805f004a01c488683b9052e474c16684e104c63984726821f037a00fc0c69143224a200c10382e529b10ee688683af0dba398c1d38e4f0cae396c329845d084639742658085052635cc72881c1041639641ec927925464c7c73082472532205c74b932c8417132c224820a875f0e9c72786530dba1b9c1618e631cbe0a4c32b8e5b08ba4434038950d1ae6017c1d7842309c239747308085244e395c3b881990fb2210c35a43b3a36a01e21d7c06b01ae00bc21f43a7a926194c9ae8e5100e21b74731829913c20df472d8d7305d21f4c73084dd0d410df614c802a867305340a54317a1ee085218ac28922850c4e189816e8613194c359410f9cb6393c1428065221a12f47938e6309be139472e8e61010a0f4c8f1911f004a01c40cb8e491ae64fec42d885d22161f1403d8429029a043a176c2ad038e4a4c72642e7a21a0a9414f82a71cae39447318195010653e2014ce5505ce394c14680830462038c1728307027a392472f8df701e60a6403884bd2a1a472c0148e6285cf0a3411680830462538407182e500d2017c0128071055a0b9c1118e551c9a53940e384bd05da0c5c03b83091cb2016418a4317897a01a401280390082396418ad315280239742638e5a85db0ebc3dd82ed10720c4e19b92ae8613110422287fd29d50bb601280710f7620e4907816f1c950b9e11894e105ca394c13c802500e210b472b82ed05ce3954183830905fa39249e2952526b50bb672b8e510112392c7bc833912890b9e11894e105ca09e4012833705b24abc41d883f229a44dc9e283171c9108c60a9936c83f728240798e5f0303395409ec2e5060e0c0417e8e4929c6395a087c2e5029503160ad814b0aaa158493640ab854e19ac4f040a987b22fe2053c2990cf900ae33894df042900666b9802b00325422015c02900e200ac14e91e080530094016801d005e023472e84c71cb619a422d90b6803300a40a980ab016a0094038806900d6393c72d88d90f9a0884263801905ca395c72e807b1b1a1e0c3e083ad01ba0eac3fc93331c960cdca73860b014d00ae6b98e53005212f403880d70056393c0548e57021e0df496082e5075e35cc01480b5097a01c464d8609018a392c8c987e3107e483c7288695137604de17e8e54821f395c1d78d730052054c05580b7199a3934335943721064c92062cc9b021d02a66b9802b1c9e00a464d878301520314087c6591cba131c72d867b0ace0852062c0710f0600a49998e4b014e0cdc21683aa815301c4960402b805201c446c87cd1caa0b9472b87831b1a0eac1dc833700564ccc72592c1014f02d44a98591030204ca015c07119364b044a985a1138d00a615382a91c9e1f3472b402599360e9c72d80291c9604440898025099e133426384c11cc6398472e8e5f0d261c5c3bf86190cb100960148e4b021e392405480f7004a04f473080a70056398c0fd80c51cbe47bc7298d7302a624b2062c0a7027a398411883a71cb6043ca888e488057029c09e8e61004a00a472580c51ca647bc72f802b1c9e02a41d38e5b0cae478c6d68d6f10b503161d38e5b0056393c32b813d1cc2029c118810f1c9202a47978189015d029e0158e4f074e396c0878e4901520b9c05382ed1cc6195ca798e5705360a847298e511e5e53c478d8e5f101221749a88c191cba428472c40a781aa00ac727813d1cc20e9c72d810f1c9203dc053910d04f2397c7298533053a0a5c09b8e631ca21f8c32b80c485db00ac727810f1c9202a407b82a90546395c728819505d6215a173c02b1c9e04f473080291c96043c72480a901ee16a472e808505ce0bb473182a91cae06548e142ed8052392c09e8e610b5239742c8802b1c9e0e9c72d865726a50b9e06a813d1cc2043c72480f7014e443413c8e5f1ca614cc09b87dd10ca0b9a015c02b0052392c089811114ed0b9e0148e4b074e396c2c885a91b3a3972015c02b0532394c13c810f1c920a9472b8195053e39440418314805700a472581130066007c012802b0062326c10982150cce2ec2118c025005601c406c910d01ae135c72f413d806204f472782e7054a541c09e8e4f05ce) (q (ReplayFast.packedGroup 6 0x397c8a6810f1cb2002422a8e5a821f01042249200818b1b6c0048e5b09aa01ac6b980ab0052393c110827900e206f40c893351ca207d432990a31cb201040878867229a200c03a80c52211043e09e80091cb613540fa8653087e0f340878e5d1cc601c40de80251b4216441058e61032605c4725420b8ad238aa0face630012396c26a807100d606f40c893351ca200a472780c701560a146b9822113e63c6a0dec10f1cba02140048e5b09aa031c03580ab0052393c1428d73044209e403881f51e4606f42b541f5815600a4727828504f2043c72e80851ae6017c06380091cb6088432990a31cb201042af8679224906f606380ab0052393c1428d73044209e402f802500e207d4893800705ca0bac89283391c91064672b81950332353a09ec00905d9043e0048e5b021e002472d8653087200a403880091cb601ac89980ab055a398c09e82ab1cae0f8404684d5018e393c1428279004a326c86094f31c9215942b493590f1a00dc01c813d1cae002472d80c7015609e40148e4f050a53cc72485691cc21dc40cc856507c213546b9822100be326c85c819112ba44920c8c02500e205340a582ff1ca904f60048e5b09aa031c03580ab0052393c13c8071266a394422d84230ca64dfc2af812f8aae39240cb8e60821f116c21140c78012396c035807129da398c0638e610986132472f8e5d08b244cc3628422818f256c004c009018e39242ad818d1cc1031e0c48008818b0b940128071029a04bca6a40678cae5412004c0ab0052393c14282790012398c2678248801353dc21280ab0052393c1428d73044209e40388e75021e111c2608e630012394404582a301ae019c72480c5120200aa062c195018e395a004c0291c9e35cc05582211cea398c212810f0012395c15480c5018e392493a80890321031e154802500e2326c0c781971c96398404480d70db224143b585a102e103160148e4f010613046b9844701560a1411082790057017c91940098052393c0e08083098235cc22380ab050a088413c805f246613046b98447015600a47278285044200ac103880922421eec9f78009251500ae0ca8428805302ac13c8d7300560a04153829f1cc6394409e8e5f098a031472d84470576393445f83091ae602ac13c802b053e39441528e57027a397c0628e5b088e0aec726802913bd0316062813d1cbe00ac1538e6301aa02ac13c8d73280219c472c842304163972062c02b054e398c055813d1cbe0a7c7288083054a395c14080c704f235cc22082bb1c9a0314a918441098a09e46b981bd0ca6277c14e81c700d235cc0128039008200dc72c840503e106f60de8296818b02ac22e8e5b06fa39646b980ab1caa09e401582a71cc60a7c72884410576393409e8e5f098a017c1e780c513be0c1c72480cf05cd03166b9805f004a01c464d86530cce2344062914105ce392209ec46502790bb622d8e5a857700fc11180790f8620a4a6e413d80560a7c153813d1cb619c4941842307ca1a8a09ec02b053e39441538e63027a133c1528e57015609e46b9805f05da0aec726437d9ae6088c72682ed838e4cba09ecd731cb2111409e802b053e394405582ad05da277c53c8e4c85db35cc015829f1ca20a940148e56853b4e548d6413d80560a7c9b8402b80d201c40158e5f2266397414e813d1cb50a760158e5f00d201c426a80d7005e19c422d9282827b00ac72f806900e2119c09e8e6109ae4ff436d869e827b00ac72f80ab0db6398c0c6828907a6131c04282791ae6017c8a1914108660a2413c8d7300be4aec3dd802500e2194c9aa8e4d286608c4a6c402b815635cc0158e5b098204f4329866b1cc60a240de82970446393445f86b2852f09e46b983af00720024020803f11a23964726885b0c9e071c41491a303dd06f66b987bb10a645aa09ec02b1cb602ac038821505da2782055ce53015604f41be8e4e827b526c72f8e53015601ac0388297027a131425f8e631cba0a7404680d6827b394c9af8e53074e04f4728828b2936397c8868d7300be06f409e8e510382395472983a7016a53d414d83b70dba0b34731824713ed0a5e09e8e51051635cc72a949b1cbe443472980ab074e017c25e84e109c6398473181bd2a52065c72441bd810627b209ecd73037a395410f8e4d2936397c8868e53015601ac02f807123a604f449b84e109b6138c1db8e591cc239747318e5708920214149818b214d06f6a4d8e5f221a394c055806b074e01c472a83b923a60a5c25e84e109b6138c7268e611cba398c0de808526d60a4c88583ef03e90ee672a949b1cbe443472980ab00d60e9c6b9805f00e23944041828b1e36200c88583e70772035c25e84e122c239841f7d5291d2e39221dcc08d077225621f3ce51010644346b9805f053a0a6c7318e5729ea53e21dcc6650cd21a8a14bd49b1cbe394c055806b1ae601c48e9893709b6396472e8137808211241f740ab8dce04dc72d83a71ae601c472f910d088e130414b8e5d236e450443b80ab1ca2022c8e58e4f0dba13d4731933f052611bc49b821f1c9902ae72d83a71ae6397c14b8e5d236e216c88583e70156393c145895107721ebc214c2e5199e3922055c22d052e04dc03880aa87cf08b414b8e5d1cb6397c09b807107ce393c055c2e901561a8a1f3c3a71ae646dc42a913d03820a2c3d786dd1cc6) (ReplayFast.packedGroup 6 0x236472940b585ca02d400b8e49001203646b9800f1c9a02f472f80f31ca6054c9c49432817b02ac72d84c329d102ae00b8e490982133c2668e5f0033398c00c8e60801f071c00480c1042a486c33585ab1cb50036006800f1c9e02ac057c42d002e392400480d9018235cc10c91011c9a088c72980f30ce2397c6e38e5a8157005c7248d7302a6005c7248189015502b60df91f2815700340078e4f0156005c724800901b235cc02f9125000a00fc8968e4d05ca04ba055c02501060204055400f802e39246b98153001d02ae72593451ca1003e007800901b202ac72980ad075a1efc007800901b235cc03a80bd000602ba056c00f001a005c72480ad031202ba05ec0171c5502be0558e53002e39245f48d72815b005c724800901b235cc0418081015a3944725890f222102ae007800d002e392400480d91ae606248888e5505ca0edc055808301023f5a055c0171c9200240c480d91ae6017c79e400f801a005c724800901b235cc02f8221043e394c7268e5501e60edc72f8153031202ac45487bb001e001488a40ab802e39240c48d7302a6020c0408fd90155003e00480d9018602f405d8d73004a326c95280771cb2111c32780591cb648643a8927907b215dc19991cd1255003600b8e49001203640618d7300be395c0ca800f1ca603cc72f8153001a393c1758f19015e3932006c00f1ca6003472b80139ae643fc726803f0012005c724815301e6397c0ca80d900be45a4a1481d11ca251cc8a69500801f00346b9800f044608840638e4d038e393a007c00901b235cc02f80171c92395c0ca800f2286200c3ef80c51c9e0bac0878013140103160068d73018a00fc726812f838e00240608212818b003400b8e491cae06546b9805f00120364007802500e2536489240679ae60104062400f801a395c00b8e49001203040418003001e39440338e4d0392031c06287bb2242043c6668e4e821f0bac10340c7801203046b982210426393a062c00901b235cc012807129b201d2033c00d002e392472b8d730446019c72782eb1281019ea85800d802e392472b81950012036405e8d73004a0b940338e4f018e020c042800d1ca239740e7810f1cb2500c72680c51cbe03cc72981530262443ca19410f818e003400182e5002e39240ca800901b235cc0878e5301e6397c224815326b601da087c0c70102392c00682e5002e39240ca8d73004a01c40a981310fc620fc18940c785ca005c7248195001203646b9805f22861f7c06280171c92002406c8d7300be00940388e5f01e6394c8cc94772551031600484e901ea06046b940af815622a48a1912d0f76200c0028013254a01dc1078e59088e194c93c8e5a815700240798e5f002e392406c8d73010600347288131126e42f472c87c12549019e00480171c9207dc72b80d9004a01c43a188ed0646392c014c2d902dd005e00480d91ae6017c0128071002e03cc72f80ab10a6019c01494d90462395472783030abe395c72d818b0522111c4eb4029818a393c05780670156002406c8d7300be39541818e5703160a44454808300523942033c00919ea005a014c0c51c9e35cc014821f1c9a002400b80f31cbe036449b8e59254a1f1443e80668053031472780af02860b9405591210012005c0798e5f01b235cc02f8029122e44248a68e5108ae395c0c5829129f222a473184bf0d7102be00b80091ae6031c72781fb0e7e02ba063d5190156214c004801701e6397c6b984471b5a4d7a057c0ab10a6002400b80f31cbe03046b98c9b03f6194c7d985651cb633d48d940ab90e6019e004801701e6397c6b9855f0ab6396c73084471b4d00a6004801701e6397c06c8d730abe156c72d8e61088e13040c6807b015605341488e5506f6395a00bd5191ca6031472782851ae6088405787bb10a6448401480c700ce082400b842e818f03d40044029815e1eec72980c51c9e0a146b984471cbe019c2ad80291cc102be72980c51c9e0f5c1428d73044213340c680ab801203646b9805f015e019c72f8447015503160128071196e46740a540aba466000c1d74029899a214c00480d91ae6017c2198011031a22a2004c0290012396c09780092a3100a60628e5f018e002472d806b015600a472782851ae6088413c802500e20644728813d1cb20104224810f235a08bc3dd8085001e194c8908e5d0846081c26d82e5266a395c1758e490b02052a09ec1911ca2022c0628e5f018e002472d806b015600a472782851ae609e402f807107b204f48a180851cba136c99a80d71cae0a8c35b80091cb6021472e84db24f104f60c88e510116031472f80091cb601ac0558071027a059c21f933501ae395c15186b682cf200c6b9805f015609e406380291c9e0a140048e5b09b6397404291850fce08842708e612696208415e83ad01aa064472880710326395c0de876d07524b6c172833706a6081c725801306be059a0dec0ab0052393c14282791ae6017c06380091cb6136c72e80850fb2210c27186b51cc5064e05580291c9e0a1413c8d7300be002472d84db1cba08842708e612696208447a4191818a397c06380091cb602ac0148e4f050a35cc110827900be01c404181c11e464d5c8a18653102e22748a6810f1cb20f6409e930b087e398c06a8dbd046a1ad41d6836f245a395a09ecd73015600a47278221018a))) (q (ReplayFast.packedGroup 6 0xd943b487630e9a235444088d104de1944868841b0926163c9c5929d02de034434086e7066a08548d3922f1429124e2c7848f8bd6188a137c97910f618ac2978769276e0d8c1b287670ec6193c91c826f03d225cc134833508fe4fcc99c842d120a123c24986db1d79241675b90332076385c808811b239123463ad85430ed21d9c3b183ed0926194491c800490f71a943ad876310f624142bc857b0afa278c5bb88d117262d741f987271c0d24161b286a512032e2447ac1b5169923c62ad929d259d23b652a8ba491d71cfc39a869090f70d9443d48e18bfa528ca0c873b253a1b2c4d748d1972a22fe35e94a290f715dc2b886a503ab2e245a681b7147101ae389806b262a07543e8869c85f3181417c4405880a16ca435c11102e9219e1ba88c28d6f1a9435b48638b7652f242dc189232517062e08f6c90af1c8c761447788ee52c241fc36328a920e624294fa86131e7c18448278982547a0c8c60b0321208e3c892c48c2f185c50d481d8bae44c240bc5cd2951204e06d943090230b1c902406980d24ff2402c325281120062e792d08ffb1ceca3c47ef80fe441a3f6c0f128f91fae1c79056892b170424a47e98b9a3dca3f3c5d120951f8e1b292e28fc31d0c8e347dd8b763fc21f1c3d907c6153a271c69b0d42138c6bb47d786c23f2a3e9c71917090eee02a90ec876b0ed41dd876a8f9b06643b887d68f7f4f3c83047af854a08623d6c5c307f24b623d5c7190ff64d8445786ef13591e6e80293608f1b1cc49f3477f88ba1f423bdc6a726c1180630091f088df0b1c23792e28e6f4d741ab46d58ab60c8a362c6fd05e508ee11d835c8d7316fc0b290368d6f171c7b346b58c4e39da358c4df23711a8e3a88d908cfb1c6c31386a5216626b233dc1612715081639182048cf31e742ea8f348cef3e2c914410f86ca1e7c08741f380b207ca337c419083e014c85646559dc63852301c07f00be036c6fa414ba2ae052a2f4c5e901ae180ca2645e98c021b4473745ab8e361c74616456d8d5252821f3c54d07cd15ae041914e8ad3015c8ef4567a57224fa18ed4b32519076612181d8862f0c7418f82a5062d15967b481531bd115560b2942e8a67189c78944f58eae0b4440344ed8bfa138629792e089b31894377939f0d3911c60558711283d11be0f6918d03e1118683c86a088b7170c7d344578982371a22ac52908f64c042a7443989da177c7bd40a78c5602ac9ce896f00a209ac053442fa7a2233c363442d8cd6506a214c6d50f09109e87088f7106a2234894833c880b05bc0ba819f0b590fbe71884871c5d0f5e2348f9287870f0c1eb8ac287cf015c74d841e87cb2d541fc8b5687af2ad41e183f315710f0e49c8ab487732de408d8a3a874f1e844e3437d8d7a284a1bdd2230f110d7e1b58375180d0d0e269848086730ebc26093c08667017c110828522490c563fd86f50c810c4e1b1823f05c23b32184c36528b90bb649791fa85d3013c04f42e78f3a1daa15dc6bd05571cec87242a38cfe0a76355861a852f1a8413e84df227109e601a8245054612aa124c47b24cd08d631c80aa83df00c400f81ee84631d5c9b0422f834a1412107c23f06c609f2105d45b241908263ce9094840b1e7498641fb97022a3c5748a0d170507d635d93ec83a31b0492741cf88261d3a0dfc6f5213106f63b084ba832306f48dc8191037b1c9c5c341918d8606420c9c6ed1f6906463948c670e521cac5e885f30f263b4c5f9926f06d215c462c86f30de217243a688d5106a220419e81790a7d0606019842682cf046c5b9414588ba19c4211413d86c20f12098c19f02ed04be79f869c821f0b1c1e140c78e3e1cdc3cd8f59063a0f0c1749254818b4b94a1d869a817b1aa448640b78d5202442e5881c816b08fc35040af806e02b631c8243015711ec35040a7813a03c486c40718e261c2c18d4067898606644544025829a048c8d34019820a05c200bc0e90629004e5208a4706e20dd4524400f81d649da006c0532629002623a92aa800b0034172800f1c9e005c72480050012004c87f8e4d29b653fa009c00500260022006c00500120034009ce5301ea0a24a82400d801e393c00280171c9200240098e57001a3944a6d8e4d038e029a006c0131cae003c727800d002e39246b981530012036401281cf268a392c8918039007e393413181ea802700240798e5f001e393c00680171c9235cc0a98005016e02cc06c829529fa398c03a87bb2a2a0d0a007c00f00090036002800d1c9e003e14282930409003600280b7001202ec6b98071001a395c14395031ca6397c0c08012801b001405b80ae800b001405e8e531ae608840078e4e800b003405e800901ea006472e80ab1cb6005c7248d73015a393c00287bb0fb6448428a84230ca6532c0994019802e392426584c9003100160568e4f002e39246b98153017a002407a8e53016a00340558e5b01b201d403380051cb2428c329950f288902b605a800901823f7400b8e491ae6054c05e8e53016a002406c80c100e250cc3dd87c3102220a40628e5112aa02b472b40c58f8620a43dd8863017a394c05a800d0156396c00480d92106424c3298e63028a23d41d68e57238a1db4358400f817a394c0068d73001e332a05ec00d00120304038950d26bd02d600682e5016a393c05e80171c9200246b98e5f01e6) (q (ReplayFast.packedGroup 6 0x37fc249494386c60d941768b5306c60bb4466494186ca245a49cc8330de64d32497c36f26d24d322bfc365125e16042bf49378e522f62497c52f0ed216b41b1929d0ade0f8426d816106ca0bb4035876721720b3c495874d11aa20d438c892f171e2d042e29382925f1cd459c934d169524ae1b2826f122f2e34482c1b516a11d3e1b5942e8e6b171482146878b8a3ed2137c3630af60bb41b1826f0aea01ac1b2868717de2ccc5a08b3516721d4c39a868f16611a1e2ba8f8f0eae1a1c0d681b50d1b160c51b4687968a2d2c5a3871d119222c439a8b430d1a1a1c5a68533169d1cd638e83f309de3b440bf893c8aff15fc7928b4a8aff06bc23bc1b5145909be347826e86431c4c18b426f8af615d439a852f0ed24edc1b1876725c2507c23d85db0bfe2fc40b783210e2e007c315924b12de09b404c81d10d3d04562e48c0e80d701ac34784770bb60d8c176826f06ca04542bf467588c6436208ac06b08ee17fc1b181150e8614bc1b28767283e1d3c94e8bf117c20c5a2fdd28d217101ae2fd867508ee17fc1b181150ece01ac2c1874f0d2101ae3b483630bf611dc47885ff0bd604543a1806b0a5e163c1b187670ea21a0c18b8bf1283d1d3e2978631283e2fc44dd45fb8e9e11dc3b4836311e217fc2fd85eb022a0bb43a1826f0a5e2dbc341836506c61da43b387630ea2176c19083170e260b6c48294c524ae4e32482c0c125024e923a7c74f0cea23863a286908e9f11dc3b483630bb60454176826f0a5e0d943b3863118de101423d8b451666244c5b8467588ee1da41b1811505da09bc1b287670d1219d4297847b0c5631bc20246758bb615fe5a28b3316e2244c5b744778afe045429783630ed24b3c94e85ad25e611dc0a283188aff11dc08a83630ed24b3c94e87430cea15fc34189ae8ceb0d945f0852f0ed216b423d8363259e4a74979874306ca1d8c4d786bb26e219541328bf10dd60cd42be906e8cab1d9c33a832288ef045429783630ed24b3c94e92f30b5a1d9c0ce8bf108ba42ea176c52f0ed21d9c3b185fd2946241434985ac822b0d8c1b287690ec604542fe88e1129504563a7836506c601ac08a83a308ee2cb41b782ed036a2c92176cb210af615f4091832f05da28a223bc74f06ca0d8c08a84770caa06b40da8a3f0afa2e3a466c1b5171d11de3a784770b0615f443dc1b5171911de3a7836506c601ac08a836b0746048c43d857b147a11dc5bd487b8e9e3c940da874f86ca1d3c5a885830af628b40d78b4a8e9f0d9458d8b5306c6045432ac72f06ea1da447987470bb623549678835131d11de19782ed82363ca208acb2f022a08460da8b38822b15f4066c1ad145501ae2ba865513f61da41b185730a5e1d9c3b1874f00d617f4a0c8905253a19cc979406b86ca1d3c1b188cd019a1d9c3b4865508ee21ec3a1852f276e01ac17681cf11e200dc8e6894f063e04541088e9c85db1da41b186550a5e11ec176406b8ae601ac34848cd8aee0d9419a474f86ca0cb41b183650ec6245c32a876908f60e8c29793010b5a16cc3a785770aae4a748d38013119a41447bf904f1c2a12b426380e31b8e414a48bc5fd2832238639d8789033a0dea466c3a300263ca40bf8eb490f71d0c29782db21ee23c418f465586ca09bc2b8864b968a0a360da8b6880d715dc035410985220a34801406b86ca09bc08484110ec61da41b185750ae6238420584170a5e4edc3b3806b0bb618ac5b88b6f11e62d141b78371137e2e7a035c76906c623c42b98ddf0ed24b3c400836311e2042420584170ae614bc3b3864b0ade1c5c088806a8c971da41b28571021215341b188f1082215d41378743065e469c52881b514d1042629787690a9e15dc325870b0ab20422325c7690ae60d8c2ba852f0a9e15c42bb88f1276e195431489af0bf617fc32546558ece3804a20464b86ca1d9c389862f0c5219343258335062d192e1b2832f119a085c8e782a7a45e285a137c7630ed20d8c43d826f0aea15cc470852f276e0d943b382a70ae2153c9bc857711e2105c3258655065e0e8c3278681142e469c0098e151fca088c10f90391412403a32ad339066a0332153c7630ed20d8c43d826f0aea15cc470852f276e1d9c17685710aee23c42a688cd03020a9c3158e0126710a9e1b2832f06c60e8c3408423054e29c45d38e15209e1954826844514c50a9e1b28bdb0e8e234c4158a7106c60d9450b8917036a06bc1538a4e922f2d2c5928b8b23ba2ce2153c75b0ed213bc7bd862b0bb604267008109023d086e841821b054e4fca137c87b0d1221ec3ad836306ca09bc5a88a950d161d8c3b387690c5624145cd8b3f06de2d843408b970e5a245c2ed85eb171a13bc9884917972e2cfc1b7852f259e16b40b0929d08464bcc595942f26fa4772137c7630ece1da41b1887b0c5624142c883650d1609bc5a38b7d166a26144c0868106de2de446288f309a21abc0da818d036202e2489c36f11e5243e22e856e920b14bc2fe894b0e761e24756819d17e109be43d836306ca1da43b1826f0e9a235446988dd106a220484588a71209243647889ae920b1a0445f8905259e26cc0b0929d065a15f4486890f16722e3c4638b24921f0fcc9e68fd4921b2cc45b188c7163924163ad85db0bd6124c7d388d1836a2d0a249cb39169627fc5c7426f82460d8c241887b0c56) (ReplayFast.packedGroup 6 0xd8c11f827a949f022c6bc4351833a0d445f84967888e259a524c72324b5291e1b083569483421c8468e709437108c34f4a17a0862e32500ca9713e7078457949e18e161a724ebc7530cf9273e8e693b2937f068493d91189367100c3f349a7a17e48724c7c03d01c6055403a498781060a0c8a14981847e4fca07dc4b701f612ca4bbc97718a21aa458a49778d4e1a9458549598dba4fca444c62713591ec623d92aa82770b7409d42ed8eaa1d5c59b40cd82ca1d3a035c36506c601ac1768735019a084403582ed02ca03345bf836506c606d439acb4902ca2cba176c2ed019a01ac1b2888911821cd42c187b08e6b160c2ed88c112b228d42ee89410e6925660db88c092831af478f488985da03340358365111223065a581ad0d19222634786890aea24040da8b49168641ec5a3411382ea05cc73481130066034c21f856e90ff160c51742ed819a0bb44a0433d906a223419e86ff11811fce0cf81728f6306bc516454188ce5142246c26d04ea194498286a085f31cec1ec82f9087d122602291350f610db65518bec85db03341b1836505da2ce40da8b2e85db0334035848912ee2dfc4c08b7505da21fc76b42ed8ed20d8c03580cd09120d944ac8977169626041768b7f16ea14740b28fb10e32222c95f859708ce176c1b688d50fe24e0c0c1808f091a12e45b4436da1e245945c58d89171d0bb65bf8b750a3a05944c88fb107da150443f8889110e222c3f988dd257e165c0c184c9011e261c4c7817502ca3b9c0d8814d02b6421c176836d1d91263e00f80330b021d1c20f87291bf1261e0d88165029a431c081810502ba421c1768f5306db0db46fb497780d60d944bb81b5169125de4ac836509121d8c0b281b512ee26045a38ed721c6402a4c0c57712b125de0da85db0bba2d4c39d878906d20bb42bb8b4692b303341b2895908ef11dc51b4959819a0d940d781ad1695218e3948b828cab1b2c95545bb86de16ea244c655019a1d1443184890b1d21ae4358173033a4ba2244c0cd0caa01ac1b286730912244e5ba87ab836a2d1a339cb49036a2dfa244c51d019a218c3d5806b1f6226043ab87690ece05943398b5b1f6a1d3446a8881111a24a495f859707da12241fb84670bb62da45c484b3097209d432887110e2618b427f90b925e919ce4c0816506ca19cc3a688d5111a1f742bf467390c61eac3a189810ec61d3446a8835111a4afc80584670bb61e243c28369067e08b436886a10e2219cc97a48639226033432a858110c60d945a381b71465244e06686550b02218c1b2811b08ed218e5ba811b146d1eae4ac8365019a263a32ac0cd12b20d944c7876906ca0d8c03580cd022e26042b985270a9e1eac20388630e8621ac0b98e6901a6067c90a819d0caa10fa431c7690ae625e429381cf0a9e101c48991cd12b6218c4de4913811602344c59267132625dc48989a692b7473401b863913791eae3b4836506c601ac066811712b2261c2bb85270a9e15cc3d5841d003e014c0ba874506ca0cd474147ab86ca26043ab80cd00d63ec43b481170ae60d8c4ac898712b62d0c5a287ab1699256e08b87690a4e153c1ed83df0d4209b41b1806b006605d43b38743237e03344c0857712b626ca3d5c6a50f5526ce08b8e8305f63a141b78a3f035e2e3a4adc3df12b5261e2b989790a4e153c9bc8417131e4e5c4c3498f964a06d458d49878a4e47344de8f4725aa218c0b980d3033e10fc90a492192421702489c5dd122526061b28363130125661b2836312b2260659780cd04212576206939c92b301ac1b28959169205944ae49738bba16ea4aec72b0e8e235441a942f118e0da415d8b5292b71af475890a10d3525661b58959106a05e4a17495991aa421a4aac4df09012546233869e929f1a245c0494b84420f0a4a4c165170925167b08b7c928715c4091491b84721a7a431c7131c6917ce11693708b7705942df8426819b15f40664493a1a2431a1dcc0db270d059e0b38a3484df199493c40cd819a09bc2bd857100d60d8c12381ad146a28cc5158a3d0b760dbc0b284270bc61784393836f12361d1c46281b111aa20d49a6833f05aa0a3c2b540cd84de15c42bc857b00d60d8c3b48763019a06b451940cd8b9203344a489171ec2046c4c3873b0be61e143c48a35145628bc154836902ca0ee4249839f145250bc42490868773147429e888711ba43c436583b889270fcc51884fd0c45033606687350e7617cc3c48369092606b451e4735835a28fa249c2ed035a28d2176ced702ca21fc443883311ba4b4c19e426f8ae215ec035836504de1d8c2b8857b16922d4c5a38b51145a1cec2f9878510c6221c46e90f10d962d3a137c36516922d1c5a88a2d0236457a035c36306ca01ac13784930e6a15c41768b53128617245a34943a0862d4239ac735092615f41b182ed00d615c40d68a3f1e4228ca39ac26f06c6124c2b8857d27160d9419a8734922f28f408d8b7a8e6b048c94e91a71479124e1b2826f00d6245c4a1873512860d941b1826f09261d0c48b873f17162ce45929467152124ae59788c71635124e1b2836309260bb443dcb8f0aff06d45a9449384de0d942498b5104de21ea249c49300d61cd2249c49306ca2d2a249c7690a5e15fc2d785db06ca0d8c17681b5092515fe035857f0bb624ac4a190430b8a0d941b182ed0927)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe6c61880d69107172428687fb11062d6476b85831601293e7178bff0c421ccc38f87910d7a22fc4118a4f1e3e0d146cb4a4f8f2222fc2ec876a923b24745274b9f923a2e7a234c91d08d12e8e48e8ba292b724744ad43bb923a0eea3ebc91d0fad273e48e89ce89c7247427145e9923a17a2230c91d08c118ce48e86328c6b247431a41d1923a0742217c91d085d398648e9132801b24740064e5f923a500a5f3c91d17cd397648e94ae9cb72474a564bb1923a2ec272cc91d25a9395e48e94c49c8324747204e55923a3f4a15fc91d057d394e48e93d08d8f24743634e51923a4c52727c91d2671393648e8f9089fb247427e4e4b923a473227dc91d09f538d648e8fc69bff24747e54dc7923a474a61dc91d2669276e48e89da987324748e74c35923a42ba607c91d21b9035e48e80d6806f247401b452d923a14b25ffcb61123a188439d8c570ffa38bc3c885ab181e2d742e48bff0d4e1af49c088230736035c618c50f0dd60b245714c0f8c4216ac7fd8b5d17fe1a945aa4bb78d7a08fc5db4c0586d20aaa5ffc50d0ff6235c84390f1036a2ee48cf8c3a976f365c3c24b01823628ba52bc637209127261fc8a568f5b17f43d649418d7a11ec124892503ae1c2c486c2a1104521fe3538b008f5b3624398c73b1219188661f86208e031af42f788451b1647e4386873d27e24c74a0e46b9a41216c2058c5c707f21eb437786f1142202c2310cb571662188435c837d0b562d743418b590af61cc4544851d0a1a1c045af4731977206bc2c18a448d73188435c8b5b035e21fa380c62705a21cc40ff89c920c61c0235cc6210e661c7c6ff85d5241a4f4c1b38941123a23a428587910bf2473c9b1462196ae18845ff85ab0a1a38bc1a386b9186630dc58186a70ff6235c8788c350d86284c8438bb68d732d842d58bff0c422cc471783470a3a2d74602837d0d7130163958ae30d4e303a35cc50d15ea1a9c7bb86b911aa1af42ed90f11c95300e48e8cbb058e1af47248911218a143c27f84a127a2371c34d4bff96ae2cc47178621068e2ffc5fe81b518612ffe2d5850d0a3a30e471a8c0515ee2ffc35394a10d7223542ed8c029c6b38d435381b5160938d65b0851d0a1a1fec46b90f1036a38d2725c7911b121e1439e8bbc9c6b143461d90250d7130e660081b5187118866ff891d0f221af49c08e491c9638d4375850f0942499c34d862104721c2c5f381a51045392e035876a9c9324749c086bd0f221c0c382802710461e149f8940d0dd6069415091b0980736248788c029c6f51443484e35923a0b243488d890a0a51449b884dd290d38c631893bc9c5f1af48dc4e2d88ce4a1a715c22d0d3913d627a863d125137fe6ff8b549c0f0a840eb8db3287137fe5ab8df916ba171c35e8df51662381c6ff8b589c0f0fe43528e3716bd37fe28e8f1f0bb622ac44593d49b2f499c6cb93f09bf31a446fac91d1b1214140d286c30e721e44318945126e251948528db309024cd473593bd0616008c16481e50ece46bc3754ddf8c625144a3290a5090200d47b74dc78e16208a6dec6b7273136ce38692df0b4e49aa6d8c365079530be3158721124a36c438686d9185d36c648e847b0c561a84121941f1b5e2fcc1a68415081252aa057cbf3080e104c0574d8d8e260b646c6869c97e72474a0f816b25c211ec2e8928721b2143c5f981d104821a7a6d7c91d283e05b4970847b06a6118434f90af0a1e025c6aa4da9847e3e8c05a4da5882e27ac2a74da1814a241c028939c8a1b1d4c2868b629b3b19bc86c4c2f923a4e5c31586f9185e029a286c50d187f1e4445f4c2f815610541218349173d309e6178c27187d362e2e685ef0e221c2c2d68693108910762e685ef0d7a47dc9f88845068a1c0c90640af923a1074a0f816d015d35e638b8ab7923a41e24ecc6cb27d921162f7932a8df317443b5450d8eaa14346188d8b036a2ff2286c73b0f2635e428686f90bee49aa37cc91d0eaa367461b87931b162ff44ec8d790df21bb435e88230d062adc1b48397073630d45db80d703fe29dc17982ad1089367648e87930eaa362c5fe89d91af21bb435e882306d20e6c06b8f8114ed365e31b940e9b171cec6bc83871045082e7df870306c2362c0b6816b041535e63ab8b309aef0d4c0b943ef87de360a6b9c4452045353e1e783fc92f30f3c89f491d92f216042bc891c99eb08746404ccf86620f020a7c153029e31da666cf091b2e087c77b4ccb8b9a0b9a65bc5cf25f532863b086ea993f44843dd93ee8857130421545eb8bd626ba64ec75527ad1eb635287ac99371a943138f0e991f323c7f44c999fd23f3c647c6571fdd319e2df938298b3249438892e09833090c1ae4c0f9f620bb49b04a9f8e521cac54f4bfb8d761a425fcc2d116492fce27f850f29892fbe3a88fda97db0e7c467442f885e4f4415547b786d64f9c3db90f097b32f6476f4be182f605e40024bd982fe05e473d4bd180d609fa58ac3a11cde0eaa4e6cb1502690046a64801113992e9e03f80851d15169e2d384dd25bd2e9675f817b1f892e8e81f9270973f1c5c234c5370a6a00da1ebc46907ae39cc2488fa0962b133ca8e4b0b927e431c3284ab989624ad255ac0b509be4b2253cc05103e129de28b86ea94e71d4c3ab8bfa94e30704145823294d3061c0c48da894ab18e411e869c94a3) (ReplayFast.packedGroup 6 0x1baa602c2ad0dba30141d84f5183fe2d3a792c2211e493d3e54381e115c139d673a8b8e9e931e4496646058c0e1812745c32528bd398e2e68e8a81fb1d1407e4d8b870e398a20ecd8b083929de3ce8a768f6f1ca43db41bf8dda06fa1e8c2c707a1115e07184569aef06746bb4da98a1642a25d3c3631b5117e63c985f8903b02045d3452b8a56207214bc2970d39031e19380c6862b1c6c18a4f3d80be4492199c0e5066502f62e580bc9cbb021c72e4339888e0ce20dfc759037d11562e884549d8b03a4a3f400f831a003a72dc28323551e9614987a48fdf3b143f7435b86b6396a72acfc91ca93cd63ce92cc9e5f16fc5b34a6787ee0fd453349db87360e644ed4f278ec609da792c28527753c8e30392209e4305ac78e85b10e2a4d3a78ec16b0b65365e1b28d9710213b8628a82cb01e939f673e8ee0919f0e6c467492b8e563d3a39ac73512552b062e585c515811f3626887cc867b0d8419e4bc38b92172c5e14e9b8b923a6a78dc165068130f628694a11879212642494569e3303c413d4f1381e23b92787c57706613c2629385cf0b5a16cc5ef85ff17e13b9e39387748f371e6c771c6f70a793b7e54c87749da70eac1e34ecd86c63b266cb82769d874fcc92386d109013afe04c84b69d770afc1b283c69d3b17242e28b74935f17f42e789ae873b0e7436490c89d37172c55e4ac78e264ba2540cac715013a2e2f886229d0b1c843158c6e9d0706943044c0998121aa457d4e7b81ea074273acb3906de2d2a097d35d025d381e35f90de9bf3085479f8964827f0c941c5813f0631373e3548ae29b2f3b9413d4c33882e30b672589bc9857303c1e34c298a1e13fc06b45f98e7a0e7c2fc8788984b1a9c1184c218d4a4faa39bc2d90e6d307e2e6876a8e6f1cdc8044c1d83ae1a7a603ccb7285624c2600c7110b592ff629785ff24292fae05f80c30c1111be1b2846e97cf0e7c1ce8bc097bf1c8c29487169783140428a80d697770e4c1ca80d6977317446aa85ad012e11a25dac27714f209ea5d9c50301ad2ea60139118960b1c9c2dc85dd203919de294867694e31d5c7bb413d870204f233bc7230ced286e3a9908e93c30e2c06b497386c64f7a461cb590bba2d6a40cce711efa463a31ac5310c6920562e485cb18390cf67268e5482c70dd49df85dd02ca0cf447b40fd8e32143407e8b1d031e058c40a8b3116ba206418488c312e639ac47249738d4e2b8a40ccb5906ea1e7c38c850d12e62ef435286a718422c141b28a48902b15c40b1c18f163a1cac8b288d511a620d44158b3106ea0b446e788c526ee0bcc2ed88c728ae04ac0b1881913c220542e485c5185520560cb850d1eee29c440a87df229605342c749e1906a515c11688c70d5630cc297937113c2286c2b74819a2ca235441a9457118e05940b082d111a620ac395837505e6373c46284d126ee065c2ed860b16ba20642e692ce903314343678f7714e2179444f8818973b1f740bc8ed689eb147427a40fd81fa15c4520cb43046706d45ad418f871a2d8a08ac6a51ba503f61c6835f173a1cac07e874711aa234c41a882b176605345da8bb905a2231ca2b929728420bcc0c781c105162ea4520872b0e8e235428681151eee08cc8b1921c97732f7c0da8bea976b301c0da8c3c9767163c07ecb9d071a15f407e4ba9a2ca237c42588f3118a134446a850d185a3004a2583b105eb09340d8856a81fb1cac1af8ba922ca23cc46288d511a6237c26888351056212c5d982d1118e515c17a82f3010203f41458bb522ea06b44964bb582c205949c58bfc97672f7c0d68a4a9753301c0d68a64973b0e341af8bc117762e745d48bb50e4e23cc2e485db046206d43528bb90cf22eca520c2d1210e373c520937711aa237c26888351096515c9a6917505062f9a461c375211620cc46185db285e05844984be781d244ba5dec1650b7e2c0a583c7a107952c0e4728833118d2a8e9c188d48d9f17242df8c2886db1b3436780d686bf0db45d4836d06be2f7a1b6c36d06d62a8c5e043b590460e3c1c886bd0f221c8c2eb87ad076a2f9a2d5c7910d7a381c411438d8b5615d41c64ab3976630940ff8ab290ff0a846cb438d871a2d823d6c2cb21cd0e362d58e730f5a0e1c3918dd90b6e0d841c68505160e14349ba87190a1a3d445de47ad9ce61e442d58b5d0f5a1a9c3528df9183e21fc4a08b02983f0c241b28a49183d37e65ae87ad0d4e2b8c2c88e730b561e441b28a491bf11eb673a85ab16b2173c3d64e759ce639d41c6c38d17fd39d65988b5d0e3214340b285bf163a2394419942f06d2141478e8b5e98474df419d4b078f2216ac524945d160e2edc43f4b078f2216aca2e8a4918461aa45838bb78e762eda739ce730aee16aa619c165186539ce7398a2e976f1e445db4e73835a2d0a703ce071b2d39ae2e28b5a9b0f172c2e28c208e6317f439846058c0a035a4f7ce6b13de121c2428eb693df41642488eba87df0fbc4f784850922361a735cebd20ce122c82d4e63871a52dc72944298e7618142144c31834215ba310cf5716bd16ae2d58621070e30c43998822986318842d5838717ff14143484a4f859610be3fe842e841717bc10545ab8b562d5a45fc0ef014516ae2d58b42910722d440790808b57293c5ff8791117e1ff431087330b562d7444186a718ae1e4435e93811046)) (q (ReplayFast.packedGroup 6 0x3bb43a48abd245e3b5637286dd175532ae9ce8745065a2c4c62489071b6a1e745d586dd195648bc74d874899572c4c9ce879d17561b743a2832d18922f6c3a388d5110236d41f6922f157b2af455fc6a914e92af655e8929157d312635e879129462eaa589c7450e424e5c9ce840b082e3b742948907065a2c4c3878e3506ce51742a686d927e650fc0688bf1175d2c4e9cb862b273a102c20b8edd0ae2173c5ef8b1303b200dc2ac8ed4962736d43a2832d06ce51742bb82a78dca0a9a3a4c74920861d546558c4901222c4a76ec571273a102c2bb8db50e8a0cb476e8481263e0a9a76ecdb50e8a0cb497286dd054d31869ce840b0d7a1e44a0892e4989f3b8c45e449b8b96126a5fac5db0b3e2fd2609c6d90dca4b94982827e97eb186c35592e495634c149724aa191be212c46a883515422aa476e8ab097a7237c42588d5106a2f4c5fa8edd182507666da81d8818b106c0624c11982206d46304be38c561c8420d8fc912b226ec9844baba5ca2b0c375931f21bd2b0e36d90a125c92a9e3d08c1e954b24a45d5837506e214f45f1851b25dd29ee5528929154d27de35286a714f507e61ba916511a620ac46a8835118a23cc268872728ce0b44a2b82f3045a07e49b889f70d52313a2d7c5cd0b5d2566991895894fb29f43548ac2a0af4e8c7f25051a7e64b9412280d521bd412e11e8296a09329dc06b5037987240da822c5110d2140ee0ad856e958b108c985869e94ff2b140488a7ea06f1af43c886eb17821a42819c47501ad40c612d90ef1fc140ae5218170a04b22f4416944e90ff1af43c8873b05763f5c43f8784a0471af4488501f8dd6141c34846d78f2a0e3c36b42c181820b041508ec904f612bc3754c5f8e721b2c32a8c5f2189402e0f08ec699370fe464d4e0f978237ea0e9c2172852074c9f8490d8d7a499c34d870b121938263c886bd0c564fcc9728e0908fa03049c6868b0a3138264f293030489317e2cf8e6e87230e440b747eb8fd62792626cc5f07f231326d1ce0f1b46382227ec4fd21593ff62978eac9ff71054328490d921a3f5a613cbcd184d36de6db8fc882e7034c0b94ff18e36484a7ebc7910d7a3f5c41143eb87d600da369c6a10d361b4c4f2478b9d860f6c923437b8ab60dea0bbd31702ee067c3c54fef8d3a1a7c31b84809fbb05cc0ce819f0f113f6e368869a9fb3529c027820e9faf49743c243af807e0eba7e1c481287a3f0a7e9c62525ad2c5e0e8869c87d711a41f54b0d961a2c5a7e6c03708fe11823bec791281e12048fb80d30ef93dfe3128fc89da3189c32e4ca19da23f22629c5c91efd16ae3c886bd0e7630fc2d54bad8f221af42d5c5ab0f092ab6352875c86d70dac5568bac962f314c3548b1698a31fec3cd8c5095f31a943538af8896732842594fcb8bb61aac62c47d58e2224921f7c357181a0ea21ebc7d507de05441eb4c0d86ae06741ae4bc7978e30327a2c423244a1a6a768c03108093abe28590a9299e03ea52fc4231f96296601a8fcc939329644e48a5e982f4c6c2ad893097ef03d406b4bd781aa3aba29dc8c91da23d14458853a84f318dc13c8fa286d72fdc60b836b17ad3f3631b8fc898c71efc1af4c5b8ea640c2628c7530eaa316a1f5c47f07d53116a528276979b31146288c62975717245d0cbcd17560dbc1b88ba098a30fcc1fb8c50988b0fd41fb8c4494d71a9c5354c15835e06b460a452d8e2252d42964a6f8c4e3b1a529ca6f036a294a763c71b1d8d3f2e21f930b0846035460e4fc9a4b21a6a062ce5124b203127e3c0330b9e11fc2024fc58cd61a727e1c6d10f153ece252876a9f4f1cec36890cc9f4711e43504c5d89ba1a7a625c47d253d310e62e83f318952b2e1fa83f718852b2656585dd15913e8632786909f3b06941d54a65817e0eaa52ec4451ff918ce39f86330cfd296e52d8a650bba2972711c5590e2d1b8607586e097b32f649ed4a4d8cca29326e4ce231b92111422490709c4741b4711844720d53d0e31886349dd727d49ed84451d0f3a1c77580048c6b38fc31a80369e77108c98592e49e734f2c79d84451e8538e626684c31c71368e224844720891ffe9e38da28fab1f543ff8f389c7718c442b4d959b2608746ca4e338066107a714c6bb1c612f665ec821f1cf938962e58f769b9338942218e289b6f502c2404db5a85210b49f94a4b949637a2127cdb51b92093c6db4a638ba626da530d37127e61a42525d013088e405a2a2ce330a8a38ea522c057083d286650c8a6114c6292c522946714c937ce1428df29c2f12849d54e0b9fd2111c7f64df381ca08846f7c2bd233601d26f6d03d207611147024de19ae637b2567d043159d37766ee8de10886376a6f6cdf31bda110c6f74d739ae61124223901e9ae735cc8154e099c12110c70541b981c606e26e4c449088a3e723dfc7bf1c2e372470e4f9380e60f0a70bd3c30886385a7c8c0d522911c7638e88c911620fdc32086fb1e89396672c8c2c916f22dc3a34f81946216f451a4f7f8b7e316a797c5cb1e5d3de62df8b869ee717242df8b729edb17245be4bb1a65218cc5d84f6784463cf218ac74711aa235c456831489eb220427a4c578eae4dd2467c06b119e09f6045808704f9233e035873b0ffa233c62b8c392902035a7b0ce9d26e93d763458a388fcf10243f34aff835e2bfa7acca092836) (q (ReplayFast.packedGroup 6 0xf523f2c6810c564c0c09780130f424e743cd876906c20ef43f243d59d362afc1ea47e5a73a4c0c3158fc926121a2c3408be30e1e0bfc2f5479b8e421e843158aa70f3625649848fc88f370b6420ec3811e0e39a48ca42f785a20d02118c22d27e507165888b0e80732dd45b48b5b07e64e42009c2310072004c590415183fe3a42009c681046200e45e5874711aa21b4981821700264e74315868b07da2a744838f45151a2de47868b6516ae2b9c0ff86a90122127475384471af500e6340803916521ca458f823117864c0c009939d0d160fb454e8b1d15ba1aa43a3904311aa2cb4436841d093a13bc59240398462004c3a2872b0f361d1c46a88db11a6237444088bb114e2a944158f0d0d024c0c10b939d0c561a2c1f690d1153a150c29e8929157e2a8455486fb0dfe147c29081ff1cee0bdc355869b27e639441168039038a05340a883311bd1071641582f328261f9444f88ef15562b944be923f03ba0712555c6a908b62baa552c72b0f361d1c46a888104623c34009939d07da2a742a1811b15492aa657786a916d92a9655286a90afa28c2552c57d11c52a866e78b548f3708c4786872b0e8e2354440939d07da1e6a54ec79f06ca0b1c43f87e3102208e495a87ed017e408c76947258afa0cc220ec62b0f3e1af43a487250d360b1c99183e9083a0e1c7e14a7b86d2501250cd383166908c63458a19002608c43a28811058e50a4787922e943315c4118801315222a2454584ef0f3e0b1c1848a8f160a2a8454b47498d7a4fca118ca190ae2004c7c7823115c62bac57284ef14f62aaa118ca190ae2004c38c8aa50e9a23541188b1f163a1aa42778aa9294108c62b88a19154a1d3446a8f8f002608c43a48a9d09de2aae7da8aa98e424e743738549077e350a118ca190462004c39086a90d0218ac9ce8db51e8a2d545b686e703fe292c2a483be954b3e3c009899316d21aa48218a4f171d2a869ce86bd25ca30fc9844a1994f615c43a4857114f6004c3a688d514322a767c787192706410c599878b16e1286638c8721002615c453d874d11aa235c55088dd114e236c42f8f8f046213bc22d85db117a286454e8d0895433e3c5b49383193a2ce45bf8a9f8b9e376254ed39d1b6a28641f68451043e403253dc2310ae2004c53d8aeb035e15dc50f4a7ba73a1c843548b1f14f615246ec4a7b8d022db43908b3328ce16ac5b84231802615c43408a9f04612866837879f0e4218ac9ce940d1586152436d85191262271c9f980c102de00c4122423195822afc8218231152e2a143c5c38705751df62b68a8a8e4b1e84315940d272e1af48118a771586394c2f791f8881b3cbc9b043d5a0863ed41dcc757155107666e8936082231cec2fe8ffd1f7e0b8a012c165067d004e0ec8013004a01ac9ce840d08221c8460986f8804b1d140ec8013065a04449ce806b1b6a18ac701841107da4e5c39082a7052e412c1d1822d004a3d0c167874d11aa0ee441a888120ae0cec53d40259b6a1d14196939d081a10443908bdb18261d1c3b584a5004a4b92088d39d00d610243158e03272e1c84088873b054e0a5c11c8fd6877318ac9ce81d9054e234c84588d51102004c20883ed174224a45e98aa516450a9e1b1823f052d044623d8925015608f401b8469256e4b8408883d4803745fc1dc40138efa4e740ec887f074618ac9cb87210e8a1e2c009852f00d6006c20d90d105c61c5c392873f04360cb43a38c130ed60094972847d260a167c2d2827f187249a40d3402591a6422c35586dd245e3b7c550401b83b201ac009874528ba15dc1978db5040a0a9a009c74503b21e2c3be939d10fe18ac390806b2096006c86882e30d022b0c6098f450ed6176419683a324d215f401280131432413c82984471c29006e9ce81d90c5601ac3908e010816006c36c86e525ca09fc24080c3013d1df69ce81d910fe1e2c3be487fa94e014c107478b88c64e723bec77d18c24e743158721083643441718ffc8efb07649ce878b047e21fa175c6bd05d60f6c97247498a1a361c7da43a9833e035a175c6bd0efa4b920ecc6810c564e5c390874903b224942e886bd0db21dac617836683b31d140ec939d0e922b3c2088347065a0fb48e088d511a62204845882b153a2aac5648db5273a104420a84090c564e5c390922f22321b9498f86dd266218241d492e527e6460c82b84a517422f1c3b58e35069a49a45d287710bba3e1c80d82eb17912b2629e89290dfe2e0c59190d316912aae6088929170d2a765698b1315562a745648d8e962724a45474acf8c561c849f886bd25ca129447f8367068a0aea0ecc7210e9208241b3862b273a105420493971c6a076433c85591c810d561aa8bae957b18ac7e490510d2e36da540c6bd0f222eaa3a4c745273a0fb45898c4917b61d1c46a88810e922a045678abd1dda1e6c8218c10957b0cb43908ccb157a0d9a567ce9b0f362b3a540c745273a0cb46248bdb0e8e237c42588d3211636d45408abf245e1b943738cab1dba1aa482dcaeb1dc706d45704edd968a206458f4caba5222bca55fcabf15152a063a48745065a1c84665836715022af63908ccb1b6a48bc36e8caa95034e743a48c4915021c846658367157a32ae9f9834d27152af62e686ab0db645c430d47498e8a4e741968b1318922f6c3a388d51102241c6da83ed1956) (ReplayFast.packedGroup 6 0xad415781a901be22a459983a3104242149f18e5b1fc92a8e4f981f9168927ce2e586a50b120c541fa83f91dd2078482181f900261d14196818f18864dd44f987570d0a074c68a81ff159e2cf457749f38d4a2a8c4f98ad316f9310e009944916422b4c58c875726c21a1449549ab845a48c22c4ca8b03f2004c2e586a5150e0c541fc83f52086063c54685890b0a3cca376c36912e50c5638c83150dde1bb44d54c33968a161c617c1ad14612cf65698b3c819b2d1458f8b33019a2d9a551c7191682374455187469827410c5008ee88e6f0e0439b4c118eae3b1a54fc7230eaa1d5c5c38a9f1681299e5068a1e9393299c4e44c098b962db2603d397185d2ffe3c992ca92cf08844b34bf58f42398a3d6c79f0f592f8e31b8fa2977b1d5c5de4bdb8d76377a5e9c0bb1d752f2e05f8ecc977302ec5dc4bc98ec24d92247c5cd091d1236315848c8f9b0a543e64bc7858e365a4d7c73b135d0ed69c083b497870d3c6c649678982259a5d5c0ef1cb92e964988129180d2e8647186a713c527de3ca8fa6907f08fc41f8d5883f307e435e81f913ee1f8c65d8dfb01e210ba583cb070d862ca66c883311623162c3484b0799760b1c6fd8a770a0614447298bfe93ef07e41be89f695db30fc6fa49f783f2004c583878b1f1e2bb44fb8a8518ae2a0a576cb0703f23e3c576878b14d62c44589c1e11dd12c4656e872b16212a8e2e58aa296234d84774875703c22b7a586cee926c207843aa8ae895db07e41be8b0703f21e2c0098f9715da2dac5938b3b0d52315a583c1f922fa004c3a285790d212546116895095a708fca53887f1fb2007c0118cb715961c4c81592e6959702d455a848094cb0c941c0810e84a30fe45be41f983f2004c5ca8b710d4a1c642e5874d11aa4e0c1288b408d0f1d5c343413d864a04f2128c251058e037a33dc0c114ca0f1a0fcc2510cf607e255fc9d11e2e2c123a5d3bf13a20da435589728cf71d2c33d8f8f1f762da46c88325035e28c23a5c67b1f1e459446a8835058e204406f822d1f762afa33dca630fc6023c16383650e961f94786916511aa1fc43938fbb16ca28c408d8e13030619ec5b3474b9e1a204411682c722ca235441a801301be1d2c55fcb1f28ae2cca3a5d16511aa1c643528a191be20fe407e806d0a221a145948dfb167a1aac1d241f984a21d2c0fc4a8186ca2af23a5c0130e962a04531c72314c51d2e0098b6b0e962a065c48d91064a06bc51c474b96ee171c8b288d50fe21c9c1b282c70fc61f9404789e30e96060c33d8b8094fb1aac37d8e7683f3004c5b5825100262a4c5938dd3002607e416380df167509460098a8114fa2a5c4f981bf16e22bcc58687190b9642cc98982511eb62e6253eca8114fa2b2c2b88abe94fb2b943528a7c957f2afc5404acf96da0fe45bc4a8180262e540098aed0e4e1d4c5408f8d26c12b2e8b288d50ea63e3c7bb4ac99bae11147f44ac187f2192255fca6b1e1a410a55ec79f0ed52a063548b6a94fb410c2e58ae494d71a9c3528ae487070da41c28383118a2f048134a279596310a4fbc9f714f9288e044808d0b6123c65138a6b14451e6e0a192f30afa2faa2f5c5c707e60baa009c68100250f2635593e8818b4e5c9ce8e850815004e009862b018a4e5c3cd939c872718ac3508e0727e50bae38c82eb11aa1d1c376900485d7220462742978e86173447885ea818b0e4c062806b018a0f243908745273a18ac43f868b15020fb460982e7199616dc5618297271a08b4175874d11aa20d44408aa9168e2df45b98b351557059497c4aa98a8624a40b3439380264e741f680c510fe18ac03583c90e421a2c6098f451d0216dc2be85d9187e14bc4dd92f5059e2fd4a5f86a1045a30443a688d5106a22042a18b4102f20d02062c74507260314540c68b0b1d03161c9939d0792004c0628aa9072e38245404aa98d1603141c9939d07da18ac1e480131e8a0da431593970e421d0c0a18aa90e2a0b649799439250230d49f94aa98e8626ec38b851b1dda1c643a688d511be235c440884b18a214f455f8c091fc207160da81c4818b031400983d58e7a208a062d39d0c561a2c9818f45025e2aa49ce862b0d164344062802309264c0c6d08013157a2ff40b78bd907a92aa63159303025e004c553c2d920110e4e3458392954b1c5c20dcdb30d350e4e6d083c9154a106c0098393072a4e74315939707921e74554940d01ae145c07a441ba73a106c5534aa98e421b7476a93f3068a332a552c3c900261d14552939d083618ac19a812f19262a9a552d39d08360f245528aa786ce18ac39089590f3a3f246659308954b18ac00982d9273a106c097900886431c44190440b882e102c72c4a9da4222c2a483c55b1c1918d62a88622887718d401b8715087615ba2f5c5cd0bd51f961928b068793004c9cb939d0c560f243cdc40b18650f2634580130fca1a049ce84930f36241c20d862b0e421d143cf83c91bb225647e493090b1e23c40af43c9a73a106c3cd862b002617641e486dd12b21a6c2d28f0687931d14009862b273a106c7a289070f360f241c08fc9297e168c91b490780260c943a2858f0f374e743cd80130c56105c9cb840b18591e6e009879b0fcb18ac9ce87210fc6014c6c894051de20bec18291be8f374e7431580130d020df4981812f0fca1e6c1b08959245e)))) (q (q (ReplayFast.packedGroup 6 0x13d623d90d90cde18dc29a897f031d0766629874711aa2bcc35389a916f9047674e81d881fb03f4391811d0706175c540433d8ba211ec37c87070e0a16b495b8925033e1b040e88c291d7d03f608e8365070603f43cf8cbb058e300c7b68dd1165a2df43a388d5110213d45a0823f0c9629445f19327170e026c83e8929067a2d8c1f686bf08ea140425944f5906a1c6c9c182d109ea2e1c37c87070e0a507c0558161045a0d0233fcc0319760d942ea850b05ce37ec38487050d8218f4a028f9d0cf117de7d8897a876b175c294847b08aa10141f680311efe1902176c7450c761a4208ec38305da04742fb873b076917de07e8b8f1ba22bcc54f85c50ef504761c18fad023a03f446685f715e61a9c54f8fad26c23de433f84550d760fb46348b9885db03f417686871d3a1e2c3a688d518262bcc3ac8f768d0f0bb41c188e901fa23342fb8af30d4e1a1c5c38b7d1eda1d1c46a888113523b5c5b1858b12891a1e1b082090e0e23a4285879f17ea205c6d78c2a85db03f4176811d07063a74343872b13e62b4e35e87ad085d27ce5a08c2515e51a1e56e8b19164a1a9c34342ed8afa0e0c9758f73119a0bb49b086a7143e2b9c7098ae88bef19e428585d50d7a408c5ff85f70f5a0b0c06b497b8e360bb445e47d5a2ca23543a9871b1d3a22f233fc50b17ea23a42ea87ad122203ec2398c0e8b2b27441e485948c9711ec05a8ba70e2236ba31ec23f258e2ad49938e4c81fb1e7c32583830c7a18c435d937128a21eb4342892528521f541b282c703ea37ec52484e91c2e48ec381867f084a18ec07e916511a6422c46d885f13e625ec22583f716691f5631e863107061aec49286850c96459446a88810ea63ec47bb8ae315ba2ba483e897b15ce3eb456f463d8f3e192c1c1916511aa1d4c38d87d506ca2924424863d068e22f231ec7d50c960e0c3cf836510922924163916511a6422c46d88bb13e62b4c55f8b7522ca2354440907d058e1e7c469908b11b622ec55f892916b62e2c548863d0a0e501c73b4ad38c762e0c547862728ce39dc59b86ab047e2b3e52a8bb493e72c9455f8b2290931be4383870512fd1f56325916511aa1d4c1c1871b0faa22f48b288d5115a3ec474e852912fe3eb47e984548fab1a9c3cf864b22ca236c45d88d5111a22041c18add15d62bbc53a88490c4e39dc7d686ab15ce1f545ce8ae88fab1f542e8916511aa20d4a0f897f02c21c1446389c715bd192e1c1864b13e6142c35d8dfa93e7192c31d87451651192e1c187a10baa459446a87530e3618ec32588bd0a162b3c34286310d764dc44f9938d0f5a12ac4928911048a0084018809d02ea12ec75785690e460efc5d74acf87061d4c8b288d50e36192c45e88ad0e8a18ec2df81fb1547142c86c84630d212866294897e93e71e842ea8361074e29243838f7312ff249497086ab18d925ee8b288d5106a0e94a2b86ab1c55192e1c188e90a16192c35d9451122211d460785f50cf1192e1c1863b0d4e1d1456e88491f5a192a424caef14ea519c56f464b8baa376458888e30662048c66143838c7621244bd83830c9521264bd8383168a2c7c39580cd0e8e235441a884926e208b48428b3303ea07b2424cb45163e1cac3a388df1096234c84588db22ce235445680cd03b62db431386450f3a2124288881915162dc484082ad26c521265aa83f718662d921c1c97b10923e3c58f872b019a076c0df874711aa20d47bb8ae507064dc40fa897e870725ec4248f8f019a076c0df8b1f0e561d1c46a8f7715ca0d9445688d32116236c45d883516da189c32282c707062dc48118f1314a209ec4bfcb33045a0b4435aca7b06750e0e4f982c716da25fc58f8a8b0d6a519c3558b33070625ca4f9c2c70f3e2da45aa83f7157e2d941848b6690932864424897b019a2a8c46a868513e62d5478689a916c928664248a1895471d148b28b71160e07b2424c97b163e1cac06681db0e8a29ac5518b6d26e207d4583822d16662dc44248746954743c43138a6b14c62d9446a88db115a22ec32283f716aa14445458dfb0d561ad250cc0cd03b63d5c6048ee893e7298c0f6497b8b961a9406681db1dd12336495917d1ba11bb63c8936288371c4420d45f988ce08b435040cd802607e406689010afa17e22f6c0df0bda009c66545ed8bda529c3898023159517e62fc8013019a06b451c45f983f2004c0668b4c84a301ac1b340cd84a203340fc864a8bdb083ca5392e7258e037c5d5801f033a05c4a2d8ab50bda11f46004589a58e3d3406f425183f203345a2857d185d08460488260819b08440668251055f0e5c1ea42518b9607e400982510d4a410c5a9831507ea063c2c288cc842303340098589042217e478642118dda162435281f900260c541fc83f51ce625ec157821092f70c5438c8a1911aa43c43428ace8b131a942c4897a8bf33e3c79785f90bde16145d242118b0a0842128c6a51e1a410c128831492f7374c5a046ed83f21a9459785898b960abe3ab8fb4819b033478685711f1d033655189f30b120abc58f872b0e8e235446f884b019a25ec06f82ad0dba1bb41d8497b95ca29ac58940cd906a07e406687010c950ad63298690855f27cc5b881f90e8a16241968aa313e61c9c8b2904311aa234c46f8a6b106a422c415884b163e0dc46c78e71231e25f44bd84d1055a) (q (ReplayFast.packedGroup 6 0x4c0c2bb811f17b229fe1988abb14fe2ec23ebd39d0d121a2c86f80c3256a137c06990a107b650f40b9868108461f5c00f8057082e28741ac87150e1e391c6348911065a2eba634c6e51d0215f42ec4a1d818603543b183611de51f5e06180d51bfe1f5c7b141738d121a2c3908e6918ca004c315939d21be0f6c1c980d501a605cc73c801902e20d3486885770a920cc43b591a70dca48bc50e4c658c9a315c0b9803302e205d405f8ee518c30d8c4c0823f0dba09ea0b9c481159605ca62bd0f925723e142404c53a75e2d0a628c1e903ce00da627c5cd0b52383256dcfed1c3a405c8309069043e2b6a624c6810d16108a621c065010a131c8a1421d850a08746cd4c3d81d2094c0d682b6986752340db8c2f9e9e2d321bdc7330f1e156c1bd8de6984b1b643b5474ba9721d2a508ca1115113086043808d096d2c1e583905094db31940d78a6c9827158c85c4a43a5ce1c4c05a49ab88ce0d04116924689b31bf44d584d882d30d8c390864b0c56260411f8e0317c6395471a82a925ce290c0b490891f29302606080bf07410dee0d0837a980b2354469888d21161652601c4bf090a43aa600c7db10a61334a638db8953712843b54a9995322a6a5ffc2b120612fd600f8e3297c33a4c2404bd7818249825e1c7af283635fa5d9ceb91b02111475b4bb19d7236042238ebc9757017c0328e18974f3cb46cc84451e552e966f18153088a3e0a564cac91fcd2cf680984cd20312ca696d917b04f50a2e1b4810e83830704145856a96333a1c4fa844316272f847468eee96234d7410a942501823b221abd35d25620d5a2a2ce430a8a111c22490728c5f18bc0f38650961f076c9ce4b0da57245b2584c9e5162d2c1e34a869725292bf6221866095f7016401b4af78c5626ea57ac62b12492b3e0e3812e954718c46be8fc4953f102420a8e4a95031c6c6104a1183c22b8a4f9c6cb1c6126a654781e115d10ee63a983b88a771c6c1fb853a92f70e2c0a4831892cf424450f491b9dee364c77f8f0112ce3bd23ffcf390ffd031e16c838106c2031a474c1810a5523361fb8b64854701ac151833c8def0b6496345c18b821902323c051232d14ee29d86f50dee284432345c18dee1704459487b9fee3fe42238ddc90930b641cb92c6907f2c5c0e8824120661a6a40cc5c91465205e7c580cd082611523eec0f317651f5623a8c1c8e970b645d846e98dd212da2e0c8870b811cd61cf8c288d9f07447074479a8e21a8436692de805f0074017841f2771101e2eb8be3080e11e413584b88d0f1e4435e936310461e140d28c2886db0db4004463788f636722c4c479006d10d623c84030c6e10d22aac7fd1b1513d6307948c87df00d470843b583da07e21c1c6a720150dae0b287dc862b1e7c1b2833c84db23147e588f2841f05946d541c588ea1a7a06fc363047e037c1078be3010e026c71a8e5517ae2eaa07ec1db0b1102be1c187450c7602bc0e293810f2203f41b1823f107e07d4933839b073211d481b40fd870603f40e280af1c9207663c886bd00d60aec79188ff05820e820e2c0af01fa18ec0ec826d1ba21d1c46988df2116071443d823f06c6212c18a81b516921d2c58d4315862a2d2a0e2cdd10e8e235441a81c5036a2dfc1b58b250aaa2ce218acb251ce2463c35582ad159d09b60ec8383015e09b4151c47b0ba24cdc29789fb23f64b840cf82a3096e026472b81d112350a8e36f891b185109b60ec8383015e174499b806b067909960358a4883b30e0c05781930af20bb20e2c73516a5064e285879d0d764dc4375802704ca08220b4c23f07dd0476474850b0f3a175423d833d21b212dc029809904e609b4375847108c205a40e840af870603f43a2863b015e1e4408e8a4906ce3b043c889c10a0a2f0c71d411d8e9a237c42580fd070602bc27686bd023a1a140c987910a0e1bac6028ae0832724ac0e2411d83b20e0c05784ed0c760e3408e874d11aa2204573907d15d104761a386a7032604720ecce2f015d071635387471ee623547bb8b0d0eaa2a3a08ec6a70e8e3dcc46a8f77062a1d541fb8b72815f0e0c6e881d9023a071457985d70e8e2354456863b0d4e13d41da93370a5215cc05741c58706047407e8dd103b21d1c46a905b0ea6175c45686a71eee3ec499b8529076a2fcca0f897f082605b455b411d9ba20e0c0e28507023a1b3c86c83ed15e61a9c5be85c90629047607e8dd103b2047482d41c59ba207643a388d5038a2bcc38d86a716fa30f42e489a8838b03f46e881d90e8e2354440811d0d0e410c15181c50a6b2bec0da8b0e838b2b8c1fb81c515f90a8e1c1863b0ba211ec15190d9096e014c20f86370a6a25fa151c0fd05460e0a3bdc5db18b11a1e3ad87d4854711ec37186db1092249434f83670e220d34a0f411d8ea61a9c08e41d983b2161415181d889eb1d1c46a8f790d0d0a8e31d838301fa1e7452483670f3a29244709371069238ea0ecc3830e8a18ec0ec82a309ea1b3e629874711aa2bcc343cf770a031d545c344f5a2ca235407e87530c761d141c182a31ee63ddc821832d03da162c231812311c63cac31f8ef885471a1455141d98706142c3ce85d509ea0bb435d863126e22494a1481d90c46176c2ab8559054513d61c1850b0f3a03f431d850d0e8e235446988df2116212c27a86cf1eee2bd4584881915ed) (ReplayFast.packedGroup 6 0x36406e8ec51152403c0c48f690216024c24593f92029024e049824b268a400a06ec0d901e603c475181212022037406180bb1a26133c2659013202a0f84732850902fe108c8608f0b0ac6199490883ba81bb1f0c41487bd0f92453480382891bd2017c9178fcf02fe01141298f0b091605ec15b90151f5e06a40828dc301ba134480c445380fe37a402f88a9104200ec803922f1f9e30f479e4121824206340c490190ab63da2090c4532026133c079900705121aac6f4805f01e23a8c01d807f01b202fc6e1914d02423cf44c7814d0aca1e6c785814721f9048622f80f11d4603cc05d922f0c9e01642b480330c661a440bf8f0b0a1e15d42c181208ad315a441fc17f1e15114e0799007051237a40788ea3007601fc06c80c30176344c22983d92182155c2af855320323da42b284d1031a3cf4496922f01ee42c457d47a59bd2405c525844924f240423cdcde90aca055490f8f0a8d331e3c3998f1f24ba1e1a31ecc09187518761ce80d68b432c045ab44db88ea47d497244bd82c24dca250c71305760d3c9f84431985226e420ec23704f50f260b68fcc870318ac2e8847b0a5e301c650437f8bba39141e48c5a86af4c3c9df434793c602bc48b42418d120e3209ec64f0831031e928843120be195c80840719e0e27a4120824305b24d9ca44838106c20eb43cf837d07a207b403884670d2e12f426d913b181e05ac09e80c703f2292433c834706ae52342dd916511ae3e244d48a6c86af048c0f6837f06ae3bec4a28ba120850dfe6868f050ed605fc2548e9e818f1e7c25e89e904823c1c1b0838100e21a5c09e82d906fa136c34c948907a207b412180c7075a523c1bf8357137a048c48b8f0486ff1e7c67f876b0b4a39a41bf8209094210721bfd2df214a4bca1abc33705ca0dfc1ab44dba6ce0d849a78659181e41221bfc29509a20dfc3b892f686af0a5419b82e51a161dac2d28e691eca06541bc884110860d5c26784c51ffe400425090a486af0a5416c86b30ca60d5c8ca44bd80e23c1c06984db09ba11f425e441d9fea3fcc3078b8c80e30d844f4824305b251441ab948907a207b43cf8f070702031c19b82e5083a1c14385869500e21dac19183251cd21644a2e86f90b42048c0fc948f122e3bec7828f0306fe226c477441d86c20b643cf93671e0e0e0434d86bf083a05ac615441d86c227a412182d928a20d5c20e43d18f3e0e041b0862b07a21a6c36e83c687a327a434b948907d21e7c1b08e811e0e169431e824305b24d9c1c0861d033e0f4231ec0c30f5a12021e8c79f06c23a0478385a529120fa44f4869704860b649b383810c3a034c240868b094a1284340939d1e761bac78385a51cd20e041e888a52429187631582d9211220fc7a38357048916ee5008b9489fb355427e8bea854f18ac11f939d054e02ac43f43198f4a043a0e6c3750f1905a6424816883970d8411f82c7102229445da8a0707de01440e682df0396118455a863d271d04be344868b025e004c5b0412f85761a243458681011a193c0978b6116c61c9c18c81e903ce0d8c58892c71c6a11fc01c431996aa172c2868aa126c104be15d86890d162d845b18b550b96410c55094050d02193434582bb16c61a245b08b550b962cc48218aa103ce04bc8b288d321161c845a18c5313fe06d477385db16b61aac0c093f30b9a08b415d868b01c2091463293730d02187446a8b63106a2d645a18aab166106061738e0d04d21b6c530403981c2091415d86890d1631949b981e90c9e1a04211808d0e42392c49380390db63c4c9f98269280a218438a8519063206042dd461d8e8e45944ee45bb8b76230c5b143198e2a2d840c0ceeb0f3606020d1c61d274100e612289271762023407081e91c960b7415d86890d1631949b9864f0d02108c3909405143a176c54c93f30dd646243b0879d0c12068c18c91a126f200e458c8b6080731d3446a88dd1102229c2dd89f500712a6634b806b1d92309430a8bea943b4dcc38a824708464bd419a87bf0fae314c5b149f588b606d45a245bb96b22d8c5a185bb1661249e04680e1048a07a472586890d163194340842309ba501449349dd8e523102493c0c31dca1c5497a8181066a2eba1afc70f0e2a1efc17f856e848b038404683e9090218ac06a80c301a62c5c1228c5706be2792122c0e107d2503c24080d30d161a04211824506be12f6734908925e509161f4848101860384315808d01a62c5c06a824505b626f4981435f943a2772070c6890d161a04211808d02e60384327864d06be43e478a83430902030c06984bd09be2c5c8c38055175e18ec198814d1dd63a1c73e8b1313ea4f6c07383cf254e249c32b84911d1e05e476d435f8d121e9412380e10c9e0aec0b9868b0d02108c0878abb1dca31845d887d706be2a644188ded176608840bd8dc497631b7413193f29577043c12380e10c9e0aec0b9868b0d02108c1648abb0fae030405f80c3090200cc6318adb86c608fc7674abb8e421b6c789851727e609a491d85d90a962eba3ebd04d201e413c70a903900820a14222822127751e96a02832c81c30aec344868b0d02108c009939d21be428406184df256a1f5c43f87e3065a2f7456d9055201e413c70a8eb520ae038422387a48faf4e74344868b21be030c95a83932142004c0b9868108461f5c58380210062))) (q (ReplayFast.packedGroup 6 0x31a008d0190aae004452580112032155c418901909ae00ec30c80030a32005478584ad018f05fc751401180224062023c0e31bd100462ab9013001e405400a80111e1500ee2ab9013001e405400a8f0b088200462ad93fb03363da2007c1050076128c80b800f2032183c26180eb090604cc8ff400f818e00ec25190170906040c80880111f5e02040c3826f001e092c04680030502035c0d2900f052a011c084426f8886130403291168023003c125803b0946405c081901108861304075808d0032000c0cf80d70502156c7b481890021003e01d84a3202e040c8088443098203ac24190190c1e003a125c03b0946405c0819011088613040758483002a3c2c00c84dd08e6406430784f302f221cc7d78c011cd23da20cdd0bf1b7d00ee0cd8103202200547858019000600ec22c90a5084648f465b86810afa27244f1419ba02e040c808801902661eeca3d8de88267040c80888530fb6209c8098557203204a600a8f0b0032157c09941038252000c0a581028253129c082c14b1d4500ee6f4812920260054785803b0f76214c0bf8ea327ea1fb42d490111062041201dc0e3002a3c2c01e8019131e01dc41883db1b9600ea094c01502523c2a0a5c015107d04ce9ff8f68825305e47d74121a8f646a46014015802a15f44a140dda0360a24803403b8dce48ba00ac0150b0200ea067c9a7104d00ee06e8122802b005406e8e66802b033c80880dd0032163c0ac8de91ed2038c020803b00ee00543dd87db10b60b940578b60807703742c781591ed2062406790111a260484418901709aa155c36d86e70126406480d9007020e13441448de901c624fc3e584531d45005602080e30032000c03b87bb0f7a1f1442987db109e21f4099801507fe120c01d9017247a495c8098105967a494201dc03b1b4e4062067c0cf01ba431a059c6910dce02ca081d2b51d45033e0818f69020a3ebc06e90d10252404c6f48457202e12b4067412980ae037468991d9218e041c09486291c7d04a61ec8f3a81bb15cc06e90170aee153480880191bd2112451740dd8032000c06e854d025215cc91e851924ae406440088310aee1ff452d412981ba000c26985730a3103de129801a81bb175c24185390a9a40446f480191a26038c06e883109aa48ec36d86e72036401c1448557012601ac80c84d101ee157c7d793dd1ed103de1a8834b07820d9a06ec0e30082006403b87bb0f7a1f6c4278d4f07fa404c00a855f02663da200ccde90aca157c0aa8f0b0aca040c0a680191f5e047c02780ce803303dc59e80dd203206340aa8f0b0aca040c071805f029a000c044819b2636052c00c8ea300fe06bc734816f268a16445dd9003017217941478899203621e490584df202e292c80a848709e50066044812900322eec4fd82e881bb15941258ea301ba0b640bd929d1f5d03761258ea30aca053498d80dc84970554785804f0aca040c0a6811e819f05ec75140c78aae404a01dc557018e404a007c4f310ee450441340038076405c001800f202637a4063c55b08ae3da2059c64f245d003e2ab8003801e000a049c45d0aba154c2fd400f8076405c3079018800740640019013001e3a8c6f4818d0076405c261809301b2030c0598877112e13cc241848709224054808941721bd02ce049803b202e45048a68813029a15940aa8f0b0206209c87e9010801f000c8099019001e40546f4803b202e406406380b32021031e601887510ca20e2059d01507a60634077900700ca00ec80b84c3012603640599003019e261a059c053202a03bc01d90170166031c1358934818f37a491783af1f9d02ce1e9803b202e130c04993c0808f1a5c80d400f8076405c261809301b213e4032803b202e130c049887710e645040238969001d000e80c8003018e40540598ea3008f03bc02340b3a032000c0598de8808f401c1448283008e406a059c0c7202a02cc01d90170986024c06c824b0f761f1444a887d2905092e049824a818f00ec80b84c3012609bc43b8875229a2194063900701de3a8c6f4824b8496204a063c03b202e0a1c1448283201e406c80180c7121216442c98d771f5d09be049803b202e036427984871d4603bc8f39006800700ec80b9019098609bc6f4803b202e024c06c824b00be21dc439914d001e000c03b426f812600ec80b80d909f1031e05490108127024c01d80c3018e19a43d240c78126030c68980c7056e404493c83d904de194c526866d0abe3da422f900701de3a8c0bf8f0b0a9a4844863445f80c2406480d80d9017e030405d82ad08be3a8c0298e351c962c541e0900f23ee274c3e6445f8076405c80d82892032131406c807f1ade3a5a15bc03b202e04862248de8818f155c049c03b1495011e34b9002807700ec36d901a807737a40788ea30076036409080472032031c418809300ee03de2ad85648127031c80984cf008e40640799007051237a402f80f11d4601fc06c87bb012622a40c38fae818f011c2ab9018808f03c4751883f031a03c4751807f1bd2134406c80f3200e0a24090901100be370c8a686ab2282031c418824b08a602ec68980550abe3da42a9855d125a42c407b803707c24054023824721f1092e2af8564818f37a440985650abe031c80940dd82f63eba049c7bd0f921eec090901101e6401c1448de900be03c4751803b00fe) (q (ReplayFast.packedGroup 6 0x383431a8e22803f007c01992b91de105be31580930a2e02d46d080f4825f1c8404986890c564e5c3ce807105b21d0c38b903f13762b2c3408da1025a518c35092e526ba1b6c36e934901ea2eea096d31f2819024e31587210f3a1a04345812d0ca22b3c0498743052e04bc9f992e52682108ca068a7728c61f8438b8c3b007104be34586890d02024c14b8e8502ea04b42b8862b1616194439086dd025e3cec52f90a5207e01ac350918902de4e145d7416f8f3a0f1c17d8d90825f18ac09686dd0d821afc3458e2f0f3a1a0404982971d0a1d0c3288acf272e1c84097946309021f8438b83e901ae00e4035928105f60f2a097c62b0ca24e5c950920318a1024e315812d0ca21a045678e2f0d121a2c390812f04a20cb41d18ccb01c21a8497292a126821b6c123816f0d7e1a043908f3b2966024a0b7c3a318c61f5a097c62b025a19443408acf0e4204bc36d93f325ca05bc070890b10c105be39085cd19964e2c15b90cf257237aa097c79d091e18ac3ce938d025a1944344812f01a615f41988d91254243e4240412f8c5604b4328879d0d022b3c71793970756038497292a10d7e2f4c0e8412d8ae2193c0b783930e424c0c583806b05ce18540b783930c9e4c0c583806b0c561a2c717868909261a0456180131e8a060436e812d058e4b9486f80d3165204bc2be8917066a3cc20c0c72102de0e4c3279303160e01ac173862b0d1638bc34484930f3a2b0c9c680130d023d1413f8ab900a63bc42be83dd122e060481f92f305fe3cc45b04181817e0eac18c833117ba3ca20b7c64f0d121a2c3408721052e15c4665938b26064344128806b02de25642be819d199d03ee327868b0e421e7430f857d01261bac46586970f7e000c4f78ab2815b0dbc07d88f30bb619e405640fba0860dbc393860b003223cc3a385db09a2237c0c6884b0cf245d4074828901f60dbc47985db0cf21c9c3a388d32116235441a836f09b2080c0b6c1db019903ee5b58995132e16f405c40ad80261c841b787270e8a1d5c19b868b118a23cc9b08f0d1e5e1aac2ed85b7102e4fcc0c09186812f1d0c9a44069812e01a43ce85d10f224cdc2978bf2812f01a43cb86d9012e105420787b10d21025e04b80690dc608dc3ce85d10f224cdc3b1847b1e4203ec06191fd02da0d4c056803686a701a43c8879d0ba21d8c11b875f08f63c8437180fb018647f40b6852f01821b643cb80350fce0f6420183df0d2223ac3a58f6e812f1744034879d0f224cdc3b1847b012e316479082430dbe2ee40e8406980d20d462768c0680d301a404b4249a8922a0a11dc967147108d6a4681b5185d025e2e8847b26de11c411a82490d421a7c1e4816b0e221b040e88c290b5a025c27e408b8ece1c241ae406988f61744034876b069a47ea034c5d10e0e3c742d6808b00d23552045c7070ba216b478e808b00d3141c27f850f00d22474382871f0d22155c736408b8e0e4adc0b682370ba21c7c04580fb012e514412183af006d08de2e88363046e3a044ea864a846f17441b1847b1e421d7c3c8879d266e0d4404d823b02da08dc4fd8c3904ee0d4c628923b0fcd0d4e2e883630f3a1e4411b875f08f64cdc1a88f2106a627ec61c8277013649f40f843af93661a421adcc1b036a31c211bc47b0ba21e443ce93370ebe0d441b18f21013208dc94f80d684770d8c95b8715047611a21a9c5d11446192a1a8c5d106c63c846aa86e9083a30a21a5c6311c550cbe198812885d3257400942b78e4226da02ec17f02f226ac02e426f8c5602d40f381e905c211fc01b424b8a3a30120ddc04f1d5104ce2e28a370ae22062085c91f021604cc39e839d0d0d066e1ce8bed1851052e1ce87910dd61cd47f54133821604cc51e80af14721a040a58a3b1452285419881ff00061ebc1e0414b826628f40578a390d0228ec514832f1b6a04a450a41339452247c3418a3b021628545e181ff00060cac35e89111afe1eb427f8e5282171b740858a2902661a0c6bf8a3b142a2f0c0ff8003076e0caa099c10b145228f40578a390d0228545048331147604a60ff800282171b7415687910216284c7f58a3d145a0da4331410b821628dc156891f0dba1a245098d7f0b8a28e45168369072e0e7c51583b10eae211c7bb8a1f02431ff461c410b8baa142c9ec41098aea28ca082c5e124a1040e1b4837106de28a437b8a2a81bb283450a40c78d1228e2043c729116e1972023c5d50f3100ee9f28e2080330dbc46240158baa0332008c5ef108a0aa44a3400f9b823e941108fa88007000c0a58ea3008e404400784832569003e007805f1bd1003e008803b202e03ac00790150992063404280151e16031c8a19185227a05e47d780dd0076011c808901701d6003c80a80110992063404280151e1600641ec808727623da2043c00302963a8c023901100a602741238087021639a494e803706b60cdc1a981bb22f2400a063c14b1d46011c80880c701ba02a480d8289051e401c096900281bb00ec8098a4b001e40541e99141007610ac80b40c78076004480b860f01d6003c80a88772155011e01d8011202e183c0079015003204846f4403b8076011c809883101b9011e063800f202a0044264818d010a157c0948f69217a018402391e481bb031c008818d001e405402394bb1885031e37386db01b900ee00a8f0b0fda) (ReplayFast.packedGroup 6 0x424116909d169502f61f68aeb171e1d4c38c862b017a2da400981db016d02f61f68b8f0e4e10441c092dd272102de05b85f9017904565b48aeb171e1c9c3a98719258602d2085c6cb0955041638c8dd318ce4e0c5b48b7f14323a7207dc37d0e8a2e2c07d862702162ce43ab87290e32264c4c68991171e3a5446a88db110222ec08a86a715d61e7c1b2831514922dfc5ba851d20fa0fc41fd880716b60b5416b85070f4e37ec42a86ab0c36041432d41158e8a03ec1f6810b16721c64633938316fe115474e410b96d21a945c6837d1ba62e3a084cb8d28d62e3c8b288d5171205bc0849451021607b40fc847b0bed042e5c6816f1672264c0858b7f062a0c245b486b716e9042e38c8c668213264c35386a515d62da43cf837d0d0a0d9418a8b8f16b629245bf916516ea1ed483e40fb971a264c39480fb0d4e1a943a38aeb16d223543cf8365062a2204524939081f701b45c640d5a1b203c44b740c38c564a841f4848101aa030c0698b0881df18ac01184171c023b0c9ce89e50da6035424040e18e761c8c5f2809da966295a025c26f054d010e021804b1b05004638085ef0f2627042e6820b00224f24289873080230384008809c81c3034c2f7820b0b9a1ac435c40118b9a17bc3c9820b01c203bc2d6939306ca1dac3818011108a17a434b82c51e324f22077c70d0a6e0e443c440e18f261734a0e8707218503769768012818f017408580ad9462031c51c805d015a28f4341868f147608dc51740c7946201740498681146e28ec2e186890d1628f451780130e5213bc80e85db01ba26c44ef80c681bb024c23b40c7942a0cbc514405d947e0384519805d01ba28e40498a37018e28f439387470c56092c51a810915e9031e06380dd81de02b42bd8a3c80bb038451f8a3100ba1a2407d80dd147501760708a331462171ca298a3f0ea6247c51e80ad1472024c0098a3702da28bc1f984ef12c6287c3a68b0511aa28d441a886d110209bc2a1853d14561bfc02e40e1822a28c40b680e0822b28fc2ba8a3d02da05ca070c0e1147e28bc2418115147204cc3448a3c826728bc241811514721c643a287270026076c86a8483022a28e43a9845b0266177450f8a35016e04241184173815a28e45178093146e1c9c39084110bae23a43a381bb0d024ed44698a3521162c144e881b509d21aac51687bf077e2442099c1b508b628b42ee8309146904263558a3d015a28e40498a370ea61c6429786bb147643c4462861b11aa0da42ed92e1146215b40da8a1f280a28b2077c0ad147a03bc51b816d145e1d4c08485b70ba2175c51a8a330bba0fdc5549075142a40d4442816102ca119c4588a2b1486299a084c0ad147a1e5c38f876b00d6287c35381330e3a04220b6c68f147a02b47ae41159462170c31d875302e603ee51c80ad0d0628f206eca39015a28f43478a2f1466171c4eb40ad8e8a02b406e8a3f01f6040e1be80ae81f71d1405680dd147e287c353863b0216080c11d8ee8815b03ec0568c3f147d03ee51a8755015a28fc0858a311f022edc3528df5293a4d82056c745052e28b40b68103145623cc07d85db146a177451b8679015a1a9451840fb852e1d14516810301f623cc35585db18b204545184297815e0df451f8297056e28d214bc0af06fa28fc14b80af06fa28fc8b288d51102247c6fd940506d20e2c1c488f3178217745178a3720fa298c51942b786ca1e7c48f8309067a28cc51885c71f750a5e355827394f623120ddc96f0a5232dc0dd941e846f1a9444488af0e36327461f8a34840728c42e18f810e0228da0c0c5d5259905ce33e8a3a81bb28f40b98a2d22ca23544568a1f0302037451d4181943e18ec057916511aa01c45158a710c621d040c08a311f02171c519867703f1060640c8a19030105ce1d68a3d22ca234c8458727143e1a9c516875326c205cc51589ff015a183451b416d947a28b4081820314621a940fa8a3b02da3d5a101c363123e192c46288f3146a1aac2ee92c9146e1c141044173a2ca23543a98a1f1eee05cc5188069030316fc51a41739c4a287a0b7c071015d03ee51e8a2d02062312077c683147503862b88a36813b362c937409381c218ac3ce80930e4217543b580fb04e6444c0778651082a027207dc0930cf2142c3ce862b271a17549cb84db01f617d406b40fb812603ec6d4412f899e195c4f640fb81c20b2c16480930812105431587210baa1e743b5850b272e060471a836681c3024c33c850b0f3a18ac9c69397281a03842fa8bf681c3024c39085d50f3a1dac31580e125da1a2c246850b0ca2129c33c938d0d421e740c086350ab20d24a1f40e181261e7433c87210baa1dac3278da904ea0144a6040b58b961aa43fd4093816a4c8431580b52662024c9cb80e1271605ac3ee8c4e81c302d409780930c561e740708503156a1a047ac8da1048a4c7c2b88173076e007c5858bae81c318ac24090df07d22ec432840b5812618ac3ce940d016a038407d848100460fa404f8c6081f718ac9cb872119964e2c0b5834d162d03863ce8681016a18aca06812f0d1238bc28b8f59091e038424091c507d21c946c840b5a5ca1b6c972939702de07442fa879d0ae2024c31580b51b421a0409786a12106503434586890afa0cc40918e0d04062f24841835501f5080e00986511e8a48bc53f41818f3a))))) (q (q (q (ReplayFast.packedGroup 6 0x43e05c8b8d017a01241be8273171d042634080b902120122019ca3701722e34019814b015e05ca019ca3701722e3405e804900661a2c0998b88806728dc0878049017a50141b4804901722e340a580af171207e4326864f017a079c3908b8b15222c940ff811516b60b1c3cf836502da09ec7898dfb1bc23a04355877f118a15dc0198b8f022217620b6c369164a02f4116823f16722fe4611878c829702f40248119864a3642087c0bd00921e7c1b28a371492052c5c48e810ba21c8405c8b751d3a2e345c587291522264c0878b250e8e236c46988bb105650140ff82c706ca0da4179878d0dfa2ce473b83850862501a087cb7f0a3a02f405c8b8d0e5228dc02482c7132626441728e8b14ca2014192886b02861d1c5c78b39021e2354469915f02ca0da41c4888d211604642138f531f7216744628c290bc63734357912c829702e45c680bd009204ce1b280af0e6e03ea08ac9df2106204207ec10f0f5e000a05cc0490d4602f2036cbbb0ded01260128b8b017a264c024806d01721aec9b882391b12052c1648604817300945c580490d062e3431886bb124a2dfc9b8822d017a07d459c8b8f1cea459446a8165106a0cfa036c02517161a045c480af022901260128b8b02e602f40128b8b00da2e3c5b481f516721d5c9b8822d0e361a940248b250172515a024cb690d4a02f40128b8b00da2e3c0248fb70d06285a024c02517161d045b486a50e3602f4024806d171e07d459c875726e208b43188b4b17be0b3c91880b9906e3e3c3ae406d8d7607d43c894a31be901265b4802517163a745ba868117121a941fc868305d62e32012c653169602f4123898d004a2e3c39688c1171a3a5446a88d311be20d4845882b109601245928e711b1e1aac356806d167245d484293e3031a03a40e0406d817a26040578b88809301b432988c1004a2e3474a88df1096234c84588d5106a2e3c5a580bd0092231487083b10d561ab435782ad01d203f411f80b881fb02f452a93f317122ed43528763203e2da205ccb39031a26344c8822d067e059405c406d8ca623040128b8d1d2a237c42588d5106a1c645c787531696012446286ab01fa2ce445e806d045a05f419f406d9d3a4fcc5c4806d1eae0fb40ed8133019903f605e82d913022e2407e8f56809302f41b486f71ce900960248025017a01ac4c987331c3605a63fe806b0f221af44118f23058230e4343402580921ccc3c880bd16d21af4411868f0d120da45ad8b890c4e26b445588331f4e528c5bf8fef176e08b40128b3880932e34394804916ea1d1c46a88ad106a05a45b48533171205b439e87210f2218ac35e8749055e208c9728785045a2ce41b485a7067608c6167871682db194c0e9816c84071c843c8862b0d7a2a920b4cb4b171a1ca405e89930e8e237c4258203171218ac0b486bd0e9213b40828eb10d3609a4850939c840702bc39e839d041501265c687291696264c1018b890c4e02bc878873d073a237c425820b009108ae1cf8c388417208c7a6868680932da406681db0091080e05e8b8d0f2243c446a88350406004c31586bd0e924b24116826916720aeca2e8369004a2dfa101c0bd0f2209920ddc6db097504ce22a8fb081ab382c6eb40bd817a2e343448b8902662e2c5758a91141a22d440781ed291a1a3c5ad80d50462160c15680c700e608dc11340d581aa02f45c68689171204cc5c58aeb1522283445a881f0d4e07b4a468b4b0562096c11681bb0d3d035605e8b8d0d122e240998b8b15d62a4450688b5101e07b4a46868f16b6108c1058b4b040603541588693164a08941158c8f00e60ca451b420b826602f45c6868f0d122a445ad8b8917162bac14b820b10150a5e11882ad026602f45c6868903da2a445c5823783ee07fc5928327245d08c605e8b8d0d122e240998b8b15d62a4450688b5101e52343478b5b0456082e039868c840702f45c68689171204cc5c58aeb1522283445a881f0d4e07b4a468b4b0562096c116869d03771b745f741738d022e22099c0bd022b1a0c5c640d595d62a44158863b15d62a44a468883141902f605e8115171202bc39e8aeb0d4e04cc5c5872913261e4435e82af073a432460e878516720e7c26e875726c201b406b8f8f1f620fb406a4115817a264c08a87490f162b4c3f58012822b02f40998745022a2e2c3a482af210605b65928a91065a04a208ac0bd02662e2c3948aeb16720d9c3ab810516d23e3c3549360820b1c843c886bd0e923ef49728a9b094a1bb49a0939c817b2e3c3a9813317161ca457580bd17121a9c036936107da3a747c78fb100d2115205ec13315d602f40828b4b171e2e2c394862b273a076c5488acf05621d1c40688df03fe212c5928fe106d239d45538f32820b02f43908b8f0ea604cc5c587290e322bac4c9862b273a2a4495c90f9022a2ce4950946708ce2c943a388d511ae223408280b50eb62da40538b7f02ca166c95f851b16ea1d0c1dd8932822b02f4315868b02664e7487c8f3b159e2a445ad81db0f3e1c845c78b8b0e522bac1b083d11bb22c9408a85b703fe0d445248747208620345bf8b7511aa236c12b851d1102459c29e82271ae6111466841338d022e24057868117122bac548948d02661a9ca35850516960da42f98bfe82671a04a468a9115d62e243538745171e459446a881b26e2) (q (ReplayFast.packedGroup 6 0x456c2d2824485ff020403f8e890fde3a3a17ecda10c561e2c34d9247103a456c3cf86dd13050b164b888d5058a024c17bc8d5106a03ec040808306820cfc0d782cf06d240b406342bf8102021415f42c5906a0204041896d05ee25c215fc985257e262214bc1b5006509f62df898884cf1c6c5564265812600ca0ecc4a3260d069e0d28e568307069c2bd89a082371724040807f0306046c06341cf839e160c06341cf835e02e20d3c1a71342160c10641a78172282a086c7910d7a1ff461f82bb1e463fbc5db863c81df1a9c08681e103b603bc0668fb50eaa1d5c5478069150904363538ee901df171401940e18e46163a04ec38913c100b601681f0806f213423640298e4600340d381d9003b1c8c00681a7013a15d42b9806b0f2a27dc524945d0902195400e80ef0d210076391800d034e02744fb806b0f2a5174524848124ce00a4035801d085e1e54524945d005a27dc0d3800d090200dc32a81cf0ae2149c391895310b2043407041cf858a4b940f8827f01e21bb2014c06b003a1e544fb9469057e0f1a00ec01d0051069e0358723034e175c47f41a793b215cc0068bb70aee305c4d741a392922cfa08fc1db1fe1044e8c6827e805b00d40894029805a4e5c01441138c7208f404f408d90f637742248a5c80b7364417d9404805307c413e400d8aee0ebc16e800d0052047a01cc08d0b1100a60068055009e01ac13f87230dca152c3b5400d875e0b7416d82d90e261d0c035802900723c2465b945d1f160034759403980720ebc38985270052073c852869b00461dfa01cc3af00521c4c7008527039e008c2ba8039013e016c13180590a9e15cc3b08e37281a120202dc3af0e2600a40118527039e00e404f85750aee15c403580cd00b60254029854f0ae61d845b08267018a1a6c92f87bf05f60f1c0c340c5a81e0d0c1af409f8d3a2554350405b8052027c2a4805a813f01ac3918abd0052149c2b88577039e03342ba818680730ebc16c8029003a0b7416d87130e8601ac2e78f0917fa32dc6258f8b001a30e413f4029875e0b6c16e8029007239442b980c50aea38da01cc3af05b60b74035802904fa00dc2b9852b018a15c438985270e4632dc2a785770ec215d40668039030e027c1328690813f0c3417f83c480730b640668b6100d6311416e817505b609f401b87130aae480c34b874300721e1c18586908073480c26e81a317d6027c58c4029875e1c4ca5a8573075e1c4c16d82dd0ae20b6401b840700520a5c08985770aae156c90184dd034e001c741839305fa00e20d3c2db03e1044e1d782db05ba044a014c3af05b60b740148113881607c2014c3af02260c3c18682db05ba00dc203802912621c4c2af9203007207c2089c113075e0b6c16e80370e261d0c293856f07c2138c34d86a104c609ac36d80f4822700a44988577075e0b6c16e8037080e15c416c8713059e149c05f8149242a3b942ba83d907c20f8c3b08113073e51a2089c6a1045a1a6c355906f0226031c1eb8b6e82271d3446a8113106a2d0478d8b86822723141b481a680530ebc16e82db05b21c4c3a185270e46022401b8029033e052490a82650ae60f6465b811280530ebc16e8028875f15d42b98e3b137a18ac348431381f608360d780c6840f2abc0da8ad6830f30545294105820a061c0034203865e2a520c3c7fd187e437c9f04007820a4e5c003939d187e18ac15793f10dda098c061412f8aee1762003c68b272e04141d780070e9100ee0af8392800f0c4c07880f301b21a043c8873d0e420b949ae82bb0c560abc7428c3f04061af420d931705f649242d58003048e04bc54489031bda0a2415c8825229a200c103820d000e00ec5d28074825f0b941dd812f1c0a3ee481e8f752082061c32b8153139904be5d58221050a37145348e191c42020409743bb97562ecc4818ded00fe0a241108a69025e38621d7c6810ffa1a2c21f8c490c5a0ebc36d869a875f1e449cb86810d161ff421f803500460be4316865103d62fb461c86ec8727469c0634105855e04121c8c5511d5904161be825102090e2e0da8b4e8707189c1c140bb817e030405d82cb17821bb21c2ccc30ed50db60e38a7886ab10942254353883e014c13f4351858e07b21a6ca0726790cf636380d70f0e0a6c375432f999a365411182211de903de11180f685df0bbc70e4329865228840da8a24865306b457f43278dba35fc14d869886431d4491743158ce2277a189c7fd17da1872179c68f0ffa1ccc3c786bd05761e147918c390dd6185ca2c8a5105423f5a175c5b90bba40ba173c11b15190b5e1fa88cc80974e5c02542d5a7022b4a064c0c906d90b0665d831482fb1c2c0be41738b9605ca15bc6a909350a5e2948fc684e701a44a04043807a010a083c107127d0026366800884cb1cfc21d425ba076163a11bc71b1935087601f8f6683830aa416041138fe6044a0bec705064105ce354849c82db0dbc26c414b85b209bc18941338e560dc43d94115807e327c10e411185be2ed2087ca0702e104268ea8bd481fb193c55c87e2806702f402480b9171a00cc0a68a9101f62c94057833117121a045c581ff01f903ee05c8b8d009204240878b8900e203ea087c68b01722e340848b8b0e5200cc5488049017a2d6c039874711b6459c42f810f0d5637ec2748451089e0fb432b8b0f044d) (ReplayFast.packedGroup 6 0xd943908a9b25c904be36d80fd067a1c84a02830505f62f8497240fda80a1e7c39083650ed603f46fd812f0d160d04049823f25ca440c70b41fd8aee0cc45e440fd86ca1c8455e81fd0c9e1f8c1a0868901fa12c418c887f220507f634586891b220cc41af812f0d021a5c36d935d01260cf439081fd0fa208fc2ae831c83fb0b1c1d682471bc2368c031815b01d20a14a02824f12a606242a2907703f90d7e355940506d21a2c1a0868916c223145b1412f81260cf43cf83650e421a241af8d910ed604bc198435f86ca0b1c13d879f0e421dac2549246867b1a2c3cf872106ca1daca0281c10df20d0465d833d102236445e381e903ce193405f84690096491c1d5847f139d0cf619e879f0e420d943b582c717910cf63909405067a0bec57b433d867a14bc1a0940522b61e7c39083650ed6070437c835f0d2e16d21afc1a500960eaa19ec79f0e420d9404986f91bf641bc6c88dfb0f3e1c841b2876b280a070437c8341197618ac025904725ca0eac19e85a303d2273a1a0cc3f197610bc01480930e4243142ec86bd0f590cf63f187ed27390cce3aa92648653181c6189468861f3d4458d42a1a7c20fa435e87490c561e44390873b05760414a08878505420b547eb834f07210c361c786c914090bfe7fd801285fb1d3446a8719117a410c28042f78e422a7203ec07d24c5087603e821c85e701f43e642ed80fa0cca162c07d1d89005e03e8016805701f4015406780fa019a15fc07d1e790a2e03e91ac81ff01f407f427d80fa24b2139c07d17d109be03e8e9684bf01f46dd425d80fa37da12cc07d2229091603e87ce848301f43ec423180fa4792117c07d115108a603e914283fb01f489541f180fa43ea0e4c1c90c761d145448a1103c207c45ab8dbd16aa07560c98690839307f40e4863b071a14345b1916511aa07c47bb81d528a2033423d85bf16b107f60a6863b071a2d8c5ab8dbd16aa142c2d0915f16b2047423d806914b218da0f8c00d15c50756353862083930bb43ce814d0c764dc4a2886bb03920fbc0f681f104d2064c11c826300aa08143758a770686398466585f10e0e16bc2d0819d2276535a0e9c0930d21064619480ef03a9060e3a98b0282970b5c1f24129845e3622012c5830eda15ec04f8683004a18ec2ba8b731d3a0fdc5548885116207ea012c7332702009435e8823034a3c7a012c025018b1ff406241218ea21efa062c73318721a1c61c878f0e661c7c06086c9067a35fc150806b137209ea012c6a30ea21db404f84410e6618ec38f868302421b9c36d8f1f0aae186426b85190aea01ac2ad855101e21064012827f02fa0c5c1f780c50d3504863b6812117da15d42bd802482434e0409086ec804b2dcc01286831705009604f8e9d170e262c01281290e3a1a9c574806b05e6386a094c3f70dea1d642e04103a70202ec217409f970e027c081838d0d1e2e12081c68b048230da04fcb59013e1a2c0818b80813f027c0948b5902961a2c5c0414b966e1d5c5b386a502960644206414b96ce1a947db93610d0a218a094c09f02520e344c58b49166e1a140a58b830e7a0e7487888df1096082a0a5c0af179e1a1463587b715a1027e04f81298d162d6204fc38d0e8a1a1415781d3015e0cb404f411b83da033204fcbcf18d604a456840918d2e12d2043d2e50b3e1daa042c4d7075102065b7809115e101fe3a688d3211623544468881010a01fc04040858bbe1ab430d408380c6017c114408180fa450c0408b730b2a148c29287a8810301f429e85210a3e446a03fc74d11a6422c46a888103fa1abc04389d10df614f45b9407d83064e6403e809f075a15c40da804880fb046c03f888d12fa0afc03e864b106a027c040808312e24be43a7833f134a25b41b483d480ff052c042895f03b6206c04f807f01060964158893a8297097c0a54085930a02140c18013111a09cc15f4085934a020441a809f01064be40428081111a4afc0c18013013e024c4b88069036a27e20a5c88d106a027c0408085010627c44f392bf13fa09cc0348a0f25f2271208dc86d1036060c38c808500fe020c241811b130a171c0a58231002625ac354825d093222f415684e90ea61bb450742319036076c122895e8297120c0a580cd0305052e241814b111a20d404f807d0106265c4b682bf210a09bc4b8414b8906223441a809f00fa02040418997057e1c8431581e903ce052c234897125f226941a0873d0461091603f80832985046e436828b1309027e122818304fa027c4ba818322ca2694a35811a848b027c122818284fb02bc04f89b50e561d1c0c142458d02046e878899c813f25d446a809f048a046c184899704bf206c03f808312be1a9c63c825e8237265c13e811b13090a2e042807f0d4a4bf208dc183015e20d43f88081010625c408d85c914e20cfc192828b12bd09f60b78182848b235413e88d5111a020404282c500e20df44cb8245040a0bdc4e189cb1b562ce2162c183015e265a13ec88d057d09160c1836512be1a9c4d2827d2085027e16288d507a2027c12280690095091646a888d0e421e7c4e385b7012600cc0408085131216642ee85db2052269204fc79f06c2223404f806914920afa04fc62b0e421e7c4e3808100fe020c6d082fd07d2091404f85a51cfd091617e8da10f161c843cf89c70d2e50a43408c4905fe))) (q (ReplayFast.packedGroup 6 0x10ba037c71f03921c8401381ed0e4601bc063948f18fe055479b406f804e049438f872103da0ab41da848300de31fc67b949119fa017c36e869101ce0edc686844119fe0a4c0c5406f804e04940e482190e4216ec03782e5024a01cc119800312f60802119c0270e420b9409287030e121c7c1db83230292080437386910ab615e468f84f51a4108060138721076a087c100861b0bb619e40778a748403087c01f82931b362024890885d0f761d94390871f0dce1a446108441181e36b490084371ac101ce3908027076a120c38f807280df009c39083b509061c7c092806f00e732046428063076e1b9c36e8691190e324464b844101d60804148807c80df009c39081c904760ed4241812500be08cc1db82a300e601bc10f86e70dba345c6918d1f052a062e0c5807c85471c8454942338e421c0c384831b063e000c1b4855f043e231469f865715b1086638f872103da0cc46428cfd0006523c10f80af152508562658602841f35042238d3e83931c8438f818f8b021a42092c027159a0a64390872304320854010803102d61604092818f18fe321411d8307029e31ea0c7c581004e1c8c0c780b10dba07240eac721060e0c442ad8cfd1a8e34ec6a287710b750726063815302aa32e20c7c0270e421c7ca4780c702aa32f20b5c7210e3e1a42023c047031e2d7a023c16b03aa1a8c023820f1685011e544804703aa194c5a1816b058e20449ae8320808f0a5c0b581d50d122d740e4850d00d6011c1028b55046e2d5a107c20f00d60752107c16b0d122d7431381c902d61a245ae81db0a1a3b1c3528b5502d6011c11941d582d61a240e4850d16ba2a241c18ae2839305ac2e4857516ad063e341816b82d62d745b080af02d62d84107818f0e321d3446b850d03921fec5208b5d0d4a2d542858ae316c21e740e981930d764dc49cd80cc839339ac5b08b5d0392031c57181d50b0e20520c7cb6102d6083c5ae879f05460b84189830f031d0c4e2db8e9d0e46430a187cb6102d62d7410782a3006605ac5ae8b610e321d3446b850d0ff61a9417082c716c205ac3cf874d11a6422c55f86910d7618c45aa892516b10b865b0816b041e2b8a151c1c9018e0c946c88ae2841f1d3446a8b5d01de1a9c0e480c70a1a512c2c38b5682d72d840b582a30126061c123874d11a6422c46a888d110218ac38c850d16c600cc735856d16aa0b84107939d01ba0fb45ab853d1252146c9778b5885c3024c01983d111a1083e0498033030e2d8c9508b3108ce11ec1078b5882d705ac151c00715c505ae5b0818702d62c7439580930c5614343408a890e8e3d84354803316ae2d8c5aa8b5f0496519c5ac8069166105ae1238187163a18ac0b580930d022a245a18b631cd62d7c821946715423eb4598416b81ba076c58e8681151205ac5af413b805202c208bd2eb054502c60818745030e0b84717873b0eda00cc3c886bd10464e043c283690d2206941c587290e8e235446f88811096240407780af055e0e745f386ed055a0ec45a38ae1016202cc5a283130c0211d47ed8fdd0e22110427d809f061e3b5c04d811702762ada187c4b51aaa0fb4494809e85df0da404b42e1830e1a141c682e105de38bc081873b01f61eac3a688df1096235441a88ad0d964a1408183f712421bec37f946f0c8a0e7441182af045a076c1b480cd0676082c59742ef85c238bc08188f501f50b8608180af1c5e240213ac2df1831099636887d484b31c2c38792c70f024b22081c25901fa040a12cc2a10205085e07c827c8377435c3a64103820606ea0f4cf6b06a506ee47081e9042e362436b873903762f6a10bc1e911c214141c387b90d861ce43ca842903cd07a6a3588e083cf1e543c387ad1ca506ee2fe873b0d7a39ba0c3c007054105ae832917721e1021e0b583588097065c12c40078376021c07e80070096260463082e1176e1b0477280bf15b5001e0dd80870c9e1a2c07e8093030e1d2415d826304721bb483780070741061e344818701fa2414132418781fa1a241328681010e079c6fc81bb0c9e19340f4868b042e0cb400181b5030d085e74a88db10be4e5c39081b5168a2d0c5a984ef160a2d240068c6f168e0fac1f983548377085c1b181bb0d82259210bc0870c9e1c8410b826304d60244972822b0dc606f2115ca9b0dd5024636d8090842f021c32687210d3a491c36e8c25095209ea0ddc0870c9e19343b490cf04ea06ec34e4187861e2a1a084c2c92901021e08480870e4201ac5e8939d0dba1b947d992e48213021c34587210c564e7497684b1094e123461292e481671e447f5822b0dd5021e0358681016600343458093020a03f40098689030e050c10b87210c564e7443f876b1e8a04242ec82cf1e96167c2ed8087248e1aac116835b16a245cc59f421781661a2c3b186d90dca09fc0068ab12739042600689bb0bb102ce34480fd065a024c340868b01664d74216821914123c9c98c40b38d16024c00986890d02085c0018109152a000c5cb81ff01662efc5e284ef05dd085e340862f042e1a2407e832d0026000c5cb812f952a07fc59540fd825e03f419e836501261c8455e800d0bb104be163812f12220d0499380990d2e1f8c32784b4868303f465d8341013a50121a0c2c7025e1afc488412f858e1e7c36d8341025e3b64972412f825e36421a0c6db0f3e) (q (ReplayFast.packedGroup 6 0x9c3b280f91b7e1f7c0bf8101194e12e411081451949040603080e3015201dc01580270e421c7c25181011a661b6c34884c90ce2012ca428d10820302a40c6806101c601dc02f87210e3e0884080949f02a90406390918906da343c68e84c9130d038601387210e061c7c39187071a5e0384285825b0b1e157c0a6815d19ba331c6df90bd0f8205fc0659147195a34041b68d1881c31c0c38f87230e0e038412d858f247a0574078948b198d038630580e1020213442648d5d1c3e354a080c60b01c2040436d8d5c8203157c66e81530c1606340138d2f01ca017c38f828901e708bc3fa818b075a4e12070c18d004e34bc072805f1aa21b6c2668d5d002e0a243ef8241113e038466e814102a605746cf8cc681c30634390871f0e46056c2f387711a92462c1818347198d02a603b804700de018401587210e061c7c391870701c233942af825b0152358a070c12b004e34dc390871f01c208843488d210ce22452070c1530312009c69b86db1ae20a2407280470e3e03846ad8041088a0afc0798d6309960eb46b48423028a194c6909235248903860138d3705121c843918419093e12b46b48215196901de232802a80df00ac232806f00c200ac3908723008e01dc28584191a7a11142af8d3e80ef011c3b287210ece1d7c38f872301c205642af83851a7e111469e841902fe01da079c0e51bdd01be01580611a8a009c66d8d2b032e1b6c6a3828909a203cc02f80271a56039411787bb046242f43b287670ebe032c6cf827319fa0e1403780028153111428584191ab501860548c95005613a4390871f0e4624542128459008e018428584191912309c3a68101089d018622c8c7b0e3e1c8c2c78c85029a065c03080271906057463b8d9f0fbe1b6c64b814989a2005a054cc9500561c7c39181e30abe02a4232858e8153322c2668065004e320c390871f0e4614442858419191206341e786db192e005c033d141056a10ca015c02b190a00ac0db8c7b0abe322c0328c91192a130c076871f02b6019c644882722820cc418183070432321a033c02b036e31ec0ad87650ebe1c7c391846303c900ae0db80270ebe1bac390871f0e46017ca4a81c7029208040158441088e11240e4841917ea02a4241820f1ac634c42c791510986182c6a5806709ed00ae023845d008e009c231802b1a7e34f469583cf00820ce4111822119fa47b4001402b804e1c7c1988303060e08a46a88d2f1ab6352468c84c1050e0664110802a8453009c02082291ac634c46a58d1b098606641438221051508a6020805f004e130441383cf22820ce410f82191a6e0884690421f804e345c1108d2c8433009c0cc825f04520a1c6884201804e525438f8d6d1a82157c6b084cd0402011c23183311aae0c0c18392511a9a347c8a0825e84031d943af871f0e4611040f2c6230b1d0526013875f0dd606dc0e385810abe056c0a441d58b02011a0e4c55f0371071e381870719c6243c48a80470152112466e406790e60a1c03341b99aa2355c2238c88826f009c69a8c83026e34ca0dbc12b004e1d7c37587210e061c7c383890f122a19a434840ed804e52540768c82831706340dc415582aa062c63f822119ed062e1118cf482ab009c6418cfb043e3442073c0270e421d9c0e380e68293083c02341418e3e1c8c2c786191229036e69c80271a5e34c467d89791a2101ce01380e501b6329a026c0731912013463f40e7976a07b202cc059004e1c843b3872303da0fbc9568421095a044a03bcd3d095a32a2039c041007e3402037c05503c9009e037870500e6009c2af86dd1cd9009e039802701ce01bc3818709063e0edca3a407380e601dc0a0814d0e4605540a98123197105060a6872318f6048c0a74135829a1c84391815502a632e41a68cd481e703cc66d4077804e039c390830700ee0d4467e4077804e039c037866b1426076c16381d480e7009c0398143018d01ce039802701ce031c1928c8480e7039c0138073018e0c940af916f19f901ce01380e70e4201cc66d8325058e08ea039c0e3007e01bc33889150bb6009c073866b14260b941d687210e121c7c3918189026a1f7c85e87f70f8206e403b860b08820b1c2c7948f0b7638f4816402781ce01bc32982ad0e421c1438f802705860b2c0f69497085e1a1436e86e702820edc198857d029239b421e80d700e60724a4781f9015e16ec390871f291e459446a81b7110222340c541c9a922335467f8d0d19ee1314370418b8e421c8ca468b77173a062a0dbc7051249062e3908b808293039c1db80470e4207b403787090e3e1c8ca1491690ce2291c0108035083e02346e4948f049216ec1ba80af167505060378685008e1b9c6a081411a7e111c642414181ce1c8401381ed0e3e33f4a4781f90aae351433c860f006504965ee80af11d9039e073802717521c7c19687210e4607b467e948f185e092405891bb0b760dc469d40e78e061c2438f80e705360a649a440e7804e3c44073857d024a1c840f691830282328c0ae817f197905062be87210469049639081ed046a33f2073c72103da1d9438f833529a21e8c61780e7047503ce0a98c8480e71d9c38f814102920cc44df406f839201bc38f80270eca1c840f687a329a20cd411d8c2f00e603cc073c153036e336c483948c80e71c1499882cc80df1c14165806f296a) (ReplayFast.packedGroup 6 0xfe01a8155005e006c220802700e600fc1d98d311a0602846574075803601d4015819f08ca462401580270ebe1bac07a891c807f00d40aa801b0882009c6998d1d1a0a32c4142803f0143094c9dd40778056067c044802f003611043828c8b191a131c1e9869b03a2036428a8c91014212142318c8880eb1c14350406f8056176c013876718fe09dc020406788c6006a030c4650dd50166390871f024900d600d8465005e006c220802b0bb6009c39087670ebe1c8c375868523da1aac79f8f5926ba09dc0108035008231fc6838cfb1a064d1c67c8cfd00be130414183070602335467f8195130e09148a084830842209c68040418e421c7c391948f01620102029c7830552069a022c32d1a75010630d85ba806f006c2208027006e34bc7928d18806f009ca4a801b088204dc7928d1d19da347a00dc01b190a006c01587230e3e00bc6458047006e32242218c910c32156c63d86db192e133c0138c830512163c0a6815d042e31da01bc01b005600dc2ad8c7a806f05ac39087230832006c0178c8b008200dc9208c73090601940138c830056176c39087670e3e1c8c63f827f02aa0114a4787c7016219ac2dd8c9711e6133c16240418ca61c843918419004e320c3af84ad00a609c43758c91083e323433580ed097e0fbc6408c7f031203fa01bc7230e421064241801b248231cc0138c8318fe122414486bb192d00be2ab802a803700ac2ab80470056176c390871f0e46006c0178449088a2f346b086191d3a06ec513402f808e1c8439184190056009c38f81b91a5e354430c86db0b1e35742ad814d0512133c66e827d1a7a03e40ae8cc68037011c01580270eca1c8438f8723090600bc01b801b089211146b08d310c321b6c2c78d650ab60a2466f80411a06088c2448caf0946357c26581f08083009c2228d310892358436d8d6505120534287802b0e421c8c020822100b2281c68d8085127e0db47754041804e111469880e500821c8403a87c3105249fc15c4059804e34c411080591a35006e02387230e421d94017802b004e1c7c0dc8d2f1aa2186428780e50db6163c6ae855b029a0a242678cdd27ba33bc042801b044608846808d1900b30a7c073401b99ba009c69786db1aba0a2400d81f11a01006e66e80271a5e1b6c6ae8289029a0394287802b09ae1c8c00d8cad00a249cc12382b91bca2094663914d092d006e0138d2f1aba0a2424187650e421c243b3875f011e006c30184b9048e065432c85a903de35244ed8176806f120c01580270e421c7c39180371a62018430c84ad0b1e32bc0a680590036091c12981f31a0501660138d31044601646814061804e34c439187210eca00ac3af871f0dd63584030858f0ab6053466f8067096e357c02984bf083e00d48f58d1b031209ca033c7230e42019a030c7230e4201846af806787b609c4522813880c300ac3058d61004e34c407287210e462fd4241805f0bb6119c25f90ab0cde21dc43a8873079a1f7c43282c508d6352c2c881a502e2156c8638cf119be184490e40378e421c8c023802b088e018428580670cde359c1e684c700de341c01b81530ab6338a037c72107dd00de0138d350906032c01b87ba80cf1c8439183db04e2291409340618e461c840238447090600ac013871f0b1e156c0a680671a6a338c0308d6707b609c47b58cb301ee341a030c047088e009c69a875f0dd60534390872317ea119c263816b0cd6018468f818504e5018601584e50eca1c1c36180610c11019e287802b0e3e1c8c3908765005e1c1438186db00ce0aac30282a502ad019e01584d70e121d9c0338069269e1822033c6db095a01cc24f802b09ae1c7c391858f029a156c02384470e422fd42ed806f0c123a0c09880d1030a01dc03387231d3a009c39087670e3e016413f81d709d6523ca468f7b0b75019e1e984c70e421c7c0338c4280ef009c6998d6b19c233cc14484cf27b901be24f87230e422fd43b28707080901860348404805701dc391872100c201bc38387030e3e00ac20c850b04b6127ca2890a280c300ac03780770152018407080f1008e1114390871f0e46142c5e681490db6038c7c98047088a03cc66f815b018d038e36d8047088a1c8438f87230a162f340a4818d01c6145c095815301e635940a0828909a2057410e8cc91a0605fc7728cae81e71c84391804101e613442648d6b028a252c69140f3831a0bb407982890506348c0808d2881e70634071860b00be1c7c0794149831a038c305805f004e1c7c69886db0abe34e466c84d102a6052411887f90316074c331865305e505260138d39290a0a3c6888d25020319c49ae40f180ee011c030802b00de02a407080270e421c0c38f87230e0e096c2c7855f029a05740718101179a2f5c91e80f1019a1b6c90d81491a72344466c8cc109a2521407c804a82931c84391921b0786088465f817f1949040603780770e3e1c8c2c7815d029a1c1c381825b0abe018401580a9004e038c0c681011972330436d8cd30512134410e825d04e632f41728315197d0406054818d00ee1c7c391858f029a01bc383870304b6157c030802b00be009c080898f0f7645343ed8d9f19b21b6c0a48ce6820301bc03b87070e061c7c391825b0abe018401387210202336411086910ce2335a080c0770e3e1c8c2c7814d00de1c1c381825b00c2)))) (q (q (ReplayFast.packedGroup 6 0x1ce00d8061002601bc003804701263c542b38bd713ca37642d28eea8097018403780930e8a163c03093f30dba1b6c340801300de001c87c8f3b0e8a3c542b38db5008e15842ac8043829a1efc6f08da30ffe093c2a2832d01d20a1402180f900960eb46f98e3880df01843a2804700de1a0431580dd21f24ae479d807700e627ac75540738c9e43e465b807300f31b6c1a192e480ef0184037862b01ba193c3a280930aee01d6586891880e73c3c3df406f800e0182033c8d50c56024c05880330e322c845968add04961d4c2b6802507022c7a030c0af005d017635e894c805f00bc00b8b26805f011c00d80af164e01740818b95152601841da85d51bb200bc59d4061820602bc5ca916511aa220400d83650f3e307c01280af0cfe298c5b5902116ed017600d879f02062e548b288d3211623544408835133200cc02e8365058e2afc01283090ed62ddc2e88b6b07e63f540bc88c703962cea02ec103172a2a4c8b288d5110200cc44683b5005e2cec0348fad004a2e745bb402fa8ce00bc5c840418e9a23544468033172a05e46d540358036072c6ec402fa2ca235441a83a5006a515a012c02f008200942c68b8480b314ec023404d87ee011a012c02f00b201347b98025169202c45c3802f0e9a0bf446986a70d4a422c5748b670f3a142c2ea8053166e45c44ff40418082031a02cc093170101362b8802e808300940d68b48805f19cc012c04d008200bc0128b850e9a23544568103170e1d4c46b87d300662ba405a8b6700b2006c3d080930a1607ec3a086310d7651c4714938d0aa650fa02cc071005d014e00d8180809b006c02687a106ca03f45c09095004a2e140818f2f16ce1a9417e404d808200ca022d3970089010601780710c1600945c2874d11aa22040818b870ea63ec459b804117022a040778b6715d20d9400682c716e60134010809b04f608b402986ff059e248429f804702ce1a1419292b280a700945c2874d11aa20d435a404d805e00945c2898b009a0b6c16e8e4b007210d471b404d80362e040778ae9058e1e7c861836513161d0c3a688db1176040c5c38727009a18c455b8b83028e11bc00d82c70f3e430c04c84b1095212bc25986ab0d7e3b4404e81f70645013600d8c6f174608f408984a908c1010600d8025170a182c7d8898b005e01c43a1874d11a6422c46a888102062e1c3a988d70fa618ac74280fd0d0205d457480b516ce1a2c13c804516e60bdc0268e4b1af2146c29f853d02ce0fb41928041284a43ca026c0710d0203f452f80470e9a235c0818b870fa61d4c57480b516ce18ac17f841500a23baa022ce850c56149c2eb8da512b5010631580930f3e503401f8369013a1de435587ac807f0c941e040358d560d2a017c01b004a2e140578b8101fa2ba4591803516e6024c0198103170e1d4c395803f0d163d04315874711b622ec8b388d51102011c7d8879f151e1a045c18db528ce07fc59b8361138e00a4020939d03b607ac406822700a2095c0178ea480830fb4252853d14fa1a6a01fc0931f6203f45748103007e2e1a01ac0931f6203f45748103170e00d401fc03716cd00f63458046806f1aa4821403582062e1c7d68681166e2e0ca338a8e804b15ec2c180b9035e00943b6805c804b2e1c012894e805f4594469882b11b622ec3938449088a4074330865f0ee21b12015c395021d00a631c803104860b7c13a80ab1d95005e17280af169a1cac00b80b10052175c3a388df1096006c39d938111fe0aec105839904a100a600b80b10052046a00bc01705ca02bc5ca4017802e0dc43958747118a23cc46988df1056212c1d8828909a20dc40c680e90d66210c44e824104de018c178401786e20b943a28653002e04cc156879d118a1aac82286ea802f02bc0da872b0e8e237c42588d310560dc446286ad11e6280c1d881ad0352005c3ef8ad503fe434c17882d31b71009e1fc8ff08037006c2bc801b004e1d7c030802b007a069401b8035004e1d9438486ab09ca014c3c182a90db647f434b808b10d24a0417283ad005e321469580030a8e349a017c02f00361604172803d006e009c18180f504e2011401f8d351a6234bc675804119b1011601b802f0e421c8c6458c7b1922322463e806f019e281c99e814e807f00dc01a802f007e346c68c8d1f19ae33a4020c153019d00fe00d8441022a04d4063403d807e00d4384871f007a025c022403d804e00fc69680351a2e0a1464380e5043e006c22087210e460eb415e8825229a4fbc83f807b007a33fc0a6834d198900fe02082ab0db600fa020c703006a00ac38486d50e1200dc3b38359004e1d7c1e38058807f009c3764037807e00ac01b85a90112006c02085150a22141c04283430cb20e741868023021a0762020c0370056006c01385790dda196201fc02b006e16a426e801b004e1d943908767007e09fc08983ef140e120472f90f4807f00ac01b801b0e3e1c8c2bc865901622bc4391801b0af23a7401b84670056176c0b085a9088219643b6809f0b32223c457871f01621a145cb87211eaa2e4a01bc077007e006c033803500ea05540268441004e525403c87c510fa00dc3af86eb0d56091c00d802b0bb6156c2c080c7008204d201fc01b00ce01d4026803502aa01dc0158089005e110401385150a0e021436d8281007e255c12393bb01b5) (q (ReplayFast.packedGroup 6 0x3ae3a688d501a2076c07740d18092033203ec04903f21e7c0078365009201f407586a50232034408941198e9a23540ed807d01df03ac0df8a8116e903ae0248b6480fb076c0078119001e01243a688d500fa011c07583f906ca039434280b118aa02b470980250b9a06bc07d40eb915a191432486270d4a1a145b6407d801e0d943a688d5110222b402481f903b603942db82d70c8a4bfc45686490d4a2d92033c00d001d018e63a81f5047e01b40338be3158a11d435f84ff09cd00663a688df109645d47be801880930494057800f01de01242768116809304ac09280af0e9a003c012800d026e1a14057874d024a04ac012800f001a04dc22080b10092018c2bf874d11a6422c241801513a20da414a86f701d601f458240eb86e60ddc597407d81d601f2031c06300ca24dc4cd413780922354440804720fa1eaa095c125001e175405080cb04a10496057800f00ee03ec1b2874d11a6422c163879f058229240128abf02061d3446a888116fa41f476b80470b02251207fc1d1038903be007863b18ea09444ea40158e9a234c84588c521c2389c35580fe801f0494081863b001e1a9c07783b50ae24bac095400f802a2b9c00785770ae2259c09ac1af00650056092816f0c7602bc1da800f15be00543a9874d11aa2204a2581350c7e011c83e8025282a09b4297823b06d225fc1928ac6826b18ec09283b50a0e00543a688d5111a04d433a8024826b1c9c1b58e130066162c11d400f824a05bc31d83b5002a1d3446a888d115a1d1456f800f0c4a18c432186450eb60fb47608ae707ee011c28390d9004a14740b2836b0b3638b4019400f824a05bc56f8a750c760ed40f680150e8a04d42b985d7143204dc012915902ca3eac03c86911546003a09ac1250c760ed400a874d11aa22b4573813907da0fdc02385070d0a436457780252626092c019858b174204d209cc74d11aa220445686490c8a1d6c97f4137824a05bc4b08279015e0acc2098c2c802b04940818af301de04943a688d50d4e206c45681030c7607b42dd83b5002a4c4c324850b17320fb425d8fe326e104ce2d68024824b049430580ef1dc504c638c88bd20864dea092c033026204941b380a082631d3446a88ad019a076c0df81330d4a19241fc81311e1a3ddc5734133815e03340ed81bf0e9a2354456863b14d64c4c5728b6d1eee1d0479786771e190496099863b024a0642099c571026600942df87550e9a23540928f770e9a23544718ae7026b220476b4133815e0b6409280870c4a01a43a688d5115a18ec06681db0c862be40d688f082630fd42c2804682573dcc17e41258afa04942bb80ef0a69049629c87190e9a235409280cd03b606fc53581279e1a22f2092c1250e9a23544408069004a41f42bc8046824b02bc0778ee301f504563528ac0822702c47b882fc82032e542ca80fa80c31a1403040ff8ef6009207cc3f3008d03de39d8c3f05aa1e2c06c40778baa01da079c06b00e503c682e90590b263f02076c2e71429004600880248037006c11540e980360c72073c01b1825039600d8abc81c7006c62f40e18036332a06dc01b11fd036600d8bac81a3006c60f40cf80363d22065c01b1e6902d600d90c48157006c5cf40a98036273a053c01b062d028600d8208813f006c1d3409b80360c2a04bc01b2871022e00d943e8113006c81f4087803626ea042c01b1c9d020e00d8dd880ff006c966407b8036218203cc01b077d01de00d89b680eb006c91d407380361daa037c01b0e2d019e63a86f7047e01b461a8c5c80974e5c8c040438ba2009200fc061000e010c030868100964e7487c8f3b00de02c400f80a7004a076c023809312561d1c46d916711ae36d438c80bd0666019c54b8b9915e62cb40ff8227044a35cc22282570c8e3a9a033c061003e012c05380250d0224ac3a3862b0496010c030868100964e7487c8f3b0e8a01bc00f80a7004a011c049892b0e8e234c84588d5111a2dd44e88b050d56110c2248a6125ca46242338d8502f636aa021c0610d02012c9ce90f91e761d14037801f014e0094023809312561d1c46e88a711a6422c46a888d11023a7402189290d562dd45bc92e52846119c03a814d00ce2c146d585dd0d5e13a427893dd0a8a156c127406781622df2025c06100de1a04058892b0e8e235444083ed009600944948b7d00c201bc0498e9d0c561a04495874711b6459c1f6804b11aa2204012892916ea2de438c88d706662234469908b00e62b9c03b801f00861aac97284a708ce193c6da8dab00ce05ec0a84077816209540ee81df01062df40d581b300fd01ce01289291519012e030801f00de02c41c04043804a02c44948b7513a22df200fc06100de004c09e801b00c2004c9cb874500de024c0238681000e43e479d801f0bb2030c03c8dd900e5007e00d80610d02004c315806f000e43e479d87451e2a007c2b38093008e14bc02190b10e2e0b8c025825b174e05fc5d9404b80364e5c02385ff0096298497283490b3e2af491d8073865a1efa025c6db0dba39ea021c0610d02004c037800721f23cec3a28f150ace36d402380930b1e15842ac804b0db61b74021404b8e8a018403780930026001c2b0858f0ace057c03092e508fa1d14009800700961c3c340862b21f23cec196879f00e64e3437589e50596371c1db83bd010d) (ReplayFast.packedGroup 6 0xb1c01683650f3e501400e805103fa020a028cf912206292428c402da80a0144016823900de034c65d8d91013a1604198406f99761b3a028c02d06ca039465d82c701fa09ec13b8ec900a212a45038460805b02ec048806f058e0d9413d80951b22501413b80e5197603f40e58bb507de00b450391030c7202a42d1846080df030405f80bb047e01bc1d5831880df0b1c1b280e519761e7c28a8685012208f4375869526ba025c7708365012a36c41e3830505f601bc055852d0bb1025e163836501ca174c3f2804b024603d4135808481230b1c3cf85150dd603f499380990122103c237400180022e4a044c001025d02060008080810f000410340858002080a03ec001034501de0008b9680eb0004a47406780023e6a032c001293101860008c4c80bf0004613405b80022f3202bc00114e5013e00089768097000448b40498002311a020c0011f3100f600089a2807300044cf402f80022dba015c0011815007e0008b508037000459f401580022caa009c00116f5003e0008b9a801700045784009952a000600580090e8a000400d8015002601ac00780e10066063c0d780ac801f002c000801b002a003c009800d16ee2dac0048b910e521d3446a8881004a384c81081d50159004e0078b9513320034035811716ee02840098024802f177403e4001801e000400a8b27172a040c00b401b8276002a000c001002b001c0054001802a0334025800b001200040078b91164e005ca3380351675005600580090002003c02f80b1002a00ac5c88999164e2e543259467167500560058025002a024c01980090016009400a8db500be02c4000874500362cb45cc81ff000603f4196401b804a002c024803d001200045908b3528ce2de200ac00f005e2c9c2b9801701622ddc03b8b95002700f4019400b80120004007801303da2e440668015003e2c9c2b9801701622ddc5ca94671676002c034801b0179005600980090e8a1a44007801303da03342b980b116ee2e5400a8025007a15e407d40158a0e19d2009c01500264e74315800907da03740c38e9511aa22040208b7d125200e2020c01505d2007c9cb8013273a102431582ff1c96024c00481871d2a02f40c3862b07021d0c012806f0a36301200ac18700121d140498e9511ba229c469908b017a4e5c87c802b0d16011c79d801515e606d457083d100ae2b9402780c308b6176c2979236802b024c05e802b0c56002456781870e8a010402d807105b215fc177801480b71a2c01590f9030e00240498e9511a6422c46a888d017a4a84233847b004a015c5a08165008a4afc5be4057a54211ec01280090c561d144e88b050d5613a49f9918913ca3e840de938c808300ac87c80090d163cec023818701263a5446a80bd0c563c547c78041009e159c9268057004a021c5fe82d917e23baa02bc8dd114e092c2ee845b16c9013e015862b272e013c7cf80c2809f00ac87c862b272e3e2c042404196e21aa42f581b505fa04c45be80af16a500e61c08024803700f4012400b8baa027a004c0090d020182004c6810016046c00580090d024dc435d94510f3a019c068400b8012019416d82d903264dc435d879d26464572004c05b001218c4a5a86bb0016006c0cd80b280371a043a6806505b2016c35d87b1004a002c01988d32116003c00d82c7172a2d3459d85dd13fd006e02d945100161aec340803900d6006a01cc79f0111002e02d86bb0f62009403282dd05b6514401c846726e20b6438a874d11a6422c3a0868103da00cc04b8d7d264643240058abf0ec21d8c000800f00ea013c02b8040809f003c25d804f00830104197405b8d02016c08d40d1819a0fbc13183430dd5016e032805b0d020226007890080cf038413480cc80cb01943188857010e1d04037851b00ce03ec2ea879d0a1618d2033c631004a02c43a68681001e30145ca406580ca18c4043802510ae02c43a0806f0a361d34469908b11aa2234340800f02010196318808701121d040378065159611e4066934128a21e7476c92de80cb18c4043874100de1a0431883b528a21e7409692de80bf15cc00f40378ae200ca005c00f1729000603380370c56002c00080b11f3e007a000ca9700ce001c0004049804a177414e8980807b459446a888d11022e72000c75300921c64000874d11aa1df453a400b8d16019a000c067007a019c8b288d32116236c42f88d5111a220424180490b8a00dc19b800f087206ac015806905ca00945828e2713a206d4278829506f220ec41e885104622e7402f800100160194200844c815f173c0414037809206d454380af006e15cc00f806701fa09e40224037809217140338a8b01a22a5c003803714e903460c38066815f2a140078a9301622a5c024860b1d3a02c41dc8a8d1f6a459446a888d06d606d40128a8701fa29d43548381151501f6270802480cf003c54940498066003c0498a9280571a2c00f40198bb201ca007c0af00ce02bc00780d103b601245b281bf0e9a235402487190d4a049a007c74d11aa22b406881db0162012408a8b710e9a235403e80d103b622b4075811501de1e74469908b106a01240078b3302da006432285110295003e007863b06c60b6437b92e701c200aa077c049168903ae3a688d5115a03440ed807d009203ac08a8b45009203440ed874d11aa22b407581150519))) (q (ReplayFast.packedGroup 6 0x1a9c000868100ee1cb4354802f012600cc00b88a31142223484587730d562bd497280250056119c7d68e45002500b600f802d00161a9c01ac00101260a5a016c02d005e1a94028402d8006003c016879d023a014c015402d852e007a015c025003601f4015801d00161a9c3548001005e024c13c8033002e058c00a802d06d60114009402d8d0201dc396801d112223ec8748773035e0da435580c727e64b943d6803f1afa11d409f8dc68057006c01c801f06de00ac4498891109620dc47d92f9269a24bc37981c30bc2178c3ba828f05ea45d2015c75b0036007c1b78251007200b4116937100ee1cb401a86ab0eea23dc47e8835109645d49a681b10352093414186ff038600ac2f0856a806b1a7c23392bf1b5600dc009402d80360dbc3ad8753067e20dc47e802d006a43a42ee8033012602840008267005d00d63ad86f10ede00aa016c36f0eb637549a186f100ee15042cd402b8b2e224c448883711f624ba00bc5db002d008e47b836906de39c400d86f70029006600c857100cd00662e48012800700640168003005638bc1c580b880331af401686890032000c71782350f2200b439987850aae00b400c868903da00ac0118bc30ea23262016c2bb0056000c01187af0069000e011878b0005008e00c8105073a1cf401586bd27020abc1be805d183a0d9c06d85b7297e167c01280d90336008c347804714be0482011c75500ee000403a86271d8e1a9c00540198f2203cc011938102d200b47178791187e0062016c0232702000c067878b02d20432011c73d04b2000a00cc00d00d60062001c02d00061ccc01587910d1e1ff4027837b00aa008c2a887850082011c34487510db600ec3df404180061ccc0168791009e00ac34787fd00aa008c2a887850a62011c024868900d60cac02086db03d21efa02ac0e9087d008e001802d0e661a243c88329004601ac4ea80c50219008e001802d009e008c34780470d1238bc3a881ed159230cc063402380061a3c024802d0e661a24015879108320be41948823121a010424f8022809f160c00140498aea000a020c02d064e000a016c0030aea00b201dc1ed008e0f9c8d3823b01a900b63fe80030e661ee401686bd03cd00b601d80030d1200b420c802b178630fc71785d9016a07b43a8922f0786160c09180ed1e5500ee3dc8a4e805b1a3c001c02b0f22000ca0d87af2535000e0158077005a0074001402d8e764e0435e82a1005a00ac02e8823034a1a4428386ed05364cec13281e6805b00bc0c3802c806b00ac03b8003865a000a016c02b00ee000475086a5005a01d400e80350076005400d801f0eae409201dc01d1c5e021a016c0010d4a00ac03b86271c5e00cc00d85c3182100ae01580f700561a0c00e402b8d0200ac282802d0d06009c57640359c5e0102016c0350d0607b401685051b121b0c39c8009245e199c3388551013500d60f68683065a141403a830106060cd4016868305ca1a140158577008e106402d8f5f1fbe3f4446c8dda805b1a14361879129461ff49c086810d063a84000802b1c5e012428280250eaa011c1568369025230e4607804f00ea42d41fa803a80571414015829b025200b4164806b0d02275406480d6805b1414015829b0e7236240169371068a022c2b189f2805b1414361802d0f5a1552016c6850d06036c282802b0536011c39c8d89263e3c4434081ed00ea51449b8810b297e02342b180e7069e022a015c50502521b0c3c886eb09fe143c61d9370804f009c006823f26e201dc00e832d0f5e000a013c01d006a009c153800100c60154015802d003a08fc9b88077004e0a9c1b18277055a37f401a8e9d06d200ec0008e9d046e244a013c035003a009c031c397021901862778046804f00d411f802d000e00ac000802700ab1a94017402b8ea6003a013d37100ee000431381db1d3a007402a802b004e2d1a02ad37100ee189c0ed8e9d1fe206d4030403ba13e00aa01ac035047e0d8c00e868b13aa00ec08488cf01be0e5407f806c80770d8c01a868b13aa08fc00e80550e260b6408384a10d3a2ad48e282a924ea0cb401d405586c61a2c0348c0d021e0d7201ac03500a3001c0004035808e01a4012823f003a4dc403b862700de004c01a81db0c8a22cc443907c806b0d8c08488cf00c6037a001c089000500b611f802d006a0d8c065809304ee014450387e880a30d8c0884035805a1e74029823f179500b61b180e1004a08143ce80530126007401680d3072a06840ce81a5065a00d402880f11246431c01d40518af2017a01ac36301c21e74029809309020fbc2f6402d806a0d8c3ce80cb03820074016403581260d8c1cd803513aa30e201ac73b27a500b61b180e10f3a014c0498adb140e17b2011c3a307421e4436486ea803b0b1c3cf801d0dd603f40168bfa803b0d9403d802d01fa0b1c3cf8091004600b45eb906f003a1e7c1b280fd00e617640288cbb058e00d434880e328a239846d883250cf5008e02a801d005a0d9416380fd0f3e07a4011846f0fda02465fd86ea80ab0074016804701fa000402a806f87ee004a02ac02d01fa0d943cf807300aa12a471b40558fc603f42378055058e0d9413d879f00e617441e38d771d0d014600e802d0b1d00760068365040a00b41b282c701fa1e7c00e86eb0d2219a40398577008e0cc42a487be803b) (q (ReplayFast.packedGroup 5 0x1d4c00f803300263a746fe802911ce2244018801b06d61a2c00680750016000c017803f0d1603e2018c011003a001a00fc003012600c401a8ef90afa048a00bc01300520162008c01f052e007c0228dfd002e0064001800f00360dbc0088093006e176c01c4017802e001a022c01f052e004c00b801907da37f40148093000201341fc8511005e002c004801121521d74047881f04c1010e0038056805717cc03b402583062ef40b08024801b18ac013802a800f000c00787530082004c0148dfd0032232445880070d0a1a0400080750085001e03b8003001e1d4c0208013005237f40068001000e024c315803b0065010e0268648808315c42bb8135018d00de0008029119222c43bb86ef0c81003600680090706002a01ac57d0ae215ec0254031801a01d2015c02d00863f2401b8133006250b2003c6890126000c003868b006a020c01580430c5637f4020939d03b6003c005802f00261d4c07c80b6808337f41f6802f001600fe00c86a9001e00cc040875300c224f201ac689006900ee3a988e511160dfc722872d08ce514403b40358012007c01a8003001a002c00f82b1001e1d4c014871b03c200ec506807726e208b400c909680771c6c0078753005222c400c88c880231d4c3aa8011001d00e600b8039005e0a5c00580190006024c00780010ea6099c40f8211001100e633c8296804b010c01685b1004900de2d98024805b11ec012402b8b9e0092013c52f0049008e3ce915c802f000c006c00d0d56005c0138972802f007400f8297003a007c007801b06de003435580071d421d4c014801911ca222c419806b0ae20384009802500fa147419f89510b35003600e801f000e3a84007800d002e00cc011801b06de1d4c014801911ca286c03e893880471e740038001001e1d4c014836303ea01fc029820500ee16dc2f680650c4e047a00bc00d004a16e400e801f000e3a84007875300520bac472836906e20dbc84d8015097a006a006c0071d42003c014800d005600cc011802f002e006462d402b801a007400f80071d42003c01480e106c6006400d836f1435008e2e1800d003a007c0038ea10002003c3a980291502008a006c00f005200f4378872f0e5a005403b868528a201ac08b800d008e119c070802f0026125401940238046286a014c003005a007400586a70d5200040178381005a007400586a9005e000c00786a70002024c01980170eb61a2c01b861309d21a0403b872d008e1e7c012802b1f5a020c1b08071002600a400a821b011200e435586dd0ee60f1c47c836911722bf41ab40398d021a2c02392e5084612946f040378006003c016801d0016) (ReplayFast.packedGroup 4 0x42bd81ce800301040008011000a048c192801d00163a746fe80030052003c009801500121d4ca25875d105a20dc003801b28ae07340154005800a004400e800b1d3a00046fe80030052001c021801b001e00cc45e88f7001a0054192820c801b219c2ed8024800b004400e800b1d3a00046fe80030052001c02180050096003c192801b002a00249c1875d06ea0b4441688370f1a00ac19d4005802200740058001010200cc00281af117e02940518f15018e0084060832504260212005c5790126004400e800103da01d401a800b0a161754006807900461a44334866b0ca6246a006c15d0245002e0498011003a07b403a803500be106477e946d01023a62000c01900220074003800d0016007c0ed80170d020002005c01f001a002c03b8003001e1d4c00681db005229bc000400b8026004400e800b0006003c6fe802901264a84315803308ce00ec6ba802d10de00bc07c82b6803f004400e800d0d1607b2006c003003e3a740078753002200740138009001600041c18077001a1a1400b40278012000c0078753003e00cc01e8013002200740058e9d1bfa00a434080770062239c3fd801b10e22244417836b039a0054013868b0e86163c0a1817d014e19441f68a9f005e01840b9400d8022007403a8003001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41681 : (runProg 6 (evenMask 217) (s41681,get4 s41681 0) p41681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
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
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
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
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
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
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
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
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h68 h78 h84 h90 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s41681 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,Z7558,(R u1 Z3 1)⟩,⟨Z930,Z4648,Z930,Z930⟩,⟨Z1737,Z5592,Z1737,Z1737⟩,⟨Z2441,(R Z6823 u68 68),Z2441,Z2441⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3708,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,(R Z5072 u84 84),Z1129,Z1129⟩,⟨Z1919,(R Z5978 u68 68),Z1919,Z1919⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6921,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u1 Z402 1),(R Z3903 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1372,Z5247,Z1372,Z1372⟩,⟨(R u120 Z2062 120),Z6370,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2948 57),Z7090,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),(R (R Z4273 u26 26) u90 90),(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨Z1580,(R (R Z5391 u26 26) u90 90),Z1580,Z1580⟩,⟨(R u108 (R u107 Z2277 107) 108),(R (R Z6721 u28 28) u68 68),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3255,(R Z7249 u28 28),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3545,Z7606,(R u65 Z22 65)⟩,⟨Z976,Z4771,Z976,Z976⟩,⟨Z1763,Z5656,Z1763,Z1763⟩,⟨(R u108 Z2497 108),(R (R Z6847 u28 28) u68 68),(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨Z296,Z3758,Z296,Z296⟩,⟨(R u71 Z1169 71),(R Z5101 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1952,Z6038,Z1952,Z1952⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6960,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z488 u78 78),Z3990,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1392,(R (R Z5317 u26 26) u90 90),Z1392,Z1392⟩,⟨(R u57 Z2093 57),Z6438,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7121,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4307 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1600,Z5421,Z1600,Z1600⟩,⟨Z2325,(R Z6742 u68 68),Z2325,Z2325⟩,⟨(R u126 Z3306 126),Z7278,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3612,(R Z7696 u28 28),(R u1 Z39 1)⟩,⟨(R u117 Z1064 117),Z4799,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1818,Z5701,Z1818,Z1818⟩,⟨(R Z2581 u52 52),(R Z6873 u68 68),(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u71 Z321 71),Z3823,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1212 120),(R Z5141 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u7 Z1984 7),Z6126,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R u117 Z2855 117) 120),Z7002,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4131 u84 84),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1472 u30 30),(R (R Z5339 u26 26) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2161,(R Z6550 u28 28),Z2161,Z2161⟩,⟨(R u121 Z3059 121),Z7152,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4380,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1653 u80 80),Z5453,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u62 Z2360 62),(R Z6765 u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3355,(R Z7354 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3658,(R Z7749 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1102 u30 30),Z4844,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u116 Z1856 116),Z5773,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2638 u52 52),Z6898,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u7 Z338 7),Z3866,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1280 121),(R (R Z5195 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2021 71),Z6210,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 Z2914 120),Z7055,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z599,(R (R Z4192 u26 26) u90 90),Z599,Z599⟩,⟨(R u126 Z1530 126),(R (R Z5361 u26 26) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6634,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u126 Z3202 126),Z7208,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z877,Z4524,Z877,Z877⟩,⟨(R u65 Z1698 65),Z5511,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2415,(R Z6801 u68 68),Z2415,Z2415⟩,⟨Z3427,Z7515,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3506,Z7580,(R u1 Z7 1)⟩,⟨Z940,Z4666,Z940,Z940⟩,⟨Z1744,Z5598,Z1744,Z1744⟩,⟨Z2451,(R Z6831 u68 68),Z2451,Z2451⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3715,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1930,(R Z5998 u68 68),Z1930,Z1930⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6925,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u65 Z422 65),Z3923,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1376,Z5257,Z1376,Z1376⟩,⟨Z2069,Z6383,Z2069,Z2069⟩,⟨(R u121 Z2953 121),Z7096,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R Z4283 u26 26) u90 90),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1584,(R (R Z5397 u26 26) u90 90),Z1584,Z1584⟩,⟨(R u108 Z2283 108),(R Z6726 u68 68),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R Z3260 u125 125),Z7257,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3550,Z7612,(R u65 Z27 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z4784 u26 26) u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1771,Z5664,Z1771,Z1771⟩,⟨(R u121 Z2535 121),(R Z6851 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3763,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),(R Z5114 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1959,(R Z6062 u28 28),Z1959,Z1959⟩,⟨(R u62 Z2792 62),Z6965,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4006,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1430,(R (R Z5322 u26 26) u90 90),Z1430,Z1430⟩,⟨(R u121 Z2115 121),Z6490,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3020 57),(R Z7128 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u16 (R u14 Z761 14) 16),Z4316,(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨Z1604,Z5431,Z1604,Z1604⟩,⟨Z2336,(R Z6748 u68 68),Z2336,Z2336⟩,⟨Z3321,Z7309,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3616,Z7712,(R u1 Z43 1)⟩,⟨Z1077,Z4813,Z1077,Z1077⟩,⟨Z1831,Z5731,Z1831,Z1831⟩,⟨(R Z2586 u52 52),Z6884,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u71 Z326 71),Z3833,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1224 120),(R Z5149 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u7 Z1992 7),Z6142,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2860 120),Z7037,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4142 u84 84),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1478,(R (R Z5344 u26 26) u90 90),Z1478,Z1478⟩,⟨(R u108 Z2173 108),Z6570,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7158,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4404,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1657 u80 80),Z5466,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6772 u68 68),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3373,Z7372,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3668,(R Z7762 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1107,Z4852,Z1107,Z1107⟩,⟨Z1876,Z5821,Z1876,Z1876⟩,⟨(R u116 Z2645 116),Z6904,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z3875,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1355,(R (R Z5200 u26 26) u90 90),Z1355,Z1355⟩,⟨Z2030,Z6242,Z2030,Z2030⟩,⟨(R u120 Z2924 120),Z7059,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨Z638,Z4230,Z638,Z638⟩,⟨Z1553,(R (R Z5366 u26 26) u90 90),Z1553,Z1553⟩,⟨(R u107 Z2233 107),Z6662,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3209 126),(R Z7217 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z909,Z4532,Z909,Z909⟩,⟨(R u65 Z1704 65),Z5519,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2427 u43 43),(R (R Z6808 u28 28) u68 68),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3445,(R Z7524 u28 28),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3517,(R Z7589 u28 28),(R u1 Z14 1)⟩,⟨Z961,Z4692,Z961,Z961⟩,⟨Z1755,Z5616,Z1755,Z1755⟩,⟨(R u16 Z2469 16),(R Z6836 u68 68),(R u16 Z2469 16),(R u16 Z2469 16)⟩⟩,⟨⟨(R u14 Z267 14),Z3739,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u7 Z1146 7),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1937,(R Z6010 u68 68),Z1937,Z1937⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6946,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u65 Z430 65),Z3947,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1384,Z5285,Z1384,Z1384⟩,⟨(R u120 Z2073 120),Z6406,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2961 121),Z7101,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4287 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1589,(R (R Z5403 u26 26) u90 90),Z1589,Z1589⟩,⟨Z2295,(R Z6732 u68 68),Z2295,Z2295⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7265,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3579,Z7636,(R u65 Z31 65)⟩,⟨Z1044,(R (R Z4788 u26 26) u90 90),Z1044,Z1044⟩,⟨(R Z1790 u43 43),Z5680,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6858 u68 68),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z310 7),Z3780,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1193,(R Z5126 u84 84),Z1193,Z1193⟩,⟨Z1968,Z6078,Z1968,Z1968⟩,⟨(R (R Z2847 u53 53) u56 56),Z6984,(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩⟩,⟨⟨Z514,Z4026,Z514,Z514⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5328 u26 26) u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6506,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3033 57),(R Z7132 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u16 (R u14 Z772 14) 16),Z4340,(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5441,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2345 u125 125),(R (R Z6754 u28 28) u68 68),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3328,Z7325,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,(R Z7735 u28 28),(R u65 Z67 65)⟩,⟨Z1086,Z4827,Z1086,Z1086⟩,⟨(R (R Z1844 u44 44) u52 52),Z5741,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2611 u118 118),Z6889,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z330 71),Z3854,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),(R Z5166 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1997 7),Z6151,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2865 117),(R Z7043 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z548,(R Z4158 u84 84),Z548,Z548⟩,⟨Z1485,(R (R Z5350 u26 26) u90 90),Z1485,Z1485⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6602,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7166,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u65 Z851 65),Z4450,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1666 1),Z5483,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2382 126),(R Z6778 u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3384,Z7493,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z160,Z3677,Z7777,Z160⟩,⟨Z1114,Z4888,Z1114,Z1114⟩,⟨(R Z1897 u53 53),Z5852,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u116 Z2649 116),Z6910,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z364 71),Z3879,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1362 u28 28),(R (R Z5206 u26 26) u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2048,Z6266,Z2048,Z2048⟩,⟨(R u57 Z2940 57),Z7065,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4259 u26 26) u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1560,(R (R Z5372 u26 26) u90 90),Z1560,Z1560⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6706,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3231,Z7224,Z3231,Z3231⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4567,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1720,Z5550,Z1720,Z1720⟩,⟨Z2431,(R Z6812 u68 68),Z2431,Z2431⟩,⟨Z3452,Z7532,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3525,(R Z7594 u28 28),(R u1 Z18 1)⟩,⟨(R Z968 u84 84),(R Z4756 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1759,Z5642,Z1759,Z1759⟩,⟨(R u108 Z2485 108),(R (R Z6841 u28 28) u68 68),(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨Z289,Z3754,Z289,Z289⟩,⟨(R u71 Z1161 71),(R Z5088 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1948,Z6029,Z1948,Z1948⟩,⟨(R u117 Z2764 117),Z6951,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u14 Z447 14),Z3982,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1388,(R (R Z5313 u26 26) u90 90),Z1388,Z1388⟩,⟨Z2078,Z6418,Z2078,Z2078⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7110,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4292 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1594,(R (R Z5411 u26 26) u90 90),Z1594,Z1594⟩,⟨Z2319,(R (R Z6738 u28 28) u68 68),Z2319,Z2319⟩,⟨(R u126 Z3302 126),Z7271,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨Z35,Z3606,(R Z7688 u28 28),Z35⟩,⟨(R u117 Z1053 117),(R (R Z4793 u26 26) u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u107 Z1799 107),Z5687,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6864 u68 68),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3787,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1205 u56 56),(R Z5132 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z1975 u118 118),Z6102,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z2851 u53 53),(R Z6994 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z520,(R (R (R Z4126 u26 26) u84 84) u90 90),Z520,Z520⟩,⟨Z1461,(R (R Z5333 u26 26) u90 90),Z1461,Z1461⟩,⟨Z2136,Z6530,Z2136,Z2136⟩,⟨(R u121 Z3055 121),Z7146,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u16 Z783 16),Z4350,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1639,Z5447,Z1639,Z1639⟩,⟨(R u62 Z2351 62),(R Z6758 u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3341,(R Z7343 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3647,(R Z7742 u28 28),(R u65 Z71 65)⟩,⟨(R Z1097 u30 30),Z4839,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u108 Z1849 108),Z5763,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2633,Z6893,Z2633,Z2633⟩⟩,⟨⟨Z334,Z3861,Z334,Z334⟩,⟨(R u121 Z1274 121),(R Z5178 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2013 71),Z6190,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z7048,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u108 Z576 108),(R Z4172 u84 84),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R Z1496 u125 125),(R (R Z5355 u26 26) u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6611,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u62 Z3181 62),Z7183,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z859,Z4484,Z859,Z859⟩,⟨(R u65 Z1689 65),Z5498,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2396 u78 78),(R Z6797 u68 68),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3390,Z7503,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z164,Z3692,Z7820,Z164⟩,⟨(R Z1125 u118 118),(R Z5061 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u117 Z1903 117),(R Z5959 u68 68),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2657,Z6916,Z2657,Z2657⟩⟩,⟨⟨(R u1 Z389 1),Z3883,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1366 u28 28),Z5236,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2055 u56 56),Z6354,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2944 57),(R Z7085 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R (R Z4266 u26 26) u90 90),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1574,(R (R Z5377 u26 26) u90 90),Z1574,Z1574⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z6717 u68 68),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R Z3235 u64 64),Z7241,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z919,Z4623,Z919,Z919⟩,⟨Z1729,Z5576,Z1729,Z1729⟩,⟨Z2437,(R Z6818 u68 68),Z2437,Z2437⟩,⟨Z3472,Z7541,Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,(R Z7568 u28 28),(R u1 Z4 1)⟩,⟨Z932,Z4649,Z932,Z932⟩,⟨Z1739,Z5593,Z1739,Z1739⟩,⟨Z2443,(R Z6824 u68 68),Z2443,Z2443⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3710,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1924,(R Z5986 u68 68),Z1924,Z1924⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6922 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u65 Z415 65),Z3914,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1373,Z5250,Z1373,Z1373⟩,⟨(R u120 Z2064 120),Z6374,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2949 121),Z7092,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R Z4274 u26 26) u90 90),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1581,(R (R Z5392 u26 26) u90 90),Z1581,Z1581⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z6723 u68 68),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3257,(R Z7250 u28 28),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3546,Z7607,(R u65 Z23 65)⟩,⟨Z982,Z4773,Z982,Z982⟩,⟨Z1764,Z5657,Z1764,Z1764⟩,⟨(R Z2504 u80 80),(R Z6848 u68 68),(R Z2504 u80 80),(R Z2504 u80 80)⟩⟩,⟨⟨(R Z297 u78 78),Z3759,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u71 Z1171 71),(R Z5102 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1954,Z6046,Z1954,Z1954⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6961 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z3992,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1393,(R (R Z5319 u26 26) u90 90),Z1393,Z1393⟩,⟨(R u57 Z2100 57),Z6446,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7122,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4308 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1601,Z5424,Z1601,Z1601⟩,⟨Z2326,(R Z6743 u68 68),Z2326,Z2326⟩,⟨Z3317,Z7284,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,Z7698,(R u1 Z40 1)⟩,⟨(R u117 Z1067 117),Z4800,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1819,Z5710,Z1819,Z1819⟩,⟨(R Z2582 u52 52),(R Z6875 u68 68),(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u71 Z322 71),Z3824,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 Z1217 120),(R Z5142 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u7 Z1986 7),(R Z6130 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 Z2856 120),Z7009,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4134 u84 84),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1474,(R (R Z5340 u26 26) u90 90),Z1474,Z1474⟩,⟨(R Z2162 u44 44),(R Z6551 u28 28),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7153,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u1 Z828 1),Z4391,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1654,Z5454,Z1654,Z1654⟩,⟨(R u62 Z2362 62),(R Z6766 u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3357,(R Z7355 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3661,(R Z7751 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,Z4847,Z1103,Z1103⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5777,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u116 Z2640 116),Z6900,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z3868,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R Z1282 u90 90),(R (R Z5196 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u71 Z2022 71),Z6214,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 (R u116 Z2921 116) 120),Z7056,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u14 Z605 14),Z4196,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u126 Z1535 126),(R (R Z5362 u26 26) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2226 107),Z6642,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3203 126),Z7210,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z885 u26 26),Z4528,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u65 Z1700 65),Z5513,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2417,(R Z6803 u68 68),Z2417,Z2417⟩,⟨Z3428,Z7517,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3509,Z7581,(R u1 Z11 1)⟩,⟨Z941,Z4667,Z941,Z941⟩,⟨Z1746,Z5606,Z1746,Z1746⟩,⟨Z2454,(R Z6832 u68 68),Z2454,Z2454⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3733,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1931,(R Z6002 u68 68),Z1931,Z1931⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6926,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u65 Z424 65),Z3931,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1378,Z5266,Z1378,Z1378⟩,⟨(R u120 Z2070 120),Z6390,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2955 121),(R Z7097 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R Z4284 u26 26) u90 90),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1585,(R (R Z5398 u26 26) u90 90),Z1585,Z1585⟩,⟨(R u108 Z2286 108),(R Z6728 u68 68),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R Z3261 u125 125),Z7258,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3572,Z7613,(R u65 Z28 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z4785 u26 26) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1787 u43 43),Z5665,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6853 u68 68),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3775,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1177,(R Z5117 u84 84),Z1177,Z1177⟩,⟨Z1961,(R Z6063 u28 28),Z1961,Z1961⟩,⟨Z2825,Z6966,Z2825,Z2825⟩⟩,⟨⟨Z493,Z4010,Z493,Z493⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5325 u26 26) u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u121 Z2117 121),(R Z6494 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),(R Z7129 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u16 (R u14 Z762 14) 16),Z4320,(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨Z1605,Z5433,Z1605,Z1605⟩,⟨Z2339,(R Z6750 u68 68),Z2339,Z2339⟩,⟨Z3322,(R Z7310 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,Z7713,(R u1 Z44 1)⟩,⟨Z1079,Z4814,Z1079,Z1079⟩,⟨(R (R Z1839 u44 44) u52 52),Z5732,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u116 Z2589 116),Z6885,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 Z327 71),Z3835,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u120 Z1228 120),(R Z5150 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u7 Z1993 7),Z6146,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2862 117),Z7039,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z540,(R Z4146 u84 84),Z540,Z540⟩,⟨Z1479,(R (R Z5345 u26 26) u90 90),Z1479,Z1479⟩,⟨(R u108 Z2175 108),Z6574,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7160,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4419,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1658 u80 80),Z5468,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6773 u68 68),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3375,Z7377,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3670,Z7769,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,Z4853,Z1108,Z1108⟩,⟨Z1893,Z5823,Z1893,Z1893⟩,⟨(R u116 Z2646 116),Z6906,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z3876,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1358,(R (R Z5201 u26 26) u90 90),Z1358,Z1358⟩,⟨Z2031,Z6250,Z2031,Z2031⟩,⟨(R u120 (R Z2928 u118 118) 120),Z7060,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨Z641,Z4231,Z641,Z641⟩,⟨Z1554,(R (R Z5367 u26 26) u90 90),Z1554,Z1554⟩,⟨(R u107 Z2234 107),Z6670,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7219,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4560,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1706,Z5525,Z1706,Z1706⟩,⟨(R u107 Z2428 107),(R Z6809 u68 68),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3446,(R Z7525 u28 28),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3519,(R Z7590 u28 28),(R u1 Z15 1)⟩,⟨(R Z964 u84 84),Z4702,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1756,Z5631,Z1756,Z1756⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6838 u68 68),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩⟩,⟨⟨Z270,Z3741,Z270,Z270⟩,⟨(R u7 Z1148 7),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1943,(R Z6011 u68 68),Z1943,Z1943⟩,⟨(R u117 Z2757 117),Z6947,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3955,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1385,Z5291,Z1385,Z1385⟩,⟨Z2074,(R Z6410 u28 28),Z2074,Z2074⟩,⟨(R u121 Z2962 121),Z7102,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4288 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1590,(R (R Z5406 u26 26) u90 90),Z1590,Z1590⟩,⟨Z2310,(R Z6734 u68 68),Z2310,Z2310⟩,⟨(R u126 Z3293 126),Z7266,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,(R Z7644 u28 28),(R u65 Z32 65)⟩,⟨(R Z1046 u53 53),(R (R Z4789 u26 26) u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1791 u43 43),Z5681,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2547 121),(R Z6860 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3782,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1194,(R Z5127 u84 84),Z1194,Z1194⟩,⟨(R Z1971 u118 118),Z6082,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z2848 u53 53) u56 56),Z6985,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R Z515 u43 43),Z4030,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1445 u84 84),(R (R Z5329 u26 26) u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6510,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3045 121),(R Z7136 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u16 (R u14 Z773 14) 16),Z4344,(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨Z1633,Z5443,Z1633,Z1633⟩,⟨(R Z2346 u125 125),(R Z6755 u68 68),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3333,Z7332,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,(R Z7736 u28 28),(R u65 Z68 65)⟩,⟨Z1088,Z4836,Z1088,Z1088⟩,⟨Z1845,Z5742,Z1845,Z1845⟩,⟨Z2613,Z6890,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z331 71),Z3858,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1251 57),(R Z5171 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u71 Z2007 71),Z6166,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u117 Z2866 117),Z7045,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u16 Z551 16),(R Z4162 u84 84),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1487,(R (R Z5351 u26 26) u90 90),Z1487,Z1487⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6606,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7178 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z853 65),Z4467,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1672 1),Z5487,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2386 126),(R Z6793 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3385,Z7494,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z161,Z3689,Z7800,Z161⟩,⟨Z1116,Z4896,Z1116,Z1116⟩,⟨Z1899,(R Z5954 u68 68),Z1899,Z1899⟩,⟨Z2651,Z6911,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z370 71),Z3880,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1363 u28 28),(R (R Z5207 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2052,Z6270,Z2052,Z2052⟩,⟨(R u57 Z2941 57),Z7067,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4260 u26 26) u90 90),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1563,(R (R Z5374 u26 26) u90 90),Z1563,Z1563⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z6713 u68 68),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R Z3232 u64 64),Z7230,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z915 u90 90),Z4568,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1723,Z5561,Z1723,Z1723⟩,⟨(R u107 Z2433 107),(R Z6813 u68 68),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3458,Z7534,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3528,(R Z7596 u28 28),(R u65 Z19 65)⟩,⟨Z969,(R Z4761 u84 84),Z969,Z969⟩,⟨Z1760,Z5652,Z1760,Z1760⟩,⟨(R u108 Z2486 108),(R (R Z6842 u28 28) u68 68),(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨Z292,Z3755,Z292,Z292⟩,⟨(R u71 Z1163 71),(R Z5089 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1949,Z6030,Z1949,Z1949⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6952,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z3985 u26 26) u90 90),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1389,(R (R Z5314 u26 26) u90 90),Z1389,Z1389⟩,⟨Z2083,Z6422,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7111,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4293 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1595,(R (R Z5417 u26 26) u90 90),Z1595,Z1595⟩,⟨Z2320,(R Z6739 u68 68),Z2320,Z2320⟩,⟨(R u126 Z3303 126),Z7272,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3609,(R Z7689 u28 28),(R u1 Z36 1)⟩,⟨Z1054,(R (R Z4794 u26 26) u90 90),Z1054,Z1054⟩,⟨(R u107 Z1805 107),Z5688,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2560,(R Z6866 u68 68),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z318 71),Z3789,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1206 u56 56),(R Z5136 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z1976 u118 118),Z6106,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z6995 u28 28),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨Z522,(R (R (R Z4127 u26 26) u84 84) u90 90),Z522,Z522⟩,⟨(R Z1469 u30 30),(R (R Z5334 u26 26) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2145,(R Z6534 u28 28),Z2145,Z2145⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7147,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z811,Z4364,Z811,Z811⟩,⟨Z1641,Z5448,Z1641,Z1641⟩,⟨(R u62 Z2354 62),(R Z6759 u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3351,Z7345,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3649,(R Z7743 u28 28),(R Z87 u68 68)⟩,⟨(R Z1098 u30 30),Z4841,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u116 Z1850 116),Z5767,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2634 u52 52),Z6894,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z335 7),Z3862,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),(R Z5185 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2016 71),(R Z6194 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7050,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u108 Z582 108),(R Z4182 u84 84),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R Z1497 u125 125),(R (R Z5356 u26 26) u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6618,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u62 Z3191 62),Z7185,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z864,Z4490,Z864,Z864⟩,⟨(R u65 Z1692 65),Z5502,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2401,(R Z6798 u68 68),Z2401,Z2401⟩,⟨Z3422,(R Z7512 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z166,Z3694,Z7822,Z166⟩,⟨(R Z1126 u118 118),(R Z5062 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u117 Z1905 117),(R Z5962 u68 68),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2658,Z6918,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z392 1),Z3885,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1368,Z5237,Z1368,Z1368⟩,⟨Z2057,Z6358,Z2057,Z2057⟩,⟨(R u57 Z2945 57),Z7086,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R (R Z4269 u26 26) u90 90),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1577,(R (R Z5380 u26 26) u90 90),Z1577,Z1577⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6718 u68 68),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3246,Z7243,Z3246,Z3246⟩⟩,⟨⟨Z922,Z4624,Z922,Z922⟩,⟨Z1732,Z5586,Z1732,Z1732⟩,⟨(R u107 Z2438 107),(R (R Z6819 u28 28) u68 68),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3477,Z7546,Z3477,Z3477⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,Z7571,(R u1 Z5 1)⟩,⟨Z935,Z4652,Z935,Z935⟩,⟨Z1741,Z5596,Z1741,Z1741⟩,⟨(R u107 Z2444 107),(R (R Z6829 u28 28) u68 68),(R u107 Z2444 107),(R u107 Z2444 107)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3712,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1925,(R (R Z5990 u28 28) u68 68),Z1925,Z1925⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6923,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u65 Z418 65),Z3915,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1374,Z5251,Z1374,Z1374⟩,⟨Z2067,Z6378,Z2067,Z2067⟩,⟨(R u121 Z2951 121),Z7094,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z705,(R (R Z4275 u26 26) u90 90),Z705,Z705⟩,⟨Z1582,(R (R Z5395 u26 26) u90 90),Z1582,Z1582⟩,⟨(R u108 Z2279 108),(R Z6724 u68 68),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R Z3258 u125 125),(R Z7252 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3547,Z7609,(R u65 Z25 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z4777,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1765,Z5658,Z1765,Z1765⟩,⟨Z2507,(R Z6849 u68 68),Z2507,Z2507⟩⟩,⟨⟨(R Z298 u78 78),Z3760,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u71 Z1172 71),(R Z5105 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1955,Z6050,Z1955,Z1955⟩,⟨(R u62 Z2789 62),Z6963,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z490 u90 90),Z3998,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1426,(R (R Z5320 u26 26) u90 90),Z1426,Z1426⟩,⟨(R u57 Z2102 57),Z6450,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3018,Z7123,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4311 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1602,Z5425,Z1602,Z1602⟩,⟨Z2330,(R Z6745 u68 68),Z2330,Z2330⟩,⟨Z3318,Z7307,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,Z7705,(R u1 Z41 1)⟩,⟨Z1070,Z4801,Z1070,Z1070⟩,⟨Z1822,Z5715,Z1822,Z1822⟩,⟨(R Z2584 u52 52),(R Z6877 u68 68),(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R u71 Z324 71),Z3825,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1222,(R Z5146 u84 84),Z1222,Z1222⟩,⟨(R u7 Z1987 7),Z6134,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2858 120),Z7011,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z531,(R Z4136 u84 84),Z531,Z531⟩,⟨Z1475,(R (R Z5341 u26 26) u90 90),Z1475,Z1475⟩,⟨(R u108 Z2164 108),(R Z6558 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3071,Z7155,Z3071,Z3071⟩⟩,⟨⟨Z833,Z4399,Z833,Z833⟩,⟨(R Z1655 u80 80),Z5462,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R (R Z6769 u28 28) u68 68),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3359,(R Z7359 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3663,(R Z7753 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1104,Z4848,Z1104,Z1104⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5817,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u116 Z2642 116),Z6901,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z340 7),Z3873,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1341,(R (R Z5197 u26 26) u90 90),Z1341,Z1341⟩,⟨(R u71 Z2023 71),Z6222,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z7057,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u14 Z609 14),Z4200,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u126 Z1541 126),(R (R Z5363 u26 26) u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2230 107),Z6650,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3205 126),Z7212,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z887,Z4530,Z887,Z887⟩,⟨(R u65 Z1701 65),Z5514,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2423 u43 43),(R Z6806 u68 68),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3430,(R Z7522 u28 28),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3512,Z7583,(R u1 Z12 1)⟩,⟨Z942,Z4670,Z942,Z942⟩,⟨Z1750,Z5609,Z1750,Z1750⟩,⟨(R u16 Z2458 16),(R Z6833 u68 68),(R u16 Z2458 16),(R u16 Z2458 16)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3735,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1934,(R Z6006 u68 68),Z1934,Z1934⟩,⟨(R u116 Z2706 116),Z6927,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u65 Z427 65),Z3935,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1379,Z5267,Z1379,Z1379⟩,⟨Z2071,Z6398,Z2071,Z2071⟩,⟨(R u121 Z2956 121),Z7099,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z4285 u26 26) u90 90),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1586,(R (R Z5401 u26 26) u90 90),Z1586,Z1586⟩,⟨(R u108 Z2287 108),(R Z6730 u68 68),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R Z3263 u125 125),Z7260,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3574,Z7615,(R u65 Z29 65)⟩,⟨Z1023,(R (R Z4786 u26 26) u90 90),Z1023,Z1023⟩,⟨Z1788,Z5666,Z1788,Z1788⟩,⟨(R u121 Z2541 121),(R Z6855 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z308 7),Z3776,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1182,(R Z5120 u84 84),Z1182,Z1182⟩,⟨Z1963,Z6070,Z1963,Z1963⟩,⟨Z2842,Z6970,Z2842,Z2842⟩⟩,⟨⟨Z496,Z4018,Z496,Z496⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5326 u26 26) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2119 121),Z6498,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3029 57),(R Z7130 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),Z4328,(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1606,Z5436,Z1606,Z1606⟩,⟨(R Z2342 u125 125),(R Z6751 u68 68),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3323,Z7313,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R Z7733 u28 28),(R u1 Z45 1)⟩,⟨Z1080,Z4825,Z1080,Z1080⟩,⟨(R (R Z1842 u44 44) u52 52),Z5736,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u116 Z2590 116),Z6887,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u71 Z328 71),Z3837,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1229 u84 84),(R Z5151 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u7 Z1995 7),Z6149,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2863 117),Z7040,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z546,(R Z4150 u84 84),Z546,Z546⟩,⟨Z1481,(R (R Z5346 u26 26) u90 90),Z1481,Z1481⟩,⟨(R u108 Z2177 108),Z6582,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z7162,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z847 65),Z4426,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1659,Z5472,Z1659,Z1659⟩,⟨(R u126 Z2377 126),(R Z6774 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3378,Z7378,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z156,Z3672,Z7771,Z156⟩,⟨Z1110,Z4877,Z1110,Z1110⟩,⟨(R Z1894 u53 53),Z5830,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u116 Z2647 116),(R Z6907 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z344 7),Z3877,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1359,(R (R Z5202 u26 26) u90 90),Z1359,Z1359⟩,⟨Z2035,(R Z6254 u28 28),Z2035,Z2035⟩,⟨(R u57 Z2938 57),Z7061,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z644,(R (R Z4255 u26 26) u90 90),Z644,Z644⟩,⟨Z1555,(R (R Z5368 u26 26) u90 90),Z1555,Z1555⟩,⟨(R u107 Z2235 107),Z6678,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3211,Z7220,Z3211,Z3211⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4564,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1712,Z5531,Z1712,Z1712⟩,⟨Z2429,(R Z6810 u68 68),Z2429,Z2429⟩,⟨Z3447,(R Z7526 u28 28),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3521,(R Z7591 u28 28),(R u1 Z16 1)⟩,⟨(R Z966 u84 84),(R (R (R Z4752 u26 26) u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1757,Z5636,Z1757,Z1757⟩,⟨(R u108 Z2481 108),(R (R Z6839 u28 28) u68 68),(R u108 Z2481 108),(R u108 Z2481 108)⟩⟩,⟨⟨Z285,Z3750,Z285,Z285⟩,⟨(R u7 Z1149 7),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1945,(R Z6018 u68 68),Z1945,Z1945⟩,⟨(R u117 Z2758 117),Z6948,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z436,(R Z3978 u84 84),Z436,Z436⟩,⟨Z1386,Z5301,Z1386,Z1386⟩,⟨(R u120 Z2075 120),(R Z6411 u28 28),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z2963 121),Z7104,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4289 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1591,(R (R Z5407 u26 26) u90 90),Z1591,Z1591⟩,⟨Z2316,(R Z6735 u68 68),Z2316,Z2316⟩,⟨(R u126 Z3294 126),Z7267,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3591,Z7667,(R u65 Z33 65)⟩,⟨(R Z1049 u53 53),(R (R Z4791 u26 26) u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u107 Z1793 107),Z5682,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 Z2548 121),(R Z6862 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3783,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1199,(R Z5128 u84 84),Z1199,Z1199⟩,⟨(R Z1973 u118 118),Z6090,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z6992 u28 28),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R Z518 u43 43),Z4042,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5330 u26 26) u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u121 Z2126 121),Z6514,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7138,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),Z4347,(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1634,Z5444,Z1634,Z1634⟩,⟨(R Z2347 u125 125),(R Z6756 u68 68),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3337,(R Z7333 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3644,(R Z7740 u28 28),(R u65 Z69 65)⟩,⟨Z1089,Z4837,Z1089,Z1089⟩,⟨(R u108 Z1846 108),Z5746,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2629,(R Z6891 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z332 71),Z3859,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1253 57),(R Z5172 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u71 Z2010 71),Z6178,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2868,Z7046,Z2868,Z2868⟩⟩,⟨⟨(R u16 Z557 16),(R Z4166 u84 84),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1490,(R (R Z5352 u26 26) u90 90),Z1490,Z1490⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6609,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7180,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z854 65),Z4468,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1674 1),Z5492,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2388 126),(R Z6795 u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3386,Z7496,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z162,Z3690,Z7809,Z162⟩,⟨Z1119,(R (R (R Z5057 u26 26) u84 84) u90 90),Z1119,Z1119⟩,⟨(R u117 Z1900 117),(R Z5957 u68 68),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2655,Z6912,Z2655,Z2655⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),Z3881,(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨(R Z1364 u28 28),Z5210,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2053 u56 56),Z6274,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2942 57),Z7082,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4263 u26 26) u90 90),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1566,(R (R Z5375 u26 26) u90 90),Z1566,Z1566⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6714 u68 68),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R Z3233 u64 64),(R Z7238 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4570,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1724,Z5565,Z1724,Z1724⟩,⟨(R u107 Z2434 107),(R Z6815 u68 68),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3469,Z7536,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,Z7598,(R u65 Z20 65)⟩,⟨Z971,(R Z4766 u84 84),Z971,Z971⟩,⟨Z1761,Z5653,Z1761,Z1761⟩,⟨Z2488,(R (R Z6843 u28 28) u68 68),Z2488,Z2488⟩⟩,⟨⟨(R Z294 u78 78),Z3756,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1165 71),(R Z5092 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1950,Z6031,Z1950,Z1950⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6954,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u14 Z458 14),(R (R Z3986 u26 26) u90 90),(R u14 Z458 14),(R u14 Z458 14)⟩,⟨Z1390,(R (R Z5315 u26 26) u90 90),Z1390,Z1390⟩,⟨(R u57 Z2089 57),Z6426,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7118 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4295 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1597,Z5419,Z1597,Z1597⟩,⟨Z2321,(R Z6740 u68 68),Z2321,Z2321⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7273,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3610,(R Z7690 u28 28),(R u1 Z37 1)⟩,⟨(R u117 Z1056 117),(R (R Z4797 u26 26) u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u107 Z1808 107),Z5692,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2566,(R Z6868 u68 68),Z2566,Z2566⟩⟩,⟨⟨(R u71 Z319 71),Z3818,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1207 u56 56),(R Z5138 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z1977,Z6114,Z1977,Z1977⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z6996 u28 28),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u107 Z523 107),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1470 u30 30),(R (R Z5335 u26 26) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2157 u44 44),(R Z6538 u28 28),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u121 Z3057 121),Z7149,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4368,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1643,Z5449,Z1643,Z1643⟩,⟨(R u62 Z2356 62),(R Z6761 u68 68),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3352,Z7346,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3651,(R Z7745 u28 28),Z88⟩,⟨(R Z1100 u30 30),Z4842,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5768,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R Z2635 u52 52),Z6895,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z3863,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u121 Z1277 121),(R (R Z5193 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2018 71),Z6202,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7052,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u108 Z588 108),(R Z4187 u84 84),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R Z1498 u125 125),(R (R Z5357 u26 26) u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6626,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7205 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z865,Z4514,Z865,Z865⟩,⟨(R u65 Z1694 65),Z5508,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2404,(R Z6799 u68 68),Z2404,Z2404⟩,⟨Z3424,Z7513,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z194,Z3696,Z7824,Z194⟩,⟨(R Z1127 u118 118),(R Z5067 u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u117 Z1911 117),(R Z5966 u68 68),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2659,Z6919,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z398 1),Z3886,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1369,Z5239,Z1369,Z1369⟩,⟨Z2058,(R Z6362 u28 28),Z2058,Z2058⟩,⟨(R u57 Z2946 57),Z7087,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u16 (R u14 Z656 14) 16),(R (R Z4271 u26 26) u90 90),(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨Z1578,(R (R Z5381 u26 26) u90 90),Z1578,Z1578⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z6719 u68 68),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3247,Z7245,Z3247,Z3247⟩⟩,⟨⟨Z924,Z4627,Z924,Z924⟩,⟨Z1734,Z5590,Z1734,Z1734⟩,⟨(R u107 Z2439 107),(R Z6821 u68 68),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3489,Z7547,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,(R Z7578 u28 28),(R u1 Z6 1)⟩,⟨Z938,Z4654,Z938,Z938⟩,⟨Z1743,Z5597,Z1743,Z1743⟩,⟨(R u107 Z2446 107),(R Z6830 u68 68),(R u107 Z2446 107),(R u107 Z2446 107)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3713,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1928,(R Z5994 u68 68),Z1928,Z1928⟩,⟨(R u116 Z2700 116),Z6924,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u65 Z421 65),Z3918,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1375,Z5252,Z1375,Z1375⟩,⟨(R u120 Z2068 120),Z6382,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2952 121),Z7095,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R Z4276 u26 26) u90 90),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1583,(R (R Z5396 u26 26) u90 90),Z1583,Z1583⟩,⟨(R u108 Z2281 108),(R Z6725 u68 68),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R Z3259 u125 125),(R Z7256 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3548,Z7611,(R u65 Z26 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z4778,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1768,Z5661,Z1768,Z1768⟩,⟨(R u57 Z2509 57),(R Z6850 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z304 7),Z3762,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R Z5107 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1957,Z6058,Z1957,Z1957⟩,⟨(R u62 Z2790 62),Z6964,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4002,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1427,(R (R Z5321 u26 26) u90 90),Z1427,Z1427⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6454 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3019 57),Z7127,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4312 u26 26) u90 90),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1603,Z5429,Z1603,Z1603⟩,⟨Z2332,(R Z6747 u68 68),Z2332,Z2332⟩,⟨Z3319,Z7308,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,Z7707,(R u1 Z42 1)⟩,⟨Z1076,Z4812,Z1076,Z1076⟩,⟨Z1825,Z5730,Z1825,Z1825⟩,⟨Z2585,(R Z6882 u68 68),Z2585,Z2585⟩⟩,⟨⟨(R u71 Z325 71),Z3830,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1223 120),(R Z5147 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u7 Z1990 7),Z6138,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2859 120),Z7017,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4138 u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1476,(R (R Z5342 u26 26) u90 90),Z1476,Z1476⟩,⟨(R u108 Z2166 108),(R Z6566 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7157,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4400,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1656 u80 80),Z5465,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u62 Z2365 62),(R Z6771 u68 68),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3372,Z7370,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3665,(R Z7754 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,Z4849,Z1105,Z1105⟩,⟨Z1871,Z5818,Z1871,Z1871⟩,⟨(R u116 Z2643 116),Z6903,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 Z341 7),Z3874,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1352,(R (R Z5198 u26 26) u90 90),Z1352,Z1352⟩,⟨Z2024,Z6230,Z2024,Z2024⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7058 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z625,Z4214,Z625,Z625⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R Z5365 u26 26) u90 90),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u107 Z2232 107),Z6654,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3206 126),Z7216,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z897,Z4531,Z897,Z897⟩,⟨(R u65 Z1703 65),Z5515,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2426 u43 43),(R Z6807 u68 68),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3443,(R Z7523 u28 28),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3515,(R Z7588 u28 28),(R u1 Z13 1)⟩,⟨Z943,Z4691,Z943,Z943⟩,⟨Z1751,Z5610,Z1751,Z1751⟩,⟨(R u16 Z2463 16),(R Z6834 u68 68),(R u16 Z2463 16),(R u16 Z2463 16)⟩⟩,⟨⟨Z247,Z3737,Z247,Z247⟩,⟨(R u7 Z1145 7),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1936,(R Z6009 u68 68),Z1936,Z1936⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6931,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R u65 Z428 65),Z3943,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1381,Z5270,Z1381,Z1381⟩,⟨(R u120 Z2072 120),Z6402,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2957 121),Z7100,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4286 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1588,(R (R Z5402 u26 26) u90 90),Z1588,Z1588⟩,⟨(R u108 Z2294 108),(R Z6731 u68 68),(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨(R u126 Z3291 126),Z7262,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,Z7622,(R u65 Z30 65)⟩,⟨Z1028,(R (R Z4787 u26 26) u90 90),Z1028,Z1028⟩,⟨(R Z1789 u43 43),Z5670,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2542 121),(R Z6857 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3778,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1187,(R Z5125 u84 84),Z1187,Z1187⟩,⟨Z1965,Z6074,Z1965,Z1965⟩,⟨Z2843,(R Z6982 u28 28),Z2843,Z2843⟩⟩,⟨⟨Z499,Z4022,Z499,Z499⟩,⟨(R Z1443 u90 90),(R (R Z5327 u26 26) u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6502,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3031 57),(R Z7131 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),Z4332,(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨(R u16 Z1614 16),Z5437,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R Z2344 u125 125),(R Z6753 u68 68),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3326,(R Z7322 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,(R Z7734 u28 28),(R u65 Z66 65)⟩,⟨Z1082,Z4826,Z1082,Z1082⟩,⟨(R (R Z1843 u44 44) u52 52),Z5738,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u116 Z2602 116),Z6888,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z329 71),Z3839,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1235,(R Z5156 u84 84),Z1235,Z1235⟩,⟨(R u7 Z1996 7),Z6150,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u117 Z2864 117),Z7042,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u16 Z547 16),(R Z4151 u84 84),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1484,(R (R Z5347 u26 26) u90 90),Z1484,Z1484⟩,⟨Z2187,Z6598,Z2187,Z2187⟩,⟨(R u116 (R u108 Z3105 108) 116),Z7164,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u65 Z849 65),Z4440,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),Z5482,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2380 126),(R Z6776 u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3382,(R Z7491 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z158,Z3675,Z7776,Z158⟩,⟨Z1113,Z4887,Z1113,Z1113⟩,⟨(R Z1895 u53 53),Z5845,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u116 Z2648 116),Z6909,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 Z363 71),Z3878,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1361,(R (R Z5203 u26 26) u90 90),Z1361,Z1361⟩,⟨Z2041,Z6262,Z2041,Z2041⟩,⟨(R u57 Z2939 57),Z7063,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4256 u26 26) u90 90),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1557,(R (R Z5371 u26 26) u90 90),Z1557,Z1557⟩,⟨(R u107 Z2241 107),Z6686,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3228,Z7222,Z3228,Z3228⟩⟩,⟨⟨(R Z913 u84 84),Z4566,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1718,Z5544,Z1718,Z1718⟩,⟨Z2430,(R Z6811 u68 68),Z2430,Z2430⟩,⟨Z3449,(R Z7530 u28 28),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3524,(R Z7592 u28 28),(R u1 Z17 1)⟩,⟨(R Z967 u84 84),(R Z4755 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1758,Z5637,Z1758,Z1758⟩,⟨Z2482,(R (R Z6840 u28 28) u68 68),Z2482,Z2482⟩⟩,⟨⟨Z286,Z3753,Z286,Z286⟩,⟨(R u71 Z1158 71),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1946,(R Z6026 u68 68),Z1946,Z1946⟩,⟨(R u117 Z2761 117),(R Z6949 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z440,(R Z3979 u84 84),Z440,Z440⟩,⟨Z1387,Z5302,Z1387,Z1387⟩,⟨(R u120 Z2076 120),Z6414,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7106,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4291 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1592,(R (R Z5410 u26 26) u90 90),Z1592,Z1592⟩,⟨Z2318,(R Z6737 u68 68),Z2318,Z2318⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7269,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3596,Z7668,(R u65 Z34 65)⟩,⟨Z1051,(R (R Z4792 u26 26) u90 90),Z1051,Z1051⟩,⟨(R u107 Z1796 107),Z5685,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6863 u68 68),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3784,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1203,(R Z5130 u84 84),Z1203,Z1203⟩,⟨(R Z1974 u118 118),Z6098,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2850 u56 56),(R Z6993 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z519 u43 43),Z4046,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1447,(R (R Z5332 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u121 Z2128 121),Z6522,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3048 121),Z7145,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u16 Z777 16),Z4348,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1637,Z5446,Z1637,Z1637⟩,⟨Z2348,(R Z6757 u68 68),Z2348,Z2348⟩,⟨Z3339,Z7336,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3645,(R Z7741 u28 28),(R u65 Z70 65)⟩,⟨Z1092,Z4838,Z1092,Z1092⟩,⟨(R u116 Z1847 116),Z5761,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2632,Z6892,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z333 71),Z3860,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1254 57),(R Z5176 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u71 Z2012 71),Z6182,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2869,Z7047,Z2869,Z2869⟩⟩,⟨⟨Z575,(R Z4170 u84 84),Z575,Z575⟩,⟨(R Z1495 u125 125),(R (R Z5353 u26 26) u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6610,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7181,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z856 65),Z4470,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1675 1),Z5493,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2391 126),(R (R Z6796 u28 28) u68 68),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3388,Z7501,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z163,Z3691,Z7818,Z163⟩,⟨(R Z1124 u118 118),(R Z5059 u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1902,(R Z5958 u68 68),Z1902,Z1902⟩,⟨Z2656,Z6914,Z2656,Z2656⟩⟩,⟨⟨Z387,Z3882,Z387,Z387⟩,⟨(R Z1365 u28 28),Z5235,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2054 u56 56),Z6350,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2943 57),Z7084,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z651,(R (R Z4264 u26 26) u90 90),Z651,Z651⟩,⟨Z1569,(R (R Z5376 u26 26) u90 90),Z1569,Z1569⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z6715 u68 68),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨(R Z3234 u64 64),Z7240,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z917,Z4588,Z917,Z917⟩,⟨Z1726,Z5571,Z1726,Z1726⟩,⟨Z2435,(R Z6817 u68 68),Z2435,Z2435⟩,⟨Z3471,Z7539,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3534,Z7605,(R u65 Z21 65)⟩,⟨Z973,(R (R Z4768 u26 26) u90 90),Z973,Z973⟩,⟨Z1762,Z5655,Z1762,Z1762⟩,⟨(R u108 Z2491 108),(R (R Z6845 u28 28) u68 68),(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R Z295 u78 78),Z3757,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1167 71),(R Z5097 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1951,Z6034,Z1951,Z1951⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6958,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z3988 u26 26) u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1391,(R (R Z5316 u26 26) u90 90),Z1391,Z1391⟩,⟨(R u57 Z2091 57),Z6430,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7120,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4305 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1598,Z5420,Z1598,Z1598⟩,⟨Z2323,(R Z6741 u68 68),Z2323,Z2323⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7275,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3611,(R Z7692 u28 28),(R u1 Z38 1)⟩,⟨(R u117 Z1058 117),(R (R Z4798 u26 26) u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1814,Z5696,Z1814,Z1814⟩,⟨Z2579,(R Z6869 u68 68),Z2579,Z2579⟩⟩,⟨⟨(R u71 Z320 71),Z3821,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1210,(R Z5140 u84 84),Z1210,Z1210⟩,⟨(R u7 Z1981 7),Z6118,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z6998 u28 28),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨Z525,(R Z4130 u84 84),Z525,Z525⟩,⟨(R Z1471 u30 30),(R (R Z5338 u26 26) u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2159 u44 44),(R Z6542 u28 28),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7151,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u1 Z817 1),Z4378,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1650,Z5452,Z1650,Z1650⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6763 u68 68),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3353,(R Z7353 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3656,(R Z7747 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1101 u30 30),Z4843,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u108 Z1855 108),Z5772,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2637 u52 52),Z6896,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z337 7),Z3864,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),(R (R Z5194 u26 26) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2019 71),Z6206,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 Z2912 120),Z7054,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R (R Z593 u68 68) u80 80),(R (R Z4191 u26 26) u90 90),(R (R Z593 u68 68) u80 80),(R (R Z593 u68 68) u80 80)⟩,⟨(R Z1499 u125 125),(R (R Z5358 u26 26) u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6630,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u126 Z3200 126),Z7207,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z876,Z4516,Z876,Z876⟩,⟨(R u65 Z1695 65),Z5509,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2409,(R Z6800 u68 68),Z2409,Z2409⟩,⟨Z3425,Z7514,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3707,Z7834,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1128 u118 118),(R Z5071 u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u117 Z1914 117),(R Z5974 u68 68),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2665,Z6920,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z401 1),Z3895,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1370,Z5240,Z1370,Z1370⟩,⟨(R u120 Z2059 120),Z6366,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2947 57),Z7088,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R (R Z4272 u26 26) u90 90),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1579,(R (R Z5390 u26 26) u90 90),Z1579,Z1579⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z6720 u68 68),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3254,(R Z7248 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z926,Z4630,Z926,Z926⟩,⟨Z1735,Z5591,Z1735,Z1735⟩,⟨(R u107 Z2440 107),(R Z6822 u68 68),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3498,Z7549,Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41681 ok41681)
