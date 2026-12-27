import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s43548 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490133) (lf 57349) (lf 57349)) (node (lf 15100813469) (lf 1144000075715313692) (lf 15100813469) (lf 15100813469)) (node (lf 129207314768067) (lf 1144046255204073524) (lf 129207314768067) (lf 129207314768067)) (node (lf 8120999977) (lf 1103489671180615706) (lf 8120999977) (lf 8120999977))) (node (node (lf 352267) (lf 3441023) (lf 352267) (lf 352267)) (node (lf 10994466657705893576714) (lf 954863182198259752) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1080987069898653840) (lf 1053962166686400576) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1144046262788374702) (lf 1103503967650562116) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 3422724115) (lf 131948911951879) (lf 3422724115) (lf 3422724115)) (node (lf 91882494649641645491159056) (lf 954857684640104492) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1558297154224275530) (lf 9150666041026793046100) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 136905708437688) (lf 7674539165976971395084) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 120407060603027) (lf 1026943867054456843) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033730115) (lf 1053942375476805684) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401054597152) (lf 1103464381204840456) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211553) (lf 828759099465662500) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597573) (lf 3244383) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 8855419025868775440412) (lf 12013887651) (lf 12013887651)) (node (lf 130306155323595) (lf 8855401025763917086774) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307900334283) (lf 1103512761327796256) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 774704907479523460) (lf 94560953106443) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3020251173) (lf 136347495432232) (lf 3020251173) (lf 3020251173)) (node (lf 14698569875) (lf 1080990361923141696) (lf 14698569875) (lf 14698569875)) (node (lf 132507124760752) (lf 5682227753418909384712) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10182981046450943836164) (lf 116557292929088) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12282388627) (lf 954857684640202796) (lf 12282388627) (lf 12282388627)) (node (lf 999919527894007962) (lf 9371972927815693402198) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162371) (lf 6051225691885624573972) (lf 3162371) (lf 3162371))) (node (node (lf 2214830093) (lf 1144050653854679160) (lf 2214830093) (lf 2214830093)) (node (lf 11953868503918561476612) (lf 1035940071326974004) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15369789635) (lf 1103464381473275916) (lf 15369789635) (lf 15369789635)) (node (lf 3309867) (lf 1071957877524906022) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483200005) (lf 3228009) (lf 2483200005) (lf 2483200005)) (node (lf 125355399856260) (lf 8855491083462813499420) (lf 125355399856260) (lf 125355399856260)) (node (lf 8707854109071898132620) (lf 9150666024534118629430) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175177933) (lf 1103490771497566246) (lf 16175177933) (lf 16175177933))) (node (node (lf 1187975) (lf 94561490010119) (lf 1187975) (lf 1187975)) (node (lf 1062946280693907596) (lf 1026938369496236072) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002017000365523092) (lf 8412724216084984234060) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1859795) (lf 6494001586253917896712) (lf 1859795) (lf 1859795))) (node (node (lf 12282159251) (lf 139646432968715) (lf 12282159251) (lf 12282159251)) (node (lf 101717107859607) (lf 7896161321232462676012) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825498701855) (lf 8855491117547673960538) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260681) (lf 747680007421476886) (lf 3260681) (lf 3260681))) (node (node (lf 990879889489035404) (lf 8043555121041219354652) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125907840311429) (lf 1026938369496236084) (lf 125907840311429) (lf 125907840311429)) (node (lf 1099008066820260036) (lf 1103466581033435156) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3350935) (lf 936856486981271620) (lf 3350935) (lf 3350935)))) (node (node (node (lf 319495) (lf 3391859) (lf 319495) (lf 319495)) (node (lf 819750800901554310) (lf 1144008871808172072) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 62128917192781) (lf 1035944469373550656) (lf 62128917192781) (lf 62128917192781)) (node (lf 110620845065368920025317422) (lf 1103490772168654896) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5436088337) (lf 9060220980) (lf 5436088337) (lf 5436088337)) (node (lf 16040452267) (lf 1080989262411497512) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568553951430) (lf 8265123246295321624660) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986798647) (lf 6272559594774731063308) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416360585) (lf 1144030862041055243) (lf 12416360585) (lf 12416360585)) (node (lf 532525) (lf 8486511174787770613804) (lf 532525) (lf 532525)) (node (lf 122610245099679) (lf 8855473108646722584676) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227925) (lf 828752502127362080) (lf 3227925) (lf 3227925))) (node (node (lf 14966579351) (lf 1116978477548339228) (lf 14966579351) (lf 14966579351)) (node (lf 14027366537) (lf 1080987063388209204) (lf 14027366537) (lf 14027366537)) (node (lf 131407143297191) (lf 1103472078725873686) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342667) (lf 999906875724726340) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548869) (lf 3211609) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 8412670146501176623132) (lf 1335331) (lf 1335331)) (node (lf 1053962173263995074) (lf 1035927976698970166) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1621361843396968488) (lf 1103503964831989786) (lf 1621361843396968488) (lf 1621361843396968488))) (node (node (lf 80999653353768227677749252) (lf 85770966990876) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745468587) (lf 1035927976698888232) (lf 11745468587) (lf 11745468587)) (node (lf 5704933443) (lf 1026943867054456896) (lf 5704933443) (lf 5704933443)) (node (lf 7584211025) (lf 1103503967784779846) (lf 7584211025) (lf 7584211025))) (node (node (lf 10403094675) (lf 136347495333899) (lf 10403094675) (lf 10403094675)) (node (lf 131953275027628) (lf 1026915279751774252) (lf 131953275027628) (lf 131953275027628)) (node (lf 122610379350219) (lf 8486484176279750525014) (lf 122610379350219) (lf 122610379350219)) (node (lf 1941725) (lf 6051252709085342334988) (lf 1941725) (lf 1941725))) (node (node (lf 14698143899) (lf 1117015861950873696) (lf 14698143899) (lf 14698143899)) (node (lf 14161584323) (lf 116553870213172) (lf 14161584323) (lf 14161584323)) (node (lf 123709890896033) (lf 1103473177297993736) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195173) (lf 101166076330020) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3375457) (lf 1335443) (lf 1335443)) (node (lf 29139809902627) (lf 8634085118581622439964) (lf 29139809902627) (lf 29139809902627)) (node (lf 112713566560397) (lf 9150566945342316298294) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411765419) (lf 134702523777060) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 918828892453707908) (lf 9060220968) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3288702989) (lf 1035940071326973992) (lf 3288702989) (lf 3288702989)) (node (lf 46734814781461) (lf 1117021358502264896) (lf 46734814781461) (lf 46734814781461)) (node (lf 974899) (lf 5903624711100845686792) (lf 974899) (lf 974899))) (node (node (lf 10537312389) (lf 119852807749643) (lf 10537312389) (lf 10537312389)) (node (lf 3557072917) (lf 1026915279751872556) (lf 3557072917) (lf 3557072917)) (node (lf 14832853149) (lf 9150639020528540401750) (lf 14832853149) (lf 14832853149)) (node (lf 3252619) (lf 8191075026037589147668) (lf 3252619) (lf 3252619))) (node (node (lf 121506840682651) (lf 85766202261532) (lf 121506840682651) (lf 121506840682651)) (node (lf 13758931139) (lf 1144026463994478644) (lf 13758931139) (lf 13758931139)) (node (lf 15504007331) (lf 1103473177566429196) (lf 15504007331) (lf 15504007331)) (node (lf 3326257) (lf 8781587019075087368230) (lf 3326257) (lf 3326257)))) (node (node (node (lf 10000343173) (lf 3391851) (lf 10000343173) (lf 10000343173)) (node (lf 56628003282983) (lf 9372026939125384740892) (lf 56628003282983) (lf 56628003282983)) (node (lf 5436465223) (lf 981896874993221696) (lf 5436465223) (lf 5436465223)) (node (lf 15906480301) (lf 1103512761730449446) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433735) (lf 94567060209708) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 1144031961552699432) (lf 3288719403) (lf 3288719403)) (node (lf 52232775720983) (lf 8855473095452583051340) (lf 52232775720983) (lf 52232775720983)) (node (lf 2040053) (lf 828759097586614280) (lf 2040053) (lf 2040053))) (node (node (lf 14429905047) (lf 1053954470104891403) (lf 14429905047) (lf 14429905047)) (node (lf 12282290327) (lf 8855392013067104190508) (lf 12282290327) (lf 12282290327)) (node (lf 105785658228184424664186958) (lf 8486529217773582450784) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3195149) (lf 999900282413105174) (lf 3195149) (lf 3195149))) (node (node (lf 6375612447) (lf 9150359765465805717532) (lf 6375612447) (lf 6375612447)) (node (lf 12027736546106338197510) (lf 1117010363385823284) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1099008066820014244) (lf 1103475377126588436) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3227973) (lf 108863999901766) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1368199) (lf 3375481) (lf 1368199) (lf 1368199)) (node (lf 8486322024707295297670) (lf 116553870114856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12396716473473078771728) (lf 1144030862041055296) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132507192090855) (lf 1103503966308384816) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 11879456909) (lf 116553870114827) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 1080990361923141672) (lf 1450033) (lf 1450033)) (node (lf 1108007568553853078) (lf 8634085149367948017748) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130775) (lf 7305577262904345001996) (lf 16712130775) (lf 16712130775))) (node (node (lf 101165808402580) (lf 1035945571099918422) (lf 101165808402580) (lf 101165808402580)) (node (lf 368669) (lf 9371954890327439704108) (lf 368669) (lf 368669)) (node (lf 1008928926708973726) (lf 9150666049822886068324) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3211543) (lf 891813892027105312) (lf 3211543) (lf 3211543))) (node (node (lf 53328528793629) (lf 8412535038512355262492) (lf 53328528793629) (lf 53328528793629)) (node (lf 13289160840) (lf 1053967664244621364) (lf 13289160840) (lf 13289160840)) (node (lf 1071983720075411622) (lf 134702523662358) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3457357) (lf 999910174259609674) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548875) (lf 3342681) (lf 548875) (lf 548875)) (node (lf 3422904355) (lf 9371900838335818137628) (lf 3422904355) (lf 3422904355)) (node (lf 44535388921869) (lf 8043699250522946633782) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076801067) (lf 1103478676466827296) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 112709673787525) (lf 85770967187484) (lf 112709673787525) (lf 112709673787525)) (node (lf 15772000427) (lf 116553870213160) (lf 15772000427) (lf 15772000427)) (node (lf 14430150867) (lf 1117015860944044096) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792661942320) (lf 1103503968053215306) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 12013723795) (lf 918834384642424843) (lf 12013723795) (lf 12013723795)) (node (lf 131953275011216) (lf 1116987273641361452) (lf 131953275011216) (lf 131953275011216)) (node (lf 122610245066955) (lf 8486511197877514797142) (lf 122610245066955) (lf 122610245066955)) (node (lf 210015244697710) (lf 7453250294686092181516) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 18143888236565) (lf 1080989262411497483) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235342531) (lf 125351036977204) (lf 15235342531) (lf 15235342531)) (node (lf 123709957996704) (lf 1103489669972656136) (lf 123709957996704) (lf 123709957996704)) (node (lf 3211559) (lf 7305703377987562766374) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 8486529180390187106332) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724033677) (lf 8486529194683838267446) (lf 114912724033677) (lf 114912724033677)) (node (lf 1071986469458493610) (lf 1103496268921569316) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 647185) (lf 119852807553035) (lf 647185) (lf 647185)) (node (lf 95119232770189) (lf 1008922871206674472) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531270608053633044) (lf 7896161338824648720460) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1666396739890462770) (lf 5903651732698609958920) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 954848892909928580) (lf 126452897726528) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1396180759362289702) (lf 1116987273641459756) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 14832804045) (lf 8412724223781565628506) (lf 14832804045) (lf 14832804045)) (node (lf 3318163) (lf 999900282278887444) (lf 3318163) (lf 3318163))) (node (node (lf 88521223348365) (lf 1026906483658653724) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907840311491) (lf 1026937269984591924) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 1103489670241091596) (lf 1876069) (lf 1876069)) (node (lf 3391797) (lf 8781559999676346351658) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074117765) (lf 3162479) (lf 11074117765) (lf 11074117765)) (node (lf 88858040197222780681601030) (lf 918828887084204072) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6375989323) (lf 1053954470104891456) (lf 6375989323) (lf 6375989323)) (node (lf 69826572574827) (lf 1103490771766001706) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1140957193) (lf 954857684640038923) (lf 1140957193) (lf 1140957193)) (node (lf 7449468971) (lf 1117012562409111592) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151126) (lf 8043744303011894837332) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523817079) (lf 909828288926007304) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805764245) (lf 1008922873824018516) (lf 10805764245) (lf 10805764245)) (node (lf 16711622839) (lf 8265105209906579554348) (lf 16711622839) (lf 16711622839)) (node (lf 105785658223678075989245982) (lf 8855473106447699329120) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162383) (lf 8781370839695903424538) (lf 3162383) (lf 3162383))) (node (node (lf 10805829787) (lf 954848888547082268) (lf 10805829787) (lf 10805829787)) (node (lf 14430036163) (lf 1035947767908483124) (lf 14430036163) (lf 14430036163)) (node (lf 6912794663) (lf 1103490770289606676) (lf 6912794663) (lf 6912794663)) (node (lf 3211591) (lf 111063023157322) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1188959098322862084) (lf 3506553) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26940786663433) (lf 125351036878888) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027432081) (lf 1035945568885194816) (lf 14027432081) (lf 14027432081)) (node (lf 132507192058031) (lf 134703731900490) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14026940553) (lf 119852807651339) (lf 14026940553) (lf 14026940553)) (node (lf 62126769446959) (lf 1117021358502264872) (lf 62126769446959) (lf 62126769446959)) (node (lf 66526963769431) (lf 8486529211176512684116) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783927) (lf 8191020978444014092300) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269787) (lf 1008926169741606923) (lf 1269787) (lf 1269787)) (node (lf 2089135) (lf 9150638997438796218412) (lf 2089135) (lf 2089135)) (node (lf 1843297) (lf 9372026979807314968678) (lf 1843297) (lf 1843297)) (node (lf 3326231) (lf 7674728328156437577760) (lf 3326231) (lf 3326231))) (node (node (lf 10625612834976808796176) (lf 963856087936139292) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 50033081294923) (lf 1053968763756265524) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584145509) (lf 1103496267982045206) (lf 7584145509) (lf 7584145509)) (lf 3244369)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473755) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 8265123215508996046876) (lf 15235063971) (lf 15235063971)) (node (lf 1495239061920104460) (lf 8412670160794827784246) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1630363545428901930) (lf 1103492970118201376) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 95118293049477) (lf 963856091224653852) (lf 95118293049477) (lf 95118293049477)) (node (lf 1053937981860438178) (lf 125351036977192) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14698602707) (lf 1080989262411497536) (lf 14698602707) (lf 14698602707)) (node (lf 132507057660081) (lf 1103512764549021776) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7748434236364146507923) (lf 1008906378532012043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691405331) (lf 8043600165833586163756) (lf 3691405331) (lf 3691405331)) (node (lf 999920078253867210) (lf 9371954913417183887446) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 17114783983) (lf 936849886958714892) (lf 17114783983) (lf 17114783983))) (node (node (lf 1946378261) (lf 1144040758250029158) (lf 1946378261) (lf 1946378261)) (node (lf 1613893) (lf 136347495432244) (lf 1613893) (lf 1613893)) (node (lf 7181475939) (lf 134699301928968) (lf 7181475939) (lf 7181475939)) (node (lf 3326247) (lf 909828290939273254) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3457381) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565637) (lf 9371972895929856196636) (lf 125905692565637) (lf 125905692565637)) (node (lf 130305886822541) (lf 9150620988537844842550) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726117) (lf 1103475378334548006) (lf 15906726117) (lf 15906726117))) (node (node (lf 385055) (lf 126452897726504) (lf 385055) (lf 385055)) (node (lf 130304007577741) (lf 1117009263874179112) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510330671253) (lf 9150539935839179931724) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007219) (lf 6493992579054663139336) (lf 2007219) (lf 2007219))) (node (node (lf 10256777044238822162438) (lf 131948912050187) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12416639155) (lf 8265060173910305767468) (lf 12416639155) (lf 12416639155)) (node (lf 1826911) (lf 8486529214475047567450) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 8781343815899115896854) (lf 3383707) (lf 3383707))) (node (node (lf 720662262378037388) (lf 1144000075715117084) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13758931077) (lf 1117009263874179124) (lf 13758931077) (lf 13758931077)) (node (lf 1603336999258325028) (lf 134699570364428) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359031) (lf 8191246178216592326704) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221798021) (lf 3342703) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 1008900880973791272) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449862223) (lf 963886874261880896) (lf 7449862223) (lf 7449862223)) (node (lf 69826438324327) (lf 1103503965905731626) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 2214731785) (lf 1026915279751708683) (lf 2214731785) (lf 2214731785)) (node (lf 1450159) (lf 1080987063388209192) (lf 1450159) (lf 1450159)) (node (lf 135804653068487) (lf 8634040113371674230868) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800679) (lf 5682263784414951669772) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416458903) (lf 1080980466318344203) (lf 12416458903) (lf 12416458903)) (node (lf 1400987) (lf 8412697176895033917484) (lf 1400987) (lf 1400987)) (node (lf 140202833862871) (lf 9150639026026098540640) (lf 140202833862871) (lf 140202833862871)) (node (lf 3293455) (lf 7674611231267590848538) (lf 3293455) (lf 3293455))) (node (node (lf 10671579287) (lf 1026906483658752028) (lf 10671579287) (lf 10671579287)) (node (lf 1035945575395639430) (lf 1144034160575987764) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407143526567) (lf 1103503964429336596) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342663) (lf 1071971072872398928) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122437) (lf 3416479) (lf 1122437) (lf 1122437)) (node (lf 3288670245) (lf 136347495333928) (lf 3288670245) (lf 3288670245)) (node (lf 16175079633) (lf 1144031961552699456) (lf 16175079633) (lf 16175079633)) (node (lf 140203773485231) (lf 134706147819630) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7674638256168252833928) (lf 126450682724363) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62126769446953) (lf 1144050653250650152) (lf 62126769446953) (lf 62126769446953)) (node (lf 1549304248956297302) (lf 8855473099850629562452) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 2039929) (lf 6272586616372495335436) (lf 2039929) (lf 2039929))) (node (node (lf 87421711769747) (lf 1117012563415990362) (lf 87421711769747) (lf 87421711769747)) (node (lf 139650191966366) (lf 963870381587218484) (lf 139650191966366) (lf 139650191966366)) (node (lf 53332287299617) (lf 9372063010803357253738) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277083) (lf 828753601907441700) (lf 3277083) (lf 3277083))) (node (node (lf 10805829789) (lf 1035913683047809052) (lf 10805829789) (lf 10805829789)) (node (lf 99740291233317385788735498) (lf 1080992560946430004) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584145449) (lf 1103472078994309146) (lf 7584145449) (lf 7584145449)) (lf 3375445))))) (node (node (node (node (node (lf 90117) (lf 3359063) (lf 90117) (lf 90117)) (node (lf 123705863938193) (lf 7896161312436369653788) (lf 123705863938193) (lf 123705863938193)) (node (lf 119860459299010) (lf 1144050653250650164) (lf 119860459299010) (lf 119860459299010)) (node (lf 8121098281) (lf 1103490770692259866) (lf 8121098281) (lf 8121098281))) (node (node (lf 614411) (lf 3473791) (lf 614411) (lf 614411)) (node (lf 90068884478223274941366282) (lf 963870381587218472) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 1080983764853276736) (lf 1728595) (lf 1728595)) (node (lf 1144046262788341934) (lf 1103512763743715396) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1812127763) (lf 131950455947316) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849709) (lf 963864884029063212) (lf 132503030849709) (lf 132503030849709)) (node (lf 1558297154224275482) (lf 9372062998708729348180) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 16712106168) (lf 693631314334793740) (lf 16712106168) (lf 16712106168))) (node (node (lf 14698127515) (lf 1035951068658057312) (lf 14698127515) (lf 14698127515)) (node (lf 5033746499) (lf 1080963973643681844) (lf 5033746499) (lf 5033746499)) (node (lf 123710025212113) (lf 1103466580228128776) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244321) (lf 8781442902787499622436) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1204359) (lf 3277151) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 9150566931048665137180) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082829) (lf 9150548930943806783542) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307900137643) (lf 1103473179177041956) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 918820095555379332) (lf 9060122664) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 24741897609229) (lf 139646432968744) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043744303020015894674) (lf 1117019159478976576) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132506990543024) (lf 5903588682303826657288) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 10537312403) (lf 117656804573248) (lf 10537312403) (lf 10537312403)) (node (lf 1466531) (lf 963864884029161516) (lf 1466531) (lf 1466531)) (node (lf 15101305051) (lf 8855473100950141190230) (lf 15101305051) (lf 15101305051)) (node (lf 3187075) (lf 6051252713483388846100) (lf 3187075) (lf 3187075))) (node (node (lf 1946329101) (lf 774704900767809564) (lf 1946329101) (lf 1946329101)) (node (lf 11953940561512599404548) (lf 1053954470104891444) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15369789603) (lf 1103466580496564236) (lf 15369789603) (lf 15369789603)) (node (lf 3178801) (lf 7453376409769309945894) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630683653) (lf 3309929) (lf 4630683653) (lf 4630683653)) (node (lf 1026915284114751620) (lf 9150638988642703196188) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854107422429315212) (lf 9372062982216054931510) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177901) (lf 1103496269055787046) (lf 16175177901) (lf 16175177901))) (node (node (lf 1302673) (lf 94567060111404) (lf 1302673) (lf 1302673)) (node (lf 1062944631225090188) (lf 1035945568885194792) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1098999269653250196) (lf 8486511192379956658252) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1859763) (lf 828753600028393480) (lf 1859763) (lf 1859763))) (node (node (lf 14429642899) (lf 981896874993221643) (lf 14429642899) (lf 14429642899)) (node (lf 12282388647) (lf 8043735273822407524396) (lf 12282388647) (lf 12282388647)) (node (lf 69825364451415) (lf 9150666044325327929434) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293449) (lf 7305703369191469744150) (lf 3293449) (lf 3293449))) (node (node (lf 1302559) (lf 8412490002516081475612) (lf 1302559) (lf 1302559)) (node (lf 8412670172895966150788) (lf 1035945568885194804) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099008066820260004) (lf 1103469879568367636) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3547567) (lf 107764488273988) (lf 3547567) (lf 3547567)))) (node (node (node (lf 581639) (lf 3424627) (lf 581639) (lf 581639)) (node (lf 1035923583015338118) (lf 100059182432296) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12396716473473078771788) (lf 1053958868151468096) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 110621361578709332567638062) (lf 1103492971191943216) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 5436219409) (lf 4295393291) (lf 5436219409) (lf 5436219409)) (node (lf 1433767) (lf 1117018059967332392) (lf 1433767) (lf 1433767)) (node (lf 999917328870719638) (lf 9150566961834990714964) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986667575) (lf 6493920523659648335884) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416458889) (lf 981902375571374166) (lf 12416458889) (lf 12416458889)) (node (lf 532509) (lf 8634085127377715462188) (lf 532509) (lf 532509)) (node (lf 140202699612319) (lf 9150621013826612281444) (lf 140202699612319) (lf 140202699612319)) (node (lf 3277077) (lf 6494001599448057430048) (lf 3277077) (lf 3277077))) (node (node (lf 1826975) (lf 1144000075715215388) (lf 1826975) (lf 1826975)) (node (lf 13960265924) (lf 1117015860944044084) (lf 13960265924) (lf 13960265924)) (node (lf 135805189808295) (lf 1103473178237517846) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375437) (lf 8781560015069509140550) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 155655) (lf 3227993) (lf 155655) (lf 155655)) (node (lf 2617548835) (lf 8634031075386093895708) (lf 2617548835) (lf 2617548835)) (node (lf 128657491845314) (lf 1053942375476887606) (lf 128657491845314) (lf 128657491845314)) (node (lf 1621361844068073512) (lf 1103472079396962336) (lf 1621361844068073512) (lf 1621361844068073512))) (node (node (lf 81000833945388945089052676) (lf 774704900767711243) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129204361732267) (lf 1053942375476805672) (lf 129204361732267) (lf 129204361732267)) (node (lf 5704933395) (lf 1035951066443415616) (lf 5704933395) (lf 5704933395)) (node (lf 7584210993) (lf 1103512763877933126) (lf 7584210993) (lf 7584210993))) (node (node (lf 12013707411) (lf 139647037456436) (lf 12013707411) (lf 12013707411)) (node (lf 1080961229026328720) (lf 1035922479140732972) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610379350171) (lf 8855419057754612645974) (lf 122610379350171) (lf 122610379350171)) (node (lf 16376496348) (lf 7453223273088327909388) (lf 16376496348) (lf 16376496348))) (node (node (lf 14698111123) (lf 1144037459715145824) (lf 14698111123) (lf 14698111123)) (node (lf 15235326147) (lf 117653516058676) (lf 15235326147) (lf 15235326147)) (node (lf 123709958095056) (lf 1103475376321282056) (lf 123709958095056) (lf 123709958095056)) (node (lf 3227941) (lf 999900283352629284) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597587) (lf 3408225) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 8855446047466539712540) (lf 29140078370853) (lf 29140078370853)) (node (lf 121509793849485) (lf 8412724203990356328502) (lf 121509793849485) (lf 121509793849485)) (node (lf 129207851638955) (lf 1103489671851704356) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 139275) (lf 112155286634507) (lf 139275) (lf 139275)) (node (lf 3020201997) (lf 1117004865827602472) (lf 3020201997) (lf 3020201997)) (node (lf 48933972254741) (lf 1117024657037197376) (lf 48933972254741) (lf 48933972254741)) (node (lf 811091) (lf 6124985639985762959368) (lf 811091) (lf 811091))) (node (node (lf 14295474325) (lf 123151745286155) (lf 14295474325) (lf 14295474325)) (node (lf 1387137825643986964) (lf 1035922479140831276) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101305045) (lf 9150666042126304673878) (lf 15101305045) (lf 15101305045)) (node (lf 3260675) (lf 6494001592850987663380) (lf 3260675) (lf 3260675))) (node (node (lf 86322065875085) (lf 954848888546983964) (lf 86322065875085) (lf 86322065875085)) (node (lf 14295802051) (lf 963886874261880884) (lf 14295802051) (lf 14295802051)) (node (lf 15772442819) (lf 1103475376589717516) (lf 15772442819) (lf 15772442819)) (node (lf 3277107) (lf 999890383050309670) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11074084997) (lf 3441003) (lf 11074084997) (lf 11074084997)) (node (lf 56628540153895) (lf 9372062967922403770396) (lf 56628540153895) (lf 56628540153895)) (node (lf 6376005711) (lf 1008918473160097856) (lf 6376005711) (lf 6376005711)) (node (lf 8855504637150434525356) (lf 1103478677137915946) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1433759) (lf 94562295316491) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 1008926169741606952) (lf 3288719399) (lf 3288719399)) (node (lf 48934106488855) (lf 9150621000632472748108) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007269) (lf 792708307113869320) (lf 2007269) (lf 2007269))) (node (node (lf 118208171532435) (lf 1080976068271767563) (lf 118208171532435) (lf 118208171532435)) (node (lf 16577388695) (lf 9150539918246993887276) (lf 16577388695) (lf 16577388695)) (node (lf 105784551419033653416149022) (lf 8855464099248444571744) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244301) (lf 1071957876451164182) (lf 3244301) (lf 3244301))) (node (node (lf 2080595991) (lf 819740897712701468) (lf 2080595991) (lf 2080595991)) (node (lf 12027736550504384708614) (lf 1144031961552699444) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892455) (lf 1103478675661520916) (lf 1892455) (lf 1892455)) (node (lf 3260741) (lf 999907981276201030) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1630343) (lf 3408249) (lf 1630343) (lf 1630343)) (node (lf 26940786663461) (lf 117653515960360) (lf 26940786663461) (lf 26940786663461)) (node (lf 12396716473473078755344) (lf 981902372551442496) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 140203907735787) (lf 1103512762401538096) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14026940557) (lf 117656804573236) (lf 14026940557) (lf 14026940557)) (node (lf 26941189365801) (lf 1117019159478976552) (lf 26941189365801) (lf 26941189365801)) (node (lf 9076798001593970114710) (lf 8855446078252865290324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130743) (lf 7453151215494289850380) (lf 16712130743) (lf 16712130743))) (node (node (lf 101165137297544) (lf 1117010364392734806) (lf 101165137297544) (lf 101165137297544)) (node (lf 1499311) (lf 8855464070661142249516) (lf 1499311) (lf 1499311)) (node (lf 1144037465621479582) (lf 8855491124144743727206) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3227927) (lf 101165807894560) (lf 3227927) (lf 3227927))) (node (node (lf 53328528777233) (lf 9150404801462079504412) (lf 53328528777233) (lf 53328528777233)) (node (lf 13960265864) (lf 1080989262411497524) (lf 13960265864) (lf 13960265864)) (node (lf 1108012517094375590) (lf 1103489670912180246) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490125) (lf 999913472794493008) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 286739) (lf 3359067) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 8043744272225569259548) (lf 11208532131) (lf 11208532131)) (node (lf 42336231399437) (lf 8265060179407863906358) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076604459) (lf 134702523744288) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95118293082253) (lf 85766202163211) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452195) (lf 117653516058664) (lf 11745452195) (lf 11745452195)) (node (lf 14698586323) (lf 1144037459110920256) (lf 14698586323) (lf 14698586323)) (node (lf 132507192107217) (lf 1103512764146368586) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14161207443) (lf 954863182198259723) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 1144008871808237612) (lf 1466419) (lf 1466419)) (node (lf 122610245066907) (lf 8634085150467459645526) (lf 122610245066907) (lf 122610245066907)) (node (lf 210015244697694) (lf 7674638245168773726220) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 18143888236557) (lf 1144039658134208523) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 126450682822708) (lf 14161633475) (lf 14161633475)) (node (lf 123709823778976) (lf 1103490769484300296) (lf 123709823778976) (lf 123709823778976)) (node (lf 3227943) (lf 792724799788285990) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 3375461) (lf 872488965) (lf 872488965)) (node (lf 88253503491431971867082756) (lf 8634103132980131954716) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 121510062301325) (lf 8634103147273783115830) (lf 121510062301325) (lf 121510062301325)) (node (lf 1062978719843958954) (lf 134701180977188) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 253963) (lf 123154362794024) (lf 253963) (lf 253963)) (node (lf 130303739125925) (lf 1026937269984591912) (lf 130303739125925) (lf 130303739125925)) (node (lf 1531272257522401300) (lf 8265096220299510841420) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2023669) (lf 6051252706886319079432) (lf 2023669) (lf 2023669))) (node (node (lf 1237015) (lf 126450682822667) (lf 1237015) (lf 1237015)) (node (lf 1396180759362289686) (lf 1144008871808335916) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 14832803997) (lf 8486511200076538052698) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 1071957876316946452) (lf 3350935) (lf 3350935))) (node (node (lf 121506840682645) (lf 1035913683047612444) (lf 121506840682645) (lf 121506840682645)) (node (lf 125908377182403) (lf 1035944469373550644) (lf 125908377182403) (lf 125908377182403)) (node (lf 6778806341) (lf 1103490769752735756) (lf 6778806341) (lf 6778806341)) (node (lf 3473717) (lf 891813893100847152) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221601413) (lf 3244399) (lf 13221601413) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 954857684640038952) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449731147) (lf 1080976068271767616) (lf 7449731147) (lf 7449731147)) (node (lf 69826572574823) (lf 1103492970789290026) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2214731789) (lf 981879282806915079) (lf 2214731789) (lf 2214731789)) (node (lf 7449468967) (lf 1144034160575987752) (lf 7449468967) (lf 7449468967)) (node (lf 122609976631495) (lf 8265105231896812109908) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147495) (lf 101164197281800) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659209) (lf 1008922871206674443) (lf 10134659209) (lf 10134659209)) (node (lf 16644513974) (lf 8634040091381441675308) (lf 16644513974) (lf 16644513974)) (node (lf 123710025195735) (lf 9150621011627589025888) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211535) (lf 828752501724708890) (lf 3211535) (lf 3211535))) (node (node (lf 10805829783) (lf 963856087936040988) (lf 10805829783) (lf 10805829783)) (node (lf 15503777987) (lf 1053962166686400564) (lf 15503777987) (lf 15503777987)) (node (lf 61029808136231) (lf 1103492969312894996) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227975) (lf 999910180299456586) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740061023700435124228) (lf 3539321) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288670247) (lf 126450682724392) (lf 3288670247) (lf 3288670247)) (node (lf 132506252353741) (lf 1053959967663112256) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735727) (lf 134704134553680) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11879587985) (lf 125353386082356) (lf 11879587985) (lf 11879587985)) (node (lf 35737416605737) (lf 1144042956669141032) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526963769429) (lf 8855464092651374805076) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577781975) (lf 8781316788803793485836) (lf 16577781975) (lf 16577781975))) (node (node (lf 10404098780955983101962) (lf 1026940568519524363) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 2089119) (lf 9371999926323713490988) (lf 2089119) (lf 2089119)) (node (lf 53332690018385) (lf 9372063008604333998182) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162395) (lf 882793493800976416) (lf 3162395) (lf 3162395))) (node (node (lf 10625756950164884652048) (lf 981870486714056732) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 58829979623499) (lf 1080990361923141684) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121016421) (lf 134700241453078) (lf 8121016421) (lf 8121016421)) (lf 3260753)))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 1106053) (lf 1106053)) (node (lf 11476983971) (lf 8412697168098940895260) (lf 11476983971) (lf 11476983971)) (node (lf 1495237412451287052) (lf 8486457137089800208438) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1630361895557480490) (lf 1103496268653133856) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 112710479093893) (lf 1080949679992307723) (lf 112710479093893) (lf 112710479093893)) (node (lf 1417261) (lf 126450682822696) (lf 1417261) (lf 1417261)) (node (lf 14430134467) (lf 1117018059967332416) (lf 14430134467) (lf 14430134467)) (node (lf 132507124990160) (lf 134705073340504) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1220629) (lf 1080963973643681803) (lf 1220629) (lf 1220629)) (node (lf 11289650596080848748562) (lf 8264961094718503436332) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 999920078253867162) (lf 8486529212276024311894) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 17114783967) (lf 101164465717260) (lf 17114783967) (lf 17114783967))) (node (node (lf 1946378253) (lf 1080992560946429963) (lf 1946378253) (lf 1946378253)) (node (lf 55531042021443) (lf 139646432968756) (lf 55531042021443) (lf 55531042021443)) (node (lf 7181492323) (lf 1103503963624030216) (lf 7181492323) (lf 7181492323)) (node (lf 3162411) (lf 936849888703545382) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409392645) (lf 3506533) (lf 1409392645) (lf 1409392645)) (node (lf 94569074278532) (lf 8855473069064303984668) (lf 94569074278532) (lf 94569074278532)) (node (lf 8707854109071898132676) (lf 9371981917422762115126) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726093) (lf 1103478676869480486) (lf 15906726093) (lf 15906726093))) (node (node (lf 647199) (lf 136348502523944) (lf 647199) (lf 647199)) (node (lf 130303739076749) (lf 1144030862041055272) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098999269653364932) (lf 8265105227498765598796) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023651) (lf 828752500516749320) (lf 2023651) (lf 2023651))) (node (node (lf 10256777044239291965446) (lf 136348502523968) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12416639143) (lf 8633995055385167888428) (lf 12416639143) (lf 12416639143)) (node (lf 53332690034775) (lf 8855464095949909688410) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178761) (lf 8781370837496880168982) (lf 3178761) (lf 3178761))) (node (node (lf 990879889489084564) (lf 774704901304713244) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15369674949) (lf 1144030862041055284) (lf 15369674949) (lf 15369674949)) (node (lf 130307497681093) (lf 1103503963892465676) (lf 130307497681093) (lf 130307497681093)) (node (lf 3408183) (lf 8781560002974881234992) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7231862348606289805445) (lf 3408241) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100617059360931) (lf 1026915279751708712) (lf 100617059360931) (lf 100617059360931)) (node (lf 1712209) (lf 981901273039798336) (lf 1712209) (lf 1712209)) (node (lf 69826438324303) (lf 1103512761998884906) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3288473609) (lf 1053936877918584843) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 1117015860944044072) (lf 16040468655) (lf 16040468655)) (node (lf 122609976533143) (lf 8855401042256591503444) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800663) (lf 5903624713299868942348) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416376969) (lf 1117009263874179079) (lf 12416376969) (lf 12416376969)) (node (lf 12013887643) (lf 8634058105779951190060) (lf 12013887643) (lf 12013887643)) (node (lf 123710025162911) (lf 9150666047623862812768) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326223) (lf 8191120065332397817882) (lf 3326223) (lf 3326223))) (node (node (lf 1302683) (lf 1035913683047710748) (lf 1302683) (lf 1302683)) (node (lf 14027382981) (lf 1026943867054456884) (lf 14027382981) (lf 14027382981)) (node (lf 127008828350631) (lf 1103512760522489876) (lf 127008828350631) (lf 127008828350631)) (node (lf 3162443) (lf 122058139484248) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1187977) (lf 3359103) (lf 1187977) (lf 1187977)) (node (lf 2751766537) (lf 139646432870440) (lf 2751766537) (lf 2751766537)) (node (lf 15101206673) (lf 1008926169741606976) (lf 15101206673) (lf 15101206673)) (node (lf 140203773452463) (lf 1103490773510832196) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1204243) (lf 128649974415367) (lf 1204243) (lf 1204243)) (node (lf 62126769446929) (lf 819749693805723692) (lf 62126769446929) (lf 62126769446929)) (node (lf 1549304248956297300) (lf 9150621005030519259220) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 206716307161176) (lf 6493947545257412608012) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10671595675) (lf 1144034161180262490) (lf 10671595675) (lf 10671595675)) (node (lf 4362477601) (lf 1008906378532012084) (lf 4362477601) (lf 4362477601)) (node (lf 1585320401457315920) (lf 9372063014101892137072) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293467) (lf 8191102056431446442020) (lf 3293467) (lf 3293467))) (node (node (lf 123705863954589) (lf 1053928081825726492) (lf 123705863954589) (lf 123705863954589)) (node (lf 120410282221763) (lf 1117021358502264884) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121016361) (lf 1103473178505953306) (lf 8121016361) (lf 8121016361)) (lf 3391829))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 155653) (lf 155653)) (node (lf 15100813457) (lf 8043735265026314502172) (lf 15100813457) (lf 15100813457)) (node (lf 128656552321218) (lf 963870381587300406) (lf 128656552321218) (lf 128656552321218)) (node (lf 1621361844068073572) (lf 1103496268250480666) (lf 1621361844068073572) (lf 1621361844068073572))) (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (node (lf 10994736874783114616842) (lf 1008906378532012072) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 5839167571) (lf 1117012562409111616) (lf 5839167571) (lf 5839167571)) (node (lf 1144045712696983726) (lf 1103496271203270726) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3422773267) (lf 131948911951883) (lf 3422773267) (lf 3422773267)) (node (lf 132503030833297) (lf 981879282806980652) (lf 132503030833297) (lf 132503030833297)) (node (lf 1558297154224209946) (lf 8265123247394833252438) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 2007277) (lf 8191048000041778364428) (lf 2007277) (lf 2007277))) (node (node (lf 10671579283) (lf 1080987064931844192) (lf 10671579283) (lf 10671579283)) (node (lf 13356277955) (lf 1116992771199516724) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212065) (lf 1103469878763061256) (lf 123710025212065) (lf 123710025212065)) (node (lf 3277089) (lf 909828290805055524) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 8338730055520019054755) (lf 8412724189696705167388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121509793849541) (lf 9371909859828724056118) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407411962059) (lf 1103475378200330276) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 918828891648401540) (lf 3489988619) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3020251149) (lf 963882476215304232) (lf 3020251149) (lf 3020251149)) (node (lf 1744981) (lf 1144040757645852736) (lf 1744981) (lf 1744981)) (node (lf 974947) (lf 7674476113383164837896) (lf 974947) (lf 974947))) (node (node (lf 14295408787) (lf 117653516058635) (lf 14295408787) (lf 14295408787)) (node (lf 1466515) (lf 981879282807078956) (lf 1466515) (lf 1466515)) (node (lf 14832853205) (lf 9150621006130030886998) (lf 14832853205) (lf 14832853205)) (node (lf 3195139) (lf 828750302298767380) (lf 3195139) (lf 3195139))) (node (node (lf 88521223397525) (lf 85765396955164) (lf 88521223397525) (lf 88521223397525)) (node (lf 11953940565910645915652) (lf 1080976068271767604) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15772475619) (lf 1103469879031496716) (lf 15772475619) (lf 15772475619)) (node (lf 3244337) (lf 891803991590617126) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630814725) (lf 3342697) (lf 4630814725) (lf 4630814725)) (node (lf 125355869642884) (lf 9371999917527620468764) (lf 125355869642884) (lf 125355869642884)) (node (lf 8707854109071898083468) (lf 954875276826345536) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676941) (lf 134701315194918) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433745) (lf 94561490010123) (lf 1433745) (lf 1433745)) (node (lf 1062946280693858444) (lf 1080981565829988392) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761367) (lf 9150593979034708475980) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 8191102041038283653128) (lf 1728691) (lf 1728691))) (node (node (lf 12282224791) (lf 1008918473160097803) (lf 12282224791) (lf 12282224791)) (node (lf 12282388631) (lf 8265096202707324796972) (lf 12282388631) (lf 12282388631)) (node (lf 69825364451407) (lf 9372026973210245202010) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326217) (lf 8191147084731138834454) (lf 3326217) (lf 3326217))) (node (node (lf 2214846491) (lf 8633850931400998748188) (lf 2214846491) (lf 2214846491)) (node (lf 1630279) (lf 1053959967663112244) (lf 1630279) (lf 1630279)) (node (lf 1099004218327990436) (lf 1103472078591655956) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3178821) (lf 999906881764573252) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122439) (lf 3506547) (lf 1122439) (lf 1122439)) (node (lf 1035927981061849222) (lf 4295393320) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12396644407632502292496) (lf 1080980466318344256) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 110621361578709332299202606) (lf 1103496269726875696) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 9731940489) (lf 112155286732811) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 1144039658134208552) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553951382) (lf 8412724220483030745172) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17114800375) (lf 828743704692031500) (lf 17114800375) (lf 17114800375))) (node (node (lf 828750302433935496) (lf 1008923973335646294) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 434221) (lf 8855446056262632734764) (lf 434221) (lf 434221)) (node (lf 140202699579551) (lf 9371981942711529554020) (lf 140202699579551) (lf 140202699579551)) (node (lf 3326229) (lf 828753601639006240) (lf 3326229) (lf 3326229))) (node (node (lf 1318945) (lf 819740898383806492) (lf 1318945) (lf 1318945)) (node (lf 114362498449544) (lf 1144037459110920244) (lf 114362498449544) (lf 114362498449544)) (node (lf 1108016365720846534) (lf 1103475377260806166) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391821) (lf 8781587036667273412678) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 155659) (lf 3277145) (lf 155659) (lf 155659)) (node (lf 2885984291) (lf 8855392004271011168284) (lf 2885984291) (lf 2885984291)) (node (lf 1679437) (lf 1080963973643763766) (lf 1679437) (lf 1679437)) (node (lf 1621361844068057128) (lf 1103473178908606496) (lf 1621361844068057128) (lf 1621361844068057128))) (node (node (lf 81000834017446539126980612) (lf 85770967089180) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11611234467) (lf 1116992771199516712) (lf 11611234467) (lf 11611234467)) (node (lf 6107619411) (lf 1053965465221333056) (lf 6107619411) (lf 6107619411)) (node (lf 62129856716849) (lf 1103496271471706186) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161191059) (lf 139646432870411) (lf 14161191059) (lf 14161191059)) (node (lf 1080961229026328720) (lf 1053936877918650412) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 121510733439179) (lf 9150566962934502342742) (lf 121510733439179) (lf 121510733439179)) (node (lf 2089087) (lf 828753600296828940) (lf 2089087) (lf 2089087))) (node (node (lf 981871590655615122) (lf 1144037459110920203) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 13624729795) (lf 119852807749684) (lf 13624729795) (lf 13624729795)) (node (lf 123709958095008) (lf 1103478674856214536) (lf 123709958095008) (lf 123709958095008)) (node (lf 3309861) (lf 828755801064947750) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597603) (lf 3440993) (lf 1597603) (lf 1597603)) (node (lf 55528357437477) (lf 9150593952646429409308) (lf 55528357437477) (lf 55528357437477)) (node (lf 130305886871693) (lf 8486511180285328752694) (lf 130305886871693) (lf 130305886871693)) (node (lf 1071986469458690250) (lf 1103490771363348516) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 253969) (lf 116557292929064) (lf 253969) (lf 253969)) (node (lf 97318390292645) (lf 1144026463994478632) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531272257522516036) (lf 1144046255204073536) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 811059) (lf 6493920521460625080328) (lf 811059) (lf 811059))) (node (node (lf 14295408773) (lf 125353386082368) (lf 14295408773) (lf 14295408773)) (node (lf 1499191) (lf 1053936877918748716) (lf 1499191) (lf 1499191)) (node (lf 15101305037) (lf 9372026971011221946454) (lf 15101305037) (lf 15101305037)) (node (lf 3285391) (lf 828753600833699860) (lf 3285391) (lf 3285391))) (node (node (lf 121506572230805) (lf 963856087935942684) (lf 121506572230805) (lf 121506572230805)) (node (lf 15369543875) (lf 981901273039798324) (lf 15369543875) (lf 15369543875)) (node (lf 15772442787) (lf 1103478675124649996) (lf 15772442787) (lf 15772442787)) (node (lf 3309875) (lf 1071947978161979430) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13221568645) (lf 3457387) (lf 13221568645) (lf 13221568645)) (node (lf 56628540137507) (lf 94561490010152) (lf 56628540137507) (lf 56628540137507)) (node (lf 7449747535) (lf 1026932871938015296) (lf 7449747535) (lf 7449747535)) (node (lf 1957999) (lf 134702523826218) (lf 1957999) (lf 1957999))) (node (node (lf 95668115996806) (lf 918828887084204043) (lf 95668115996806) (lf 95668115996806)) (node (lf 7449485359) (lf 1026940568519524392) (lf 7449485359) (lf 7449485359)) (node (lf 52232641372183) (lf 9150666036628746534988) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007253) (lf 8781442887394336833544) (lf 2007253) (lf 2007253))) (node (node (lf 118209782145171) (lf 1144026463994478603) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968320663) (lf 9371900847131911159852) (lf 135801968320663) (lf 135801968320663)) (node (lf 105785658228184424664121374) (lf 9150612004428334268512) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260685) (lf 6051252716781923729434) (lf 3260685) (lf 3260685))) (node (node (lf 6375596059) (lf 85766202359836) (lf 6375596059) (lf 6375596059)) (node (lf 12027736550504854511622) (lf 1008926169741606964) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7449927751) (lf 134702523645972) (lf 7449927751) (lf 7449927751)) (node (lf 3342661) (lf 1071965575314260038) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 119852807651368) (lf 22542605918217) (lf 22542605918217)) (node (lf 15101206733) (lf 1008923970718318656) (lf 15101206733) (lf 15101206733)) (node (lf 132507192090799) (lf 134703329247300) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10805715081) (lf 117653515960331) (lf 10805715081) (lf 10805715081)) (node (lf 35737416622121) (lf 1144040757645852712) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332287348821) (lf 9150593983432754987092) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783975) (lf 7674512144379207122956) (lf 17114783975) (lf 17114783975))) (node (node (lf 101165808402568) (lf 1144031962157006934) (lf 101165808402568) (lf 101165808402568)) (node (lf 1499295) (lf 9150611975841031946284) (lf 1499295) (lf 1499295)) (node (lf 1144037465621446814) (lf 9150639029324633423974) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3277079) (lf 999900283084193824) (lf 3277079) (lf 3277079))) (node (node (lf 53330676293661) (lf 918820090991345692) (lf 53330676293661) (lf 53330676293661)) (node (lf 13960249480) (lf 1117018059967332404) (lf 13960249480) (lf 13960249480)) (node (lf 1108016365720617126) (lf 1103490770423824406) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3178833) (lf 1071978764487606360) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548883) (lf 3391835) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 8265105201110486532124) (lf 11476967587) (lf 11476967587)) (node (lf 44535388872717) (lf 8486421108292781178934) (lf 44535388872717) (lf 44535388872717)) (node (lf 1630363545429098570) (lf 1103489671583268896) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 112710479126669) (lf 918820090991050763) (lf 112710479126669) (lf 112710479126669)) (node (lf 15772016811) (lf 119852807749672) (lf 15772016811) (lf 15772016811)) (node (lf 14295916739) (lf 1035953265466703936) (lf 14295916739) (lf 14295916739)) (node (lf 132507192107185) (lf 134704133767248) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013756563) (lf 963870384875814966) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 819749694476828716) (lf 3691421747) (lf 3691421747)) (node (lf 122610245001371) (lf 8855446079352376918102) (lf 122610245001371) (lf 122610245001371)) (node (lf 210015244632158) (lf 882806691430170636) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 2214830107) (lf 1053968765702455398) (lf 2214830107) (lf 2214830107)) (node (lf 15235375299) (lf 128649974513716) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 1103492968507588616) (lf 1859683) (lf 1859683)) (node (lf 3260711) (lf 882806693175001126) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409359877) (lf 3391845) (lf 1409359877) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 8855464061865049227292) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130306155323533) (lf 8855464076158700388406) (lf 130306155323533) (lf 130306155323533)) (node (lf 1071985919098699946) (lf 1103503965503078436) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 385035) (lf 123151745089547) (lf 385035) (lf 385035)) (node (lf 130303739125901) (lf 1035944469373550632) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510330785989) (lf 8486457149184428113996) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007267) (lf 6125039683181291503624) (lf 2007267) (lf 2007267))) (node (node (lf 10256632915856606773254) (lf 128649974513675) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11437512780695877238806) (lf 7822338316140471222316) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832738461) (lf 8855446081551400173658) (lf 14832738461) (lf 14832738461)) (node (lf 3514795) (lf 8191291198819703324692) (lf 3514795) (lf 3514795))) (node (node (lf 121506840682637) (lf 1080949679992406044) (lf 121506840682637) (lf 121506840682637)) (node (lf 14295867589) (lf 1053958868151468084) (lf 14295867589) (lf 14295867589)) (node (lf 55531981545509) (lf 1103492968776024076) (lf 55531981545509) (lf 55531981545509)) (node (lf 3506485) (lf 909828291610361904) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120682653817520134) (lf 963864884028997672) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6375989319) (lf 1117004865827602496) (lf 6375989319) (lf 6375989319)) (node (lf 62129856897071) (lf 1103496269324222506) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3288473613) (lf 981879285827190828) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 1026943867054456872) (lf 11879702699) (lf 11879702699)) (node (lf 122609976631447) (lf 8412679184486756958292) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147479) (lf 999873890375893000) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416376981) (lf 1026937272333533268) (lf 12416376981) (lf 12416376981)) (node (lf 1466539) (lf 8855401020266358947884) (lf 1466539) (lf 1466539)) (node (lf 140202833862875) (lf 9371981940512506298464) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244303) (lf 828753601236353050) (lf 3244303) (lf 3244303))) (node (node (lf 1319071) (lf 981870486713958428) (lf 1319071) (lf 1319071)) (node (lf 15503909063) (lf 1080983764853276724) (lf 15503909063) (lf 15503909063)) (node (lf 108203214782563297027211302) (lf 1103496267847827476) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260743) (lf 1071967774337515594) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1188972292462395396) (lf 3187075) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 2751782921) (lf 128649974415400) (lf 2751782921) (lf 2751782921)) (node (lf 123709085556881) (lf 1080981565829988416) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203773485287) (lf 16443179096) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14027071633) (lf 125351036878859) (lf 14027071633) (lf 14027071633)) (node (lf 62125695672361) (lf 1117024657037197352) (lf 62125695672361) (lf 62125695672361)) (node (lf 1549291054346977364) (lf 9150611997831264501844) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16577781943) (lf 828744804203675660) (lf 16577781943) (lf 16577781943))) (node (node (lf 85232590831888008332066826) (lf 1053962166686400523) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 17114259631) (lf 9150666019036560490540) (lf 17114259631) (lf 17114259631)) (node (lf 53332690018337) (lf 9150666053121420951658) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195163) (lf 8191237162221244547104) (lf 3195163) (lf 3195163))) (node (node (lf 87046201075363972919820304) (lf 1008892084880932892) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 99739700883462732043010058) (lf 1117019159478976564) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 6913040425) (lf 1103503964563554326) (lf 6913040425) (lf 6913040425)) (lf 3293521)))) (node (node (node (node (lf 1204357) (lf 3162463) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 8486484144393913319452) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082885) (lf 9150539923744552026166) (lf 114912724082885) (lf 114912724082885)) (node (lf 13355938164155175485482) (lf 134700912541728) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 112711552835717) (lf 1116978478555529244) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131685) (lf 128649974513704) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134419) (lf 1144039658134208576) (lf 14430134419) (lf 14430134419)) (node (lf 132507124990128) (lf 134706147213400) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 46732801187861) (lf 1116992772206690358) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499315) (lf 9150404810258172526636) (lf 1499315) (lf 1499315)) (node (lf 999920078253801626) (lf 8855464093750886432854) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 17114718431) (lf 8781541968785162420236) (lf 17114718431) (lf 17114718431))) (node (node (lf 18143888187405) (lf 1117024658043895920) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042086981) (lf 981896874993221684) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504023779) (lf 1103512759717183496) (lf 15504023779) (lf 15504023779)) (node (lf 3195179) (lf 101166210547750) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483134469) (lf 3539301) (lf 2483134469) (lf 2483134469)) (node (lf 125355869642914) (lf 9150620974244193681436) (lf 125355869642914) (lf 125355869642914)) (node (lf 8117504253868195217548) (lf 9150639002936354357302) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726061) (lf 134702523793446) (lf 15906726061) (lf 15906726061))) (node (node (lf 647215) (lf 139647037456424) (lf 647215) (lf 647215)) (node (lf 792728653582860428) (lf 981902372551442472) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1098999269653364884) (lf 8486466156383682871372) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023635) (lf 8191093033839028895752) (lf 2023635) (lf 2023635))) (node (node (lf 84023517546408279781031942) (lf 136347495432203) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416639127) (lf 9150503889449974857772) (lf 12416639127) (lf 12416639127)) (node (lf 69825498701915) (lf 9150612001129799385178) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211529) (lf 6494001593950499291158) (lf 3211529) (lf 3211529))) (node (node (lf 990879889489084556) (lf 774704902110019612) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14295801989) (lf 981902372551442484) (lf 14295801989) (lf 14295801989)) (node (lf 125909316706469) (lf 1103512759985618956) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424567) (lf 999895880608448560) (lf 3424567) (lf 3424567)))) (node (node (node (lf 73735) (lf 3482023) (lf 73735) (lf 73735)) (node (lf 127005875298467) (lf 1035922479140667432) (lf 127005875298467) (lf 127005875298467)) (node (lf 53331750412365) (lf 1008922871206674496) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438324271) (lf 134702523875376) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5435957257) (lf 1080958476085461003) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 1144037459110920232) (lf 11745452199) (lf 11745452199)) (node (lf 135804653068439) (lf 9150548947436481200212) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800631) (lf 6051198665889813790732) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805747849) (lf 1117009264881107028) (lf 10805747849) (lf 10805747849)) (node (lf 11946770586) (lf 8855419034664868462636) (lf 11946770586) (lf 11946770586)) (node (lf 140202833862815) (lf 9372026976508780085344) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178773) (lf 882806692369694746) (lf 3178773) (lf 3178773))) (node (node (lf 14966579355) (lf 1053928081825628188) (lf 14966579355) (lf 14966579355)) (node (lf 13356277897) (lf 1035951066443415604) (lf 13356277897) (lf 13356277897)) (node (lf 135805726941383) (lf 1103466581167652886) (lf 135805726941383) (lf 135805726941383)) (node (lf 3195211) (lf 130854232637528) (lf 3195211) (lf 3195211)))) (node (node (node (lf 106507) (lf 3383707) (lf 106507) (lf 106507)) (node (lf 3288670217) (lf 100059853537320) (lf 3288670217) (lf 3288670217)) (node (lf 16174948497) (lf 1026940568519524416) (lf 16174948497) (lf 16174948497)) (node (lf 1144046262788374758) (lf 1103496271069052996) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1543675923) (lf 128651921014836) (lf 1543675923) (lf 1543675923)) (node (lf 91880723694654925561987088) (lf 94562295382060) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1794139) (lf 8855491114249139077204) (lf 1794139) (lf 1794139)) (node (lf 16712122612) (lf 7305604284502109274124) (lf 16712122612) (lf 16712122612))) (node (node (lf 120407194837147) (lf 1144034160575987723) (lf 120407194837147) (lf 120407194837147)) (node (lf 1597507) (lf 1026920777309929524) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315872) (lf 1103458883646619656) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326235) (lf 8781397866791225835556) (lf 3326235) (lf 3326235))) (node (node (lf 15100813471) (lf 1080949679992602652) (lf 15100813471) (lf 15100813471)) (node (lf 129206375243971) (lf 1144042956669141044) (lf 129206375243971) (lf 129206375243971)) (node (lf 8121098341) (lf 1103478676064174106) (lf 8121098341) (lf 8121098341)) (lf 3424597))))) (node (node (node (node (node (lf 286725) (lf 3178841) (lf 286725) (lf 286725)) (node (lf 1008894837821505680) (lf 8265096193911231774748) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 128657491853515) (lf 1026920777310011446) (lf 128657491853515) (lf 128657491853515)) (node (lf 1621357445350457384) (lf 134700509888538) (lf 1621357445350457384) (lf 1621357445350457384))) (node (node (lf 42334217805837) (lf 3539327) (lf 42334217805837) (lf 42334217805837)) (node (lf 10994736874783047434250) (lf 1026920777309929512) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6107603027) (lf 1144034160575987776) (lf 6107603027) (lf 6107603027)) (node (lf 1974385) (lf 134703462678598) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 136348502523956) (lf 10134659219) (lf 10134659219)) (node (lf 97318457409680) (lf 1008900880973856812) (lf 97318457409680) (lf 97318457409680)) (node (lf 1558295504352788506) (lf 8412697199984778100822) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 2007261) (lf 8781343810401557757964) (lf 2007261) (lf 2007261))) (node (node (lf 120407194820755) (lf 1080987063388209163) (lf 120407194820755) (lf 120407194820755)) (node (lf 13624713411) (lf 112155286831156) (lf 13624713411) (lf 13624713411)) (node (lf 123710025113761) (lf 1103472077786349576) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326241) (lf 936849888569327652) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1597575) (lf 3342687) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 8486511165991677591580) (lf 1351717) (lf 1351717)) (node (lf 130305886871749) (lf 8412697182392592056374) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407411962027) (lf 1103478676735262756) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 918828892453732493) (lf 100059182333963) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 26941055082509) (lf 1008918473160097832) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972369429) (lf 1080992560946430016) (lf 48933972369429) (lf 48933972369429)) (node (lf 974931) (lf 5682263782215928414216) (lf 974931) (lf 974931))) (node (node (lf 117108525670547) (lf 119855827861568) (lf 117108525670547) (lf 117108525670547)) (node (lf 29140480991253) (lf 1008900880973955116) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832853197) (lf 9371981935014948159574) (lf 14832853197) (lf 14832853197)) (node (lf 3227907) (lf 7674566191972782178324) (lf 3227907) (lf 3227907))) (node (node (lf 88521223397517) (lf 819740897712603164) (lf 88521223397517) (lf 88521223397517)) (node (lf 11953940565911115702276) (lf 1117004865827602484) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15504007363) (lf 1103472078054785036) (lf 15504007363) (lf 15504007363)) (node (lf 3309873) (lf 8781559997477323096102) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9463472261) (lf 3359083) (lf 9463472261) (lf 9463472261)) (node (lf 30239724216359) (lf 9150666010240467468316) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436465227) (lf 963882476215304256) (lf 5436465227) (lf 5436465227)) (node (lf 15906676909) (lf 1103503965637296166) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302663) (lf 819749699241558060) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 1117010363385823272) (lf 1433647) (lf 1433647)) (node (lf 52232775721031) (lf 9150611993433217990732) (lf 52232775721031) (lf 52232775721031)) (node (lf 1108019663920054450) (lf 8781397851398063046664) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14429708439) (lf 1026932871938015243) (lf 14429708439) (lf 14429708439)) (node (lf 100617327796375) (lf 8634031084182186917932) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825364451359) (lf 9372063002007264231514) (lf 69825364451359) (lf 69825364451359)) (node (lf 3178765) (lf 101165136805910) (lf 3178765) (lf 3178765))) (node (node (lf 2214846487) (lf 8855211860285916020764) (lf 2214846487) (lf 2214846487)) (node (lf 12027664488512300269574) (lf 1080981565829988404) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9003074083391570215076) (lf 1103473178103300116) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195205) (lf 1071964475802632260) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (node (lf 1035927981531652230) (lf 112155286732840) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12396716465226540220432) (lf 1117009263874179136) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 110621361574202983892762670) (lf 134701986283568) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10805715085) (lf 116557292929076) (lf 10805715085) (lf 10805715085)) (node (lf 1958063) (lf 1053968763756265512) (lf 1958063) (lf 1958063)) (node (lf 1108003719927611542) (lf 8486511196778003169364) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712130791) (lf 7231790286609372577804) (lf 16712130791) (lf 16712130791))) (node (node (lf 87970997764232) (lf 1026938371845161046) (lf 87970997764232) (lf 87970997764232)) (node (lf 434205) (lf 9150593961442522431532) (lf 434205) (lf 434205)) (node (lf 1144037465621479638) (lf 9150639028225121796196) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3162391) (lf 7674593220167616217120) (lf 3162391) (lf 3162391))) (node (node (lf 35736342749213) (lf 8264961085922410414108) (lf 35736342749213) (lf 35736342749213)) (node (lf 114362498449544) (lf 1035953265466703924) (lf 114362498449544) (lf 114362498449544)) (node (lf 1108016365720846502) (lf 1103478675795738646) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440973) (lf 1071965570348023878) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 286731) (lf 3293529) (lf 286731) (lf 286731)) (node (lf 2886000675) (lf 9150539909450900865052) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921925) (lf 1116992771199598646) (lf 44535388921925) (lf 44535388921925)) (node (lf 1925227) (lf 1103475377931894816) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017453136398098442) (lf 85765396856843) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 129204227498147) (lf 112155286831144) (lf 129204227498147) (lf 129204227498147)) (node (lf 5839151123) (lf 1080987063388209216) (lf 5839151123) (lf 5839151123)) (node (lf 7583965233) (lf 134703731114058) (lf 7583965233) (lf 7583965233))) (node (node (lf 10403111059) (lf 100064618348598) (lf 10403111059) (lf 10403111059)) (node (lf 131953275027600) (lf 1080958476085526572) (lf 131953275027600) (lf 131953275027600)) (node (lf 121510733373595) (lf 8412724221582542372950) (lf 121510733373595) (lf 121510733373595)) (node (lf 1720444884563640414) (lf 8781397853597086302220) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1286173) (lf 1053967664244621323) (lf 1286173) (lf 1286173)) (node (lf 14161600707) (lf 123151745286196) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976714698912) (lf 134702523547656) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3162407) (lf 828759099599880230) (lf 3162407) (lf 3162407)))) (node (node (node (lf 873787397950718084) (lf 3490145) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894308389) (lf 9371954881531346681884) (lf 55528894308389) (lf 55528894308389)) (node (lf 130306155323589) (lf 9150593966940080570422) (lf 130306155323589) (lf 130306155323589)) (node (lf 1071986469458690218) (lf 1103492970386636836) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 385041) (lf 117656804573224) (lf 385041) (lf 385041)) (node (lf 97318390292621) (lf 963886874261880872) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522515988) (lf 1144050653250650176) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 679987) (lf 828744803935240200) (lf 679987) (lf 679987))) (node (node (lf 117108525670533) (lf 125351036977163) (lf 117108525670533) (lf 117108525670533)) (node (lf 1396146124410372118) (lf 1080958476085624876) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 15101304989) (lf 9372062999808240975958) (lf 15101304989) (lf 15101304989)) (node (lf 3293443) (lf 936849887495585812) (lf 3293443) (lf 3293443))) (node (node (lf 121506572230797) (lf 1008892084880736284) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111747289283) (lf 1008922871206674484) (lf 117111747289283) (lf 117111747289283)) (node (lf 8634112179769926238370) (lf 134702523580428) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3375413) (lf 999900283755282474) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000375941) (lf 3506539) (lf 10000375941) (lf 10000375941)) (node (lf 56628540203047) (lf 94562295316520) (lf 56628540203047) (lf 56628540203047)) (node (lf 5302214727) (lf 1035940071326974016) (lf 5302214727) (lf 5302214727)) (node (lf 62129856929895) (lf 1103489672254357546) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187857) (lf 954857688062918700) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 1035947767908483112) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151174) (lf 9372062994310682837068) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 891813890416492552) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551422750854) (lf 963886877550231636) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 8043744281021662281772) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 105785658228184424395685918) (lf 9371972933313251541088) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326221) (lf 6272613645666841002010) (lf 3326221) (lf 3326221))) (node (node (lf 6375596055) (lf 918820090991247388) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768159698950) (lf 1026940568519524404) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927719) (lf 1103489670777962516) (lf 7449927719) (lf 7449927719)) (node (lf 3162439) (lf 936859785516154954) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740061023700435124228) (lf 3449251) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 2751782949) (lf 123151745187880) (lf 2751782949) (lf 2751782949)) (node (lf 16174948557) (lf 1026938369496236096) (lf 16174948557) (lf 16174948557)) (node (lf 140203907735783) (lf 134703463465030) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11879456905) (lf 119855827861556) (lf 11879456905) (lf 11879456905)) (node (lf 62125695688745) (lf 1080992560946429992) (lf 62125695688745) (lf 62125695688745)) (node (lf 66526426882133) (lf 9371954912317672259668) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114783959) (lf 666609716570521612) (lf 17114783959) (lf 17114783959))) (node (node (lf 101165808386184) (lf 1144031961552699403) (lf 101165808386184) (lf 101165808386184)) (node (lf 2089143) (lf 9150620983040286703660) (lf 2089143) (lf 2089143)) (node (lf 1144036915530088606) (lf 9150666050922397696102) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3293463) (lf 1071957877122252832) (lf 3293463) (lf 3293463))) (node (node (lf 53330676293649) (lf 954848888547180572) (lf 53330676293649) (lf 53330676293649)) (node (lf 1663051) (lf 1144039658134208564) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 1103492969447112726) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211601)))) (node (node (node (node (lf 548899) (lf 3440987) (lf 548899) (lf 548899)) (node (lf 12013838499) (lf 9150548916650155622428) (lf 12013838499) (lf 12013838499)) (node (lf 1495239061920104516) (lf 9150503894947532996662) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1630363545429098538) (lf 1103490771094913056) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 112711552868493) (lf 954848888546885643) (lf 112711552868493) (lf 112711552868493)) (node (lf 15771984035) (lf 123151745286184) (lf 15771984035) (lf 15771984035)) (node (lf 14295916691) (lf 1053967664244621376) (lf 14295916691) (lf 14295916691)) (node (lf 132507191877809) (lf 1103503968455868496) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161240211) (lf 963870381587218443) (lf 14161240211) (lf 14161240211)) (node (lf 3691405347) (lf 7822239236948668891180) (lf 3691405347) (lf 3691405347)) (node (lf 120410684874907) (lf 9150593984532266614870) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204310388959) (lf 909828289194442764) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 15944730714125) (lf 1117019160485757030) (lf 15944730714125) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 131948912050228) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913040483) (lf 1103496267042521096) (lf 6913040483) (lf 6913040483)) (node (lf 3309863) (lf 891813892429758502) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3424613) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565667) (lf 9150611967044938924060) (lf 125905692565667) (lf 125905692565667)) (node (lf 121509793800333) (lf 8855473083357955145782) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177963) (lf 1103512761596231716) (lf 16175177963) (lf 16175177963))) (node (node (lf 647179) (lf 125351036780555) (lf 647179) (lf 647179)) (node (lf 97318390243469) (lf 1080980466318344232) (lf 97318390243469) (lf 97318390243469)) (node (lf 117112149942421) (lf 8855392030659290234956) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007251) (lf 6125057697579801018376) (lf 2007251) (lf 2007251))) (node (node (lf 10256777031044682629126) (lf 131950455947328) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1396180759362191382) (lf 8043699245025388494892) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 8265136760400524181660) (lf 9150593986731289870426) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3547567) (lf 828747003898052630) (lf 3547567) (lf 3547567))) (node (node (lf 121506572181645) (lf 1116978477548240924) (lf 121506572181645) (lf 121506572181645)) (node (lf 15369609413) (lf 1080980466318344244) (lf 15369609413) (lf 15369609413)) (node (lf 6778560549) (lf 1103496267310956556) (lf 6778560549) (lf 6778560549)) (node (lf 3522869) (lf 101166881636400) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221666949) (lf 3309935) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952419553286) (lf 981879282806915112) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449731143) (lf 1144026463994478656) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574767) (lf 134701583630378) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5435957261) (lf 981879282806915083) (lf 5435957261) (lf 5435957261)) (node (lf 11879702695) (lf 1035951066443415592) (lf 11879702695) (lf 11879702695)) (node (lf 118211661586583) (lf 8486466160781729382484) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 5534689831825006821388) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805764233) (lf 1053958868151468043) (lf 10805764233) (lf 10805764233)) (node (lf 1466523) (lf 8265123224305089069100) (lf 1466523) (lf 1466523)) (node (lf 123710025195679) (lf 8855491120846208843872) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260687) (lf 7453250302382673575962) (lf 3260687) (lf 3260687))) (node (node (lf 14966595743) (lf 1008892084880834588) (lf 14966595743) (lf 14966595743)) (node (lf 127008023044291) (lf 1117012562409111604) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526599) (lf 134700107235348) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293511) (lf 114361558040656) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1188972292932182022) (lf 3219847) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 26940786647049) (lf 131948911951912) (lf 26940786647049) (lf 26940786647049)) (node (lf 132505178579089) (lf 1117010363385823296) (lf 132505178579089) (lf 132505178579089)) (node (lf 131407411994799) (lf 134705074077790) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14027202705) (lf 126452897726516) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446957) (lf 1144046255204073512) (lf 62126769446957) (lf 62126769446957)) (node (lf 1549304248486510676) (lf 9371972926716181774420) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 16577650871) (lf 6051225687487578062860) (lf 16577650871) (lf 16577650871))) (node (node (lf 10404368998033136959498) (lf 1080983764853276683) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 17114259615) (lf 100059853537332) (lf 17114259615) (lf 17114259615)) (node (lf 53332689952801) (lf 9372026982006338224234) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244315) (lf 6494001601647080685604) (lf 3244315) (lf 3244315))) (node (node (lf 10625756967207516225552) (lf 1026906483658850332) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 99740291179273090748661770) (lf 1144040757645852724) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121098343) (lf 1103469879971020826) (lf 8121098343) (lf 8121098343)) (lf 3342673)))) (node (node (node (node (lf 1335429) (lf 3211615) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 8634058096983858167836) (lf 15235080355) (lf 15235080355)) (node (lf 121510062301387) (lf 8412679167994082541622) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407546245323) (lf 1103503965234642976) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 112711552966797) (lf 1144000076319801372) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055131661) (lf 131948912050216) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569923) (lf 1053968763756265536) (lf 14698569923) (lf 14698569923)) (node (lf 1085498367919390896) (lf 5460866824533992112136) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10182836931262867980292) (lf 1144014369970962486) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12282388643) (lf 918828887084367916) (lf 12282388643) (lf 12282388643)) (node (lf 990912328639266970) (lf 9150611998930776129622) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 140204243271902) (lf 999876089399148556) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 2214830101) (lf 1144046255204073483) (lf 2214830101) (lf 2214830101)) (node (lf 55531042021381) (lf 1008918473160097844) (lf 55531042021381) (lf 55531042021381)) (node (lf 15772459235) (lf 1103463281961631756) (lf 15772459235) (lf 15772459235)) (node (lf 3244331) (lf 999900283486847014) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630618117) (lf 3424615) (lf 4630618117) (lf 4630618117)) (node (lf 1026915284114751620) (lf 9371981903129110954012) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707800064226900869260) (lf 9371999931821271629878) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177957) (lf 1103489671985922086) (lf 16175177957) (lf 16175177957))) (node (node (lf 81605370723245044590002182) (lf 139646432772107) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693907620) (lf 1008923970718318632) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1098995421161226388) (lf 9150548943038434689100) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023603) (lf 8781388844198808289288) (lf 2023603) (lf 2023603))) (node (node (lf 10671546515) (lf 139647037456448) (lf 10671546515) (lf 10671546515)) (node (lf 16577405111) (lf 9371864818334892130348) (lf 16577405111) (lf 16577405111)) (node (lf 69825498701911) (lf 8855473103149164445786) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227913) (lf 828753600967917590) (lf 3227913) (lf 3227913))) (node (node (lf 990878240020267148) (lf 7822194192156302082076) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15369543813) (lf 1008923970718318644) (lf 15369543813) (lf 15369543813)) (node (lf 130307497435301) (lf 1103464382010146836) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522871) (lf 909834889216999492) (lf 3522871) (lf 3522871)))) (node (node (node (lf 188423) (lf 3359091) (lf 188423) (lf 188423)) (node (lf 127005875364007) (lf 1116987273641295912) (lf 127005875364007) (lf 127005875364007)) (node (lf 62128917192783) (lf 1026937269984591936) (lf 62128917192783) (lf 62128917192783)) (node (lf 110621361578709332567834670) (lf 1103489672657010736) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 3288604689) (lf 100064618266676) (lf 3288604689) (lf 3288604689)) (node (lf 1433771) (lf 1035953265466703912) (lf 1433771) (lf 1433771)) (node (lf 135804116066455) (lf 9371909876321398472788) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798679) (lf 6124985642184786214924) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416458901) (lf 1144030862645379156) (lf 12416458901) (lf 12416458901)) (node (lf 532533) (lf 9371927868729675431980) (lf 532533) (lf 532533)) (node (lf 140202699612375) (lf 9372063005305799114848) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195157) (lf 101165405241370) (lf 3195157) (lf 3195157))) (node (node (lf 1302679) (lf 1080949679992504348) (lf 1302679) (lf 1302679)) (node (lf 14027382921) (lf 1053965465221333044) (lf 14027382921) (lf 14027382921)) (node (lf 135805726941351) (lf 1103469879702585366) (lf 135805726941351) (lf 135805726941351)) (node (lf 3244363) (lf 8191291225207982391364) (lf 3244363) (lf 3244363)))) (node (node (node (lf 221195) (lf 3408255) (lf 221195) (lf 221195)) (node (lf 1400875) (lf 918834384642424872) (lf 1400875) (lf 1400875)) (node (lf 132506252353681) (lf 1035947767908483136) (lf 132506252353681) (lf 132506252353681)) (node (lf 1080995317913796782) (lf 134703328460868) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1812111379) (lf 128649974415371) (lf 1812111379) (lf 1812111379)) (node (lf 91882494582086001678942224) (lf 918828887084269612) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232909840411) (lf 9150639019429028773972) (lf 52232909840411) (lf 52232909840411)) (node (lf 136905708437688) (lf 7453178237092054122508) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10537361555) (lf 1026943869403299936) (lf 10537361555) (lf 10537361555)) (node (lf 4765294659) (lf 1035927976698888244) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457250336) (lf 1103463281693196296) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178785) (lf 7453250307880231714852) (lf 3178785) (lf 3178785))) (node (node (lf 10805813393) (lf 1116978477548437532) (lf 10805813393) (lf 10805813393)) (node (lf 129207314784459) (lf 1117024657037197364) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584129065) (lf 134702523695130) (lf 7584129065) (lf 7584129065)) (lf 3473749))))))
set_option maxRecDepth 524288 in
private def p43548 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fc0c88172a2db16ac017516b886a16228b4c6450e15432614d90c8a2cf192421d51658b0e40a21ecc06b07b1458e2b5856d0932147a8b0c63d05811f863e087e0a2bf11bc21d477390ea1dca3cbc07d01aa0a9c01e80888e5f00643978796a2bb03f409a515b80560f0a8acc1dd2291455e0e980cca2ab00b41e15153842609028a8c1410231453e0a384e6a29b139c2e684cb1586346c3008d24a2970f54273475785c21a1205fc757017d452607b80cca197432c046476390aa1d8a8a3c68d08cd451623c86a2a2870b9406680f501d607028a0c0cd01d203cc0e0513f8f9e1cea851c2cf214544f607b9138a2771f443eec8770fb944e616a80cc8ea30174039c0bf0ea221d439d8073000e091289bc3050199433602e91368fa702fc86681368eab02fc3a8875510ea219c39d87d3226f01c400483c6a26b03a48994aef95d22bbc32c8af6a26701a416b80cca26315c42345123a246102a897c5b1047d44b6019808ca2571cfc3cf511981b6113c88c5129888e01741c183c8a24f01741e451258fda119a891c0270199448623b80cc8eb71d6c05f511f80ba04da88ec61307f1406e2bb901aa2371cfc3f8511984fa1ca602e8728a22f1d4405f4245848a094a430c87910c21ac288ac05d04da00dc03751138e7e1e92888c05d007201c2867c57708d142ce02e90cf104a1e5c1288013000e42ca867c05d0e861dbc867510f8ed61dda3d0c8250f41443616d86848f93219c3e4510b842a0b023ecc7c10fb1432e86580bea21301441589107842a08ea3a9c753017d406e05f846920361d42882c2db0d35440e0748306a203438c0f850c38426430a85cc055217143fe02e80d1011201c487ec73f0e9543ee246853b0a0542660349098a1f3121c256428181020a0287bc76b0f0543d63fb87c10e9d43ce07482b7060d437e07482b721bd1cbe412872ea1e30b5c13047358e6a200284cc2d72131415682a857ca1df21fc40ac879102943b62be90eba0aa1bea436c86f10d91d663ac80be8ff721e43fd50e98db614fc38950c981ce43223afc75f10ee1cf23c7c0e50f1d42e6109823a8f3b0a0c05f90b90f391e6e43a879aa1cf2c4c872c35f16651e4e4338792a1c71e0c39fc8670e7d43861c384448e9321dc3a450a1a1420bfa854c6b1215220ca86fc0510141434e0408061041e434c141879121bb21dc3ce50db80c2434a865c75110ea1d1a3c7c04701411cce0238049037d1cc63ec80bf0e661d6a391c78f0f2e1c8c398873b0fae432a86cc755017d1ca605f87510eaa1c8c394873b0fa6432e8658072a1af219c3e950d58f2e20943eb50d3841e094a868c383099a0f3a867c06f000a04d2396c72d017d1dae433876aa19b1dac43387548e5b1cb43ab47a78e621e9a865c009079143260d8909c8ecf21d43b350c780be00dc06c90c580de427e05f909f0e75430e1718069067609823bcc8550ef143061178d0e8edb1f3c3bf472d8e5a1db409a50afa15e1e3a85fc1cb026942f6171834ea17721d43c7477590ee1dd23e7c8750f9d42e643b8752a16f1dfc0f950b581860c1a859c13500de42c63b390af90ea1cea856c781215721dc3af50a990fa217a853c7310f2d429643f884990f22122122c797017e1cc43ac423d847a007c12250a3841e0942850c0bf0f46427e43a8750a13b013c050509b80d20b8c84cc21304c1425e03482e30426098a84ac021005a08ea849c45b08751efe36683b50a6212ea39bc7370f7d424610e821f0d8d3d061258f4090f7200437d87358e6a21c239cc73910f5423e0a4834ea11b0254222508b8da21c4a3d8c8790f611ce639c88690df5422636886faa10f40d401750858ffa12ba841c051047d420636e87128f7321f43dc507f83fe41ea83ec1e520f704ac0dd5079891a140a83bc6cd092214cc09584bca0eb04cc0b35073965241c61af8b08a0df116c34d506d8dd21bf2835c31504960cc2431c8630d611ff643787fca0d3015411f50678ff2204e43e8812a0cb204c43e8868a0c703cc18346fd8d921bf2830c6b1102e21bc431480390fa200a82fc029005616ba82ec535012a080c0de505b84460b8414c505985ba0a6282bc57b20ab21b4437882ca0a71b2c2e087090975414636e8330a09f1214256504d842e08541ae504b86ba0854824c2df0531411e26d84d3023141161c68402a0870e342055041a08217c42fe8ccaa08333342f98cc8a07f0bfc3c788750f4540f60f084db0ad140ee00480050002112426583c7026e40e63ea903790aa1db281ac21704321b1a819c69b0d4640c616d80cca05f0434251502d8a5a1102815c6bb0d821392814c1d70ad11c063738700a04f14f42bf481d90ea2072812c52d0889408e06080c7040d4086324870a8e071b24381501f8d921b9437f501d88ca1f3c80dc8750fd913a616d868289c713a435e84e28b13162438550198b061c2a80bc3db09c5404e1c39012a02b075c2c3856aa0271074201500f8c92403a808c4d502d1403e35b900d8a6a1c2a41ac8791069402e32490098a5a1c2a803c3f30a0d40162f08ff0a00711ec06650018e223ffe4348ffd90fa21ea7fdc6bd0d6e0d4437f4ff9822e06327fbc6c10d7a17ac2f282e504c133ae7fb8ceb09de34527fbc4f109e6336a7fac6d70df53fce24a8497005d3fc610d82dd04d13fbe29d848d0a01) (q (ReplayFast.packedGroup 6 0x124425f528b8776130a944c0f30b16075c819528788f2164a942c8470c354a0e24884bca5030a441ae527f8ca2186293ec59f0c5949ee35c870aa4f3149c1ff8518a4ef21143f152758ff614fc939c82b0af5414e1dd9052a4e314f42825085a10a205a937c6d110d23ff4389526d90d61bea935c52722d31b2c8b452698a52499e0c1851aa4cb20ac41687fb10da12bc35386faa4c7168c2d0802ea4c3124c28c5137860644da92fc673019a496c23f858ea4bb19cc066525b840607ec066525990da3fd292bc12b09794956919858ea4a70b9c33f52518c3e1c2a499c2910c5d23e647c835f1265493e3f48818a49b085414c524b810601f492252498106020491d524790da212a922c4610831490e87d9241902e48fe43686faa47b11fc066523b8b32186a91cc4870a0d48de03087d721ae429c86c800f04a548d60418453106148ce07380cca463007411d522f8a4e147a916c053014548ae203840b070e4092914c0550481474607a91d0a44f1d243e84f1381ba034406d8f12a44b09f4911c38324430f2490fd13f00dd481e0e884d3240e144c1018568a43b075c433c0f5019904f602f84cd10ce40e409e521b8076017c069921910c61d9c3a35219833a022290bc6cb0481485601c80db04fa01ba909c0d5082600fc04652118a5e0702907c0390792483689f8070a417148c296818d003a028a904c0470145481e2898ff8a40b03148cb85a50d01480e34485cd0cc146ee04491bb03e5480606b803f082a02328dac639236947fe01b806ea2db16b48b651fd8056042c08683d90bbb175c2ee86c6a3f71a5c18745af8b5e1b1a8fcc53123ef1b3438551f58a661c2a1c7c391071e1b1a8c1d0af04a50ae615c9182a3e7132409b51f1909a205c28051ef85b2418a8f6c4870a0147ae1059115215e09428f4c365023d479e2258830a3cb019c0ef80cca3c71b2c11e51e1806610548efc07123bb43f404551db8c7618ca85bc767216d47662cf85c0a3af18dc3358630a3ab0b6c183515780ce455a8e9c6990e1547462c38206a39f113441851cd86f20c741ae51cb861e190c16151c985b2078c8a451c783c645ca8e2c4910f7d470e2bc8464a3830dfc1e351bf820e053a8dec1df00ce45ca8ddc7490f0146e600b83c6a36f0b2c2e7868b0cc146d62cf8632a3671d843a551b18c6e18ca8d7c57900ee438c0f951ad8e3a465a8d5c77302e9469e3b08749234d46a620a808aa34f047c1b28088a34b15e40f951a3a06a09028d0c137206e00620dbc0eb036e10cc051519f8b7e1c2a8cec6c90e1543de2ba84c903e643dc09b503f8596173c345903f04a5466e41890b6a24b20c489251998b6e08d28cbc2e70d0546562558120a327413411d5191831e04c28c7c137221e05d23b1c763003146361c283d8a317083c3cd8286a3130aec3855187a06a090a87fc0db21fd46161bf83c8a30710d405251818dde1c7a8bfc46f0d4545f63f68464a2f71c741738378a2f31dcc0b951778112434c3a5515d8e7e01da8a3c0eb08620292896d12b00dd449e0da870a87170e2c1c486c6a23f014415d8439014944760e68830a23301bc88bd0b1217d43fe346844d08cd435637785590e3d434e39f806ea1a320bc2bd4795a1461e5481b90bea19f43541e450cb80fa432a122c0610489431e071914690fb020c88c472380c61c8a43cc1c7218d21de06e846490eb112c867486f81064472433c45121a1219603e90fe90c7071c8ae485f80d6452242ec1c7223d2166224912690af01f48964855859e434a037c05d00dd01d602e807480e30174038407780ba01da0b9c07f02e509460308250811b01f4046428381020a0a0bac07f02e905de03f81768797018c1e543c980c60f22044c07d01110fde04183f6878f018c1e343cf80c60f3a1e6c06307990956030825484b3018412c425380c2094a12bc06104ad04f602f813c826f017c09b413980be04e209dc05f027504d602f813487eb020c1fa408b80fa022a047c07d011d21462308416850f020414343f981060fe2142c081050921364378862907f21bc41f480590de20123dec86f0f7920de43788368fcb21e43f2472790ce1c9a420c8671081202e433880a8f17219c3c5476190ce1d82418c875222d1c8643a87208fb721d442847c390ea1f6a3dbc7c30f6d20be418882e903720c440d4801906220023f5c8310fd5211e42e884c8fd321743f4483990ba20e23d5c87d0f55211643e88468f831f0442c48278f822112412c7c1104d20463e088108fef1f043fb47cd8f821f32395c8250e55210e412885690472094421478d904a1e3218dc8550635203642a88228f8f2154406478590aa1e12392c8770e491eb643b87c68f1321dc3c446b190ca1ac23d5c85f0d610c6e3d5831a8e571eb418d40198e560062393c72700311c9639280188e431c8400c510181b2017488050a380c2428a85fc10300be42fa83fc53320fd45be0e2916ea1e301a487847018d921c022e1c6cb0b854016034900484c301a4130426980d209a2132c06904c9098e034826284cf01a413344bd8d9a12f20a7c067029d170636585c08b931b2c2e445c58d9617122e3c6cb0b8d130e36684c2897f1b3425f44bb8d9a12ea260c6cd09811bfe36486fea2eb1b9c37e4ff180d23fc28b9c2e7019945c63c181f0a2034404037516f80fe) (ReplayFast.packedGroup 6 0xa9c044542b86c20bfaa14c36305f9509e2528120a84b149c220542380d6006c01292171c5950860ce80d30115507e988896aa83b00ec0cb8120a837104c04551b38076034c8d9541980d601a437985eaa82f0a9c046541580d6019c36086bb09d5504e36294118d7e13aaa07c6d50df5503639a84aca8171cec037540986ce2262a03c20f0489436e16790daa3d709b48f554058c861c2aa01c7ab10d150063ea90d7206e436400681369177092c45d53ff8e1a13142b653fd8b3a170a9fdc6c10d76139a9fcc89d03da24ea91ad2350e7517b61b3889c8bd317b435d85e8a36706748d953f78de64f229e9c6d10e1d3f861ff862c9d63192404f84449d531bb49e94ea787060fd2751c1cb1fc13a867508ea91d3e064c7534ea19d423a8c0cb8eb09d4306740c88ea0a367022c8d98120a7eb190431b8404a443005c0039220a7e707940b253f1881a0f0a9f7c63f0b814fb601c807127d70e8c9f4c7ad0e79489e913808aa7cf445439d824f10614f961a886fea7c701ac03283eaa7c31b9c9e4520f86fe483a9efc35f11cd240e1af8902921f0d7c4875113a2260bfa9edc0c700d6019c2b693db0ad54b3e06386e9259d4f763d683a092d325a406480c706a24f661bc8fcb8dca1bf27a4c92306be23aa4b4d3d900ce01ac27180691fb63f2c7a48f9f09961bfc37386eb12d2245412588aea7b7126427353d9818e1bfc9a492cf8dca15b2414d2cf10514f5e38990d1a1a222129eac529030606ea9e9c06b00d219bc2f651fb91523d8e1af88a29d6b032406091fa9d6701a40328f631d6a09bc7594f6384ea09f47b153d18a521c2a756cead04ea3caa9e7c27104da3e029e6c6470b914f2e498835f11ed4f260358069278f16742f550cd8e821f5486653c58c5218ac2f253c385960912391c72304a54f0636086c504494efe29481c0a77b082c9ddc2d304a54ee629984baa76f1194869d0d30fe11f7e223840f07ea0e843e487dea76b031438e8684a76710a49d8c38708054ebe16680d521b14eb68488260a757028480680a4a75313fc0bb53a781ce069c05053a5872a1b1a9d1c515208909661678258a743044c26b814ea73f4e64363539d86be2e0a9cdc58b2622400a9ccc62526db0e542025357a6c24d5c0a8936ca70f11d492d9386a72f211c40c5395a45640b29c9c66f27231bb438f538f89224e3637b86c6a7170f641f453898dd61bf29c3c52f0b1d4e0e0ea92fc8d4f14f49c186ab0d4e4e1630a90a50e1d4e0e29e86a526ed12a635584a90b714e0638481bd0376013c052537f8b3a17029bec7eb10754dee2cf828b0c5d4de637b84e0a6ef14f428053758c9e166c30a53738c92027c1605371875a0efc017515b803a456a9b7cf8d1f32184c7d05183a30601ba9b6c4910ab21bbc272536b88da164a9b4c39d26cf1ac49b2c80109594d8e29a8440a4cb49942be514b8de6452a9b0c52b25054d7e229866510861d629aecf2303263b729adc3f30a0115fe442882f0afd488e90b82c290e7113c91143338dae0ccc37d873710e54d6640088711fe94d5e2ac858ca6ab14f42815353806601c487e8856a6a314bc9a7c20103794d364268880a69719ac34f53498dd21bfa9a3c2dd0436098a9a2d111216204d29a1c2d7266d4d0602980a4a67f088411186c6a67b1b1c111835ca6773fbc278853b102a20ac2be533981020b243ac53378426098a99ac56d2667030c2405331889e0e0c1e7913b07f14cbe07b8480a65b114c1c185d3079d4cae2e983cc9fc3040c3e94f75810611444184f739ee615cc2bc8f749ee73f842bb8f72a65303a415780a4a64f1b64388532581e64c8e0ea80cc884f109c385532181e64c7e0eb80cca25f0a6c897531d890e140a98dc3d1005d4c460339310a633126493353178b3216e2906d20d078d4c568778502a62718d431d8402a62301ac27146a981ea039c77643378892487c1e6432f865e1aa419b530f80661044045530d89fe0fd2985c5e104d14c2630983f6a60f072c982c10302e54c0e88d8466a60343f404452ff81ba111c3e9519580864652331c6130cc54bf616f80cca5f718ec31752f985c6098297bc4ab09e91d7e255875f00e14bd607e81031db11d7e3af8120886b10d4052864309014bce2c281b5040d4bc6392873c8fa7017c3e9510f839605cc8878136a5df016401752ed841a0a8c14052eb8b4e4ba637a86c6a5cf031438e8680a5cb025c16052e38592083414e8282a5c3115c2e683c8a5bf1a3418052dd83b2043c0a746a59036221440c88470ca21854352870ea5b70d5c8e6431181d20292184c311018a0c2232dc5450cb61c3a96cc535013e070296ad2d525af4b5c53c85ff17d94b5e30185fd14e14b565ff8a770c022faa969c0a305814b4602380a4a59f3ff438752cd890a13b425752c5890a4b12965c4ed259314fc963d0e90afa20bc44252c589da43a425792c38ffa2202960c52f0b194afe295870aa57b14ac25d52bb8932146a95cc6510e214ade2e0839909594ad624987bea5670b7c1bc52b1892612ea957c6370e154ab60758480a5571af437e52a98c8e1c2a953c63f0d454a9631e870aa54703ac05252a18dfa1aec2e1529f8fd2106a94ec525092612f294dc39d08354a6624292978ff612b294ac49309814a4e365870aa523060c0df5277a4ee49fa947c3bb251b))) (q (ReplayFast.packedGroup 6 0x2e3c4e68b8b258a067c96554a793c60d8c5cd54a5878208e42e354a3948e047468054a183a20332a4fc36706be27d2a4ec9d706c62e3a798c36714153cbe93687fb109212b4355861a9e4b3cbc79285771e61526e5c8949386c627624f7d49306ce0d7c4f7549393a20d8c5c4542d93ba0d8c5ca4891912250b2a45c2e10d393f7e08481309ee707441034f7186ce28a270fd48b0ae615e470f489186ce0d7c44849fb86be0d9c4fd4f279e4e15cc2bc8f7309563ca2793cf271fbe15d47b8549189e613b45e4548b9c3a15dc74d5451973251263008a64a48f0d4c73a4f35a48e186a793c4ab1e6a15d4793542d911a0d8c47053b781ba4eda912c44f244946ee06991baa1ef072487b51af81ba46baa10c0dd28b11cc622a8730a83b037ca1652238e0a488a866c0dd21991f7e1c087dea75f01f49d752df81c64b7aa0bc0d903e50cde06e8336827b073c09e520388ae480a81fc273207d4ea622690c6a71f03cc103537b8c7a5122995c0ff28394c9601e94168d4f19443535319839a4ea2985c6cd271d10d60758434a583080496052f388ae4caa8d4c0d7235149f60eb92f2a4cf0b64992510f8206443a905c52f2415486601d9218a2ff19048bf51e181ae478243ac0e110e921be229886e90cb00cc43251d18a52526a482c52512090fd622383f4a2f70774a28505b83ba50d27bfc03b28413ac629a8eb09e1718f49bd498185ca4c2a46dc1e322f522ae2949318914b075c8e842b981d60ae2431c05f10c5215e0688856913718e493e41b7809e06da283c62720b50acea45949c8153229428380a90c6e18f4a4740a98a0e229446d80a911362604a47807d0102020c78888ab0c8e0acc4c894911e152606054889b00fa020c321863f114a260411e8f0a930318fc321898092a7101c2028493070e130244dc8a512a622ac2068709113622d620384050726499a44dc8a50a0e254c44d88b492b3174c391489b91b622ac2068709010601f432386431322492442787eb08360e744ac83672926226a054c8a50a0e02a446d8f7f1249526e0c1851c9eff22ac3848705010601f404086470c86462415a89911efe5246924884f0fd616dc20d40a9914a141c4a988ab081a524420384050042527ca45949b0151527e321809306ce226aa48c8ab081a5244a4ec0a500421012a4dc7092933060ca4bc51b292b1b141ae4981930208bc11588d8a923236c455840d0e12020c03e86470c862644924884f0fd6106c1cc839d12b252440519493920a101a46dc36511b55246010804f252a1022a45c0c5053200b420249538a0e229429c8952931f0b840664981916e08c4450495386ce0d9446d89531136190c445495391561c2403f808300fa260446e863f11b2492442787eb1036106c2828399073a235c4a988d0930322ac384807f010601f432386431322492442787eb1036106c2828399073a25dc4ac8953892604ac26048db9336190c46d493588c215ea283c8a50a0e18f4492c35f06ca232a283c50706be24d245ac36706ca222a458c8b111b218e446d48b18c8e18f44c7450791561c2403f808300fa0d941af88b11196191c4c0884f0fd6206c925841b08320e6422d8925125e0e7445a89530976120c249850712e1249645588b106ca0d7c46586471302213c3f5924b108e220c40d807f010614e44a085050ca21c3c49589290db6154c492498181060204924927f132522c61af83651162191c46548b186be22ac041807d0102260430d884f0fd6206c925841908b622c445a892a920b060ca2b48b58e12162a458c07f010614e428289050bfe22d42aa88b0930316644974905920a26024a5c21304c122ae45586470c8a252a455c8ab128e19241b288d8920b15544b948ab91562414a458641291f0d9446e548b920a252e1b288cc920b190c324894a91570d9448286490bfe22aa482c5ff11412296a4588a5120952369208feea9171c2403f808300fa18dc320863f11fe239447a9249109e1fac40d841b07320e74474948b11e2141c24184baa9171c2431b88ff0c7e23d4924884f0fd6020c03e864111ca106c1ce88e907324ac2452c8a52916231432385ff11e9522e1b088e2a9130b5c13354878052007412047558eaa000c008920ca90b084c1325483880646d2a40d2470df548869108254a8ff1b0c2f5547d8b3e18e42e15313a62618baa3dc0db0e4551e61bf83caa8ef46fc0b7547581d6029aa39c2e10c5219fa391d2210e4551c60f1871d0ad509661078258a8df1bbc24c855f09c151b62af92baa8d701540985469873a4c5a36fc6df0daa1b6c6b9546781ee03cc2c854658dea518e2ce85e4a8c303bc187545f86ba0ab48255177806645daa2ec4d30add516e03280e522e551662bc8468a4130394904423f842a08faa2bc4930a355156363838b28a716a401743f58702103c1fa5059843641628bbc0d122ed514628a856aa89f0c1c321830ea89b14bca02434d8bd217941a686f3029d512e0ef8378a8930a4415f473180fe018c26381cd0e624702a23d44512a213c44a7544589e613bc4b253bb8ba64eeaa21c535038150b60ce942ca883069c051543f8c8a50f63659008a8771ce4387543989fa15a2a1bc6690bd150d628a818ca67308ec2e347a185021e8499c48a3915a222408e88a2a867019c0b55431839e50be2668136a85b) (q (ReplayFast.packedGroup 6 0x9c2054c8786be321a6abc35f19092eb608d92d8949714d48ce4a458dba1c4250fc289013e14d42058027070e3ac41ac81bd01ea28760fc80cc9433027c29a840b004e0e1c7588477019a05ec0ea81bc942707fc0de4a0b872a102a502c5352525240640d88850e1d1976400883a8c3b1bb42f74333872a21b20f4c223042a170a0ccd4b7208609fc1f782891e4a50b452586cb06661a040cc900903d20d9c5028a0a83d32eb4a738bb483331b2c0f4865d0332287c8048367120249fc32886d1108e220c3878a130d4e18740f58a269427286429f85f71426287451fc6f328c524061b38901145207ac51f4a298da652049ba4a1f86ce291450f8a23201228a2511c6d109e64904a7241998d9619745119009033129264ed83631725290ea7589d4833306640f58a430d4e18745ee4a438bee2f420cccbd913c62f94279819926ea07ac5fb4a238d9640247b8465d8cba0d9c5218a23201228b232ecbfb29f640245f141e98d96355c0f483670cba292430e81eb147507a62068bf913be40240f44d5794662ffa520c49d005d240627994f28cbb29048048d568cb71b0435d84e08c3b1b6432c94ad0c3907ae1db937e83d330045f08bd512021b44279853d29ca206c40a888510564f4c32d857d0af619740f481eb224941960ec810f03193dc6a7894cd0c330e649bf43338d960fbc804861906ce0d7ca4f89ef13fe27cc279836f13ca0c5436b83330df621ac40a92391fde443a436c3870b8118664fd8d4113de1b2c804828d0512410c13f83ef295e42144ea89d709e6186437786f113a6272c7f790651fe91866821827f07de18641b789cb1fea21ac42493750c363dc44ed46198d9609fc1f7864d28e61864205859d10960e4c43686c71fea0c744e5508586c62e3c5c684f303324dd430c861b172619347b8c5951ee10666243884b109e1ff440d81989ee31bb42f7836f04c1292ea168f25296e0fbc3588a4a9aef27ec67e8d771e620d9c1af85fd13ed3cc61b3835f13fd35dea53927f0ca2211c4418d410da21c426a0c9e106c62e6267eccfd295d292e13f8a210a5a52e2519c367148d28ae1b38a4294434a145198a2106ce28165028a06944328841b38a2d144a17f45154a2194420d9c5118a4b0d4e17f451c4a4b8bfa286a511ca230d4e292a510c3671492288451a4a339e623dc45208367148617f45194a419aee35045208d7529ca121c2799084a50b53149428bad29cf539c5dd5285a50a2f6c5f185fd17c14a1694294fb0bfa2f3c3538bee833348e40cc84aea9f72f5c3538c02a50b2f546008beb250a5392a62cbfb17d217f45fc46b18d620dcc20594fb070e11d404b9024a95713cc7fa46b193de52ac4fd836f07de531438f86cf0dde0d9c1af89e513e227cc4fb8315090a1664358881b1fde527aa62c3730e32102ca7d8393072a0e1c04b94c50e0e11c422254aba9560d8c4ef89e10bfa2762a7dc40b004e4bf2a7cca0d294d53a62ce94e8a9ef17e45e854f586be318aa79c367145d53c65ef8bf917fa2ed45e98bf10a7a539487794ef8db2194c38754e7976e1a9c5d74a218b32186c1b3884f29ce2882a76c0f7061d53ae1b18b8ca85b52dc79286c90e1610ac20f942ca9d31b9c2f2542d881600841c38395051a0a2482185c104820b1418780ef07cd27ee4fd942c94230d9c5084cfd86ce0d7c4fe4a419482047467e4a1186be27ca506c36706be2802502ca0514221a9c5064cd18a7a14fc66854df8d92102c1c9839529bd539e40d94e5890e4ddaa71c02f064a537624e86c6a0cf121c8339238a9a73ff487454cd97a62f7c5fd8bfd090e13cc9bb9067a0ce12b299dc5431a2149665ec89e317964cec6014f2980b20902792d4b707de102c0138395070e3c941578305055a44dca6685c729ba1c1c20f94d31e520dcc1b689fb06be4962794c40b005600840988387004e09fc1f7837306da4e0c79454e186ce27daa69c40b07260e54a6f835529a61b1aa6fc6e5298953762058387055e11bc2224f25a96e102c1c383950b820a34a5b840b0042090479254c586aa1b1a792c3ef296e102c01383870056008409894c5058a108c2158289012e03347b68f24a4b3496418a836713c9531e13f8f29a85a3ca4a6e836313aa27844f189cb13a23c9e79384871fea41949bb5259a93e27bc1b389f313fe28044fb84870da2166483093769e532e344e68b8f1736531c29e819503323ca27b6d3830b1d3c961628097270609fc1b9836d06a63c94a2894dd1eda0d8ca6a89e09edb2f3c5f78f6d13b13c9679289ee9edb07b429e8f6c9e4b27ec1af949f1e4e3c942cc861b06ce212c4ff925913c93c964fb811d1e4953761b189d6a8a351445c854c5a98a4672a6dc9f70c0226a2a6cc9e129af2764a6ac6011349534e37387570d3553461a98164a67707b499d54cf80420902a63d4c717115336239922aa99727ec1b3835f293e27cc50089f7250a49c2a64c8132471531e5c68b9124724a162cc92851031531620f86a2a70f0b7c9c392fca98721ec25954c189e612caa5fd47702d9403e2938183201e146aa5ed26f0df518762cd86590c3952ee2cd87aaa96f0d64a5b54b988da162aa5bc527296b146ca59c6b70e1552c602c84448e731ce487454af93be0d8c5cb54ad908e220c3884f359e6a3fd2a55cb91173252a62fe8b96833f) (ReplayFast.packedGroup 6 0x1ac601680210d6149562cd86590c29438607b83069f5f11e434d49d386c6274a4dfc365137d3cd61af8f0386ca2c8251fc529116927d61b48b008557212c42788370fd651a4155841a938b27741b289c493870d944e149f386d22c324f2c3651659278e1b08b0c93a70da457e46b1872a0e1c99c461180a2028a0cfc6b114423c0c7d7819f233a143c1ae86c3064618442028027226e033451f82c08c23030c2028021070e028c16185c10481067e0cf8a2113dd067e51089fb0d623c0c5108faf033e0dcc4f1836f27260fbc30889d313fe27344fa89f913ca13cc2cd86d3062a1bec435884910c21854242864d230227c24e9c6b11e0628840cf86112726274c1af8f3513c1278e2918405004e033489b847f24aa0b02308c19f1e064e4c35883630c22274e365870b0a1e0d741918325080a009ca80461186ce13ae5cc8b910be62e4a0cfc19f144213ac30889ff13ea52dc36594da8c235444a5b86cb06be5362275c36309d652dc365836728a113ae1b1950f033f28844fd8f030d6228842b8949b1f5e278c782819f13a628044ff89cd0da213cc37d88691ffa13ac4f28353062a18444f889f306f13ebe0628303080a0b0401080a28c233ff436884850a7e1eac9e986111f5d28fe07586a293c71b1428b835c89d727fc368831d06ba145c874871113e2196427589f893a7274c1af89e093a713cc1af89e30da21bec4348ffd21c2272c52290e90c9a19644e98a3f13b5438618e835d0a2e43a438889d30cb213ac4ed419f9e06526c3588f0514420d8ca6b836709e60fbc5cd8b8714ca067c5bb8ff510d643841cc937f2a25067e18e835d0a2e067ca89c5fb149154464fa89d786be275aa87c367171d526e510949b1e61535e1b38b98a9372884a08d49b2822535aa81c0eb0145526e1b1836728922e42837c64d20dd50461af94da9ee351a49be841a833f067c275c6f5029213aa79ac9d90be6276a781c6b114423c0c36594b7293650444f789fb1e624e4c1b7827f07de540c7b889cb13ae3cd44ed550386ce0dbc9c9827f07de0d8c5248b8f16ee3cd62cd84f31e69526e78186b12935537e5dc8367141d526ea6f949b055a4db42e15501a6e217042e48395047200ba7b8cf71293f0d7c4fc4f718b361b4c7b8949ea9bf16742e094cb870e1012a63c9cf06c62e1aa5bc5230e1552d6250818b0a35529e37d886b106a1fec254c4a9095943863f287fb21c14c9e4238883264d526e3ab869c9e071ac45108f0327265044a4d835f06ce27dc4fc85f313fd52762f98c9ea9373504a4d94978be62922a1ec5f317e1504636486e5233a1c7c1aa850d273d3c0e51089ef1e0609fc3588a2107de27ec1af836713ee27b491d884b106e51a411789a8a5cb35342768d1e9e0709fc51083ef1e0627eca53949b2476211c44191751492196499352598d7e1bf2797c39d209d3c0e79785231e053cbe1f786b1144209fc6a089ef1e5e2e1c5c88b8f139a2e541ce923b09e6212c42787fd0fd6438625981a308353cbe6a089fb294e0d8c36889cf13b2275c1ce84f31e5d403e37985e49edb0c749754f2797d23c1e3008a749e0b0e342024f0386b252d2780c4f119c93bf61f1804d07d528862948a1f830652d2358c527015652640ccca1f03321ac42128a20833302ac50f8f250d6210ac20f82c105860c0ca4381991a26076c205904d299d344e0c691cc83330dcc0cc46b18156287c79286b108e6163c0ea81988d631ac44f749f383b6077ca08835c8d63344c50f8373233a0fbc4f986b09487121c2428d0693e70d7c4f9949e942b13bc50a46b1943e344c205802b004204c41c3839306e64674055904307de07540ed81df06da0d7435c86bf0d6213aca4e8efd24b2350452183631e4e272a689c0ab1a2649ec1ae4d13943e5402506c4ef1a2527ce1b38a0d13fe288c4f94efd833e2e6a77dc35d1aef076c0c646b18846474c1604199a26e1ac40cc4a1f8156149ca4b8189112244dc0cc82c108461ac6173869e833344dc97280cc8157066450f80aa8333403c055c27f07de02ac296919d296e3bec0cc84730d6235da77dd43d0155066605594b71e4a14b47b68097245502ae05586cb0332107c385419983321094a5b80ab1443102c1ca85c0833302aca5b840b072a0e1ca8140ab8156107c237919d144102aea5b90430512066403f807d06b23bf451086c929be1a0477d80971e023c1c385868901553bee77e8289296e2884a6f86810d920d64821819900fe01f4385842b01563c04783868d061e3bea77ec359296e410c0cc86870156531c205809721c102ae0558011016e01fc03e840d08563bf47808f0508ce1fc486b83c7098e3c0aa63d4b71e4a0a240cc807f04fe0fbc8ce840b019a00ac010838706e604c40ea836d2996531a510d4b704fe0fbc3588a20aa1b030ca80550b8a62107425d84950926102aa84c6ef0d8d541e7f984bb097a0e1c093802eaa0b150c2804f319e623502a81c5c705621112a80c18d0056102aa7fc387097553f6368923ea4e720549394199833252dc50f54fb86be3192a79c35f0bfa31f2a78c35f18f9539e1af8c82a99b05c40de4f7189e63dc2a62c35f193952062ff8a94a8c70d7c64d542d862a0caa942c471019949fe1af8c5ea48311cc2c5512589c2138c360849d028e0d32842c14909c53dc6a40861a9e4b)))) (q (q (ReplayFast.packedGroup 6 0x14cca7f555b86ca2d72aacc53f18d5555e1f989d2aa571704a9585c8a52718fc949555585ca17aa0f5c64503d5554e1af8b2eaaa312342a186a50a01553e81a823aaa9b0d941af8b26aa970b943405505891a5412aa4c11b2a8f07940dd4a138a5222d43228a12aa1b1b2c322900c88130e1c2044c3f8da21b5c61f49e586be2792a7fc12b09855156320919ca75702aca2a80ab092614949d594ff08094eae0558525275553d616b869ca9af54c45cc549d8dea16a43635497846208bc52f548d8a8614f468b5049a0920d72a2ad327080d5146384869aa87b0d9459553ab8c8247da993c64123f126e630089b8a4ab18fc9bf49bb8dea5152055c9bb015653d45da46b18c7e1ac2055d4510c8202ac364900d137627ba846c659264e4952502c63f0d350ec6364831d0dd61b1a0cfc365169506662468b40815726ec0cf83b10332319c05589bb272631842f98c5e876326ec0cf83ef211a28140cc8c5b18d2317429e84070762274c63043b18c7e16742e083b108154e1e34d944f0d4106661af8198a11b26ec0cc908d06be319c4dd93658c022a42846c9bb24fe06627b8c4f12919281631f93aa8333067c0cc89bb17722ec44dd860114d1274e92a90a52a0126ee0cf8a050156274c0cf89bb0d92101c320900d13f527364e68b0c9e4b0c549b449bb93a628149c989bb1952527464b49bb940a4e4c4e9835f17d250f45fd40ab937602ac20349d3833e274c7b88a0528a2190429680ab270d20ee9b2883a9a83121468649bb8c7e26ea4e9c9d3033e066631f9451033226ea4e9ca0528a219040558d410d9240344dec9bd13a6535a6a0cd41033e2814a2880ab1e4a102c1c394970ce642344dec35f06ce26f24e1c367138542363208373019a11dc8465497881600b4a864d41833e2814a2895470c824e4c792840b070e55243398373019a11dc6a0908d8a6a42326a0d4971a8155260cf840b005a2814a2880ab2a1b1904792871f06e20dcc35f86b3019a0a64806950d06b902ae320819f1e4a02ac1b99136aa8f0dbc9c983ef17b62fb45e78be716fa13cc2cd86d3291a2f04377871f0c9a3fd443588490c2955160d782c2aa87190c34d554186be2c7a502ca05033e190420347d790861f5aa9fc35f164954f65c98b3986c22c2a253c59916722c6c1ce83150f56129c3fc84b0aa772fc42fd8a74a0df1c3c837857aaa6f2d6c1b28bd29edb2ff41b28b72940b28140cf84071eda107c8ce4f6d8d92410c34d91050d0a102c373802d07260e547b682610bd54eae365870b0a5a101a50cc35f2a6d27fe1b089fe940b2864502819f28a214b423993878b1e3c94205922b0042039c9d593a701421ae41ae81fb270d51460cf8406940b067ca288a05137527061b289c0aa7354bc58394e50a7a288c40d8bf5110a5402583cb07171d540632c86d90e1d2816a28819f1e4a0664204802d005654020ccca05033149b618a886124d9514650c819f28a154de1b28b30a8a30fbca8a94512a6a0d7c1b28b2714462cc2a9ac35f2a670d945925451aa5e51445838a232a630d845884b0786c22c1aa97cb8d2a5b0d845825515a9b22cce1af8365166553665898361173502ae0cc80ab26e528660cf8a19080d2b2e3008aca9433067c0cc80ab26e60c0c50c54a786be3242920c601152948ee3008a6ea153204ca724f7188e6101a4f9c6b30d6a17924e8c52d248126fe189835c93771ac4205419f93a2067c3208a3f137627cc32189be93e70d9c4e8c19f0c86190451f89bb16020da44e849cf84fe48ea4e2c4790b2126ee0cf86410c8628fc4dd89c50c8627ca4ddc9bb06ca26ec0cf8641147e273c0cf864329b1129e1ce85990652529ca3484a72151273e1b389bb833e190451f863f07de26ec44189cf073a0aac91d82a505423dc2155c39d0555273e3208369139d544e1b08b869377067c3218641147e26ec1b18afcaa1f17a42d490f0a93314fc3874a3f8e1222d2441c36913b1067e51f8527252628fc441819f2a2a149c50f950f272627644ed85f5134927d618a86e10f55220e4fa8883147e149c0cf8a1f2a2527d61b3819f110627d2882d1050d45443688686a29427149c0c194990a361b04362904b0b8e0b7c2148299037a284c0129382aa571b0c8254883947e149c9498882aa4b145c36348839106545451f819f0a4e287ca9255299662549e1b28b98aa4b149ca928365233a2722a92d19d13c1548e5b8952186ca2feaa55c35f13b1220ea5588832a2a28fc293819f143e26f2a69c365165152ae1af8883aa2a28fc2938883143e27724e6c3611729220ea8a8a3f1106149c50f89cc9107545451f819f07de220ca5583610a4e11cc2c788c31376526492d82d522fd52ae1b08b13137652ac58388ab10d2534c5814883aa420d844618b131376060c4559499160609fc16f836d24760334423905d110643a458355218a4e2764479818329320b7c1b6951f819a284e04a8a12aa3b1bdc0a484e4aa371bcc1ea84e0a9572beca558b06aa3311bc34d55178dca1c7a51fc19f2a2a545c51f950e937b0d944de5517947e535a9bec41b26fa16e2a8ac19f06ce274aa89c9bf13a12d1e5a38365176954461b289c8aa1f0d94a6c54db8c9a2912a6cc35f1379535e4dd836113995266294949893e70d9c4f953a587264e92a4dc24b1e1d4ce627784f31a1d) (q (ReplayFast.packedGroup 6 0x14a4364959723392c4e58992c51605565e29481832bde1b1435f86c3245e49a41fd842d2b2e04a40df55ef8a52060c95981f903c657baaf8d0a924d157be28e842d037957b61af8c98abd70d7caf4c365165d579e1da955cabcb14d4824835d004a0b7c1b9951eabc748e4af0d3970c29577e03580ccabbb00b42515539aa724c72aedc2b320e1534e1f98416a0e341c4a698b90aa670d7c5825067aa662e324e7c3f3073a43e483387ff02e2211c4e7835cabb354d4a9755d793ca2732aeac35f2a5d56ce1b08b5aab633c0c5c4507186c241c2ad2c35f2a25566658f8365170d55c6592822d15294cfe824835d00524cfaab3c81310650e3e1c783d8a67f00b4251933eaa572d641b08c7caa032d0c1b08c5aa9b315ac272541587324fba94fd29f1031490e17293ac942717042bfc05904751066951921d03790acea86857f08323f2c2bf81832b3214a450981e30566559a854c1e30ad9400680086faa1271b549214c518732424a20cc57f1f96106259dcb3b06c23142525c49b07a20e5a20cc4191496273220cc419149654ba837c82b10fe41ba20cc41914962c1a20cca4b21520edcab88645083254ac2e094152b4a561c4b450a9a152292ca6c50a98832292cab0959524b242a4276906d2b1142a629e90a92b660e6443f95012b6254f492a9582aba7126c36355d1873210eaae7d0ab0fa156ce24387fb102a12b425793550732046c0b895b2ab5731ac1b08b4eaa73205c3fe90f8a0df1b6c29f906e949715fc7e58a4aa8db014c0df4a4b8afe292c0c18a1303c60acc92c92b28567060c2bf8529142651b418e86eb209256ac00f82b32a7256ba525d54d0afe0d941af8b3313ca2c9429e8a4b163e57361f989d322ea2caa525c645149556a69b885c0aacf4acc36286bf0a3e101401083872b5e464c2e382b32a73057c37f5495a566030c0ea9380a5674acc1ae546d8c8a0edca95482d842617aa2bfc82d29ae558420c81832a1a24d441695990a5252542bf946d2b2a13cc45a85392b06544c230857b2b1220ac24287fb095e12b408d83992b5e06fc02885c4916b060c29488b50a3915fea4a84190306543449a882d0a521b2c2bf8a12a9771b44a5e457f8a721c2c15981e529b22734a89958308c215fcab342b383c606f49c080c5239a0acc8b15495905a2c1a91fc6510dba1c3a845c6d70df621a47fe9080905b20b450c49358a524a4a416c419030614a4a869561126a51b4949954d1e6a13cc1af8365163e2cbc59184610daa1bec91f886b105a1fec2c09549259924d620c81830a525434ab08a130a725254aa68f3509e62ccc845835f06ca221458f8b2f105e24d2a4ad5990c7e4fbcad583ad0d8a28a6202851e9427060c2948a130a391066ad484192a5d16563018a6c883356a4a6b950d2b5254e45839561139a565424384f32a260fcc2ca9495102e206440a87fd0fd220ac25790f92b06046c1cc8461145210642c0953d010a07949bf8709038152561f9859509e6121c91c8fef0a0205c429c9583145254f4a4a95888b2b13cc31f94bb102e206440a87fd108e20ac87c839927de165435d86150c9a1a6c38f845b0a7215eaa5dc63f090e48e428081710a7254acad5939307320c4c87c953d0ff21b4ca5d55cb87aa1bcc2ce85eb2a96403aaa3c1712a8d1d8e3b1811eaa735434ad49561160e2734aca84f32a721b0ca6c90a907324fbcae550a9a1f2544c3fc83f3215154e6ab0950d2b525654a9c95cbab0656c6a6c95632a2554e631f95ab02e256c440b87fd21f25364a89839907e64954a9c55bb8de656eaad4d5a91431572680782e504c1571e1ea83eaab5356a4a9a55bf842a55baad4d50d2b7e5534279836506be56a41b795c72b92205c91f86d7162957261af836509e6121c4f283f3200e3fbc2808171162a2c8c29c83150dae1bec4358861292a166c59555c786be0d9458f55c58b3a1712ae1c3d5201d26fe13f89bea92b56641ea86f30bd6138482c9494ab8318fc9fe55bfaac23cd2adec63f0b9156ee1ea85eaab731fa43ff55b78dae21ec87c5057a0ae1beaadad24f082d56ceacc904b2092171c00f87092b5d56c69aa923917520fcc5fe55af837606fc07380a4ab5b121c80355abab32412c2e152e98d96167497455a996660d941af954d13ca2c7c59295a787e6288a9aac48726a956962d185a12af5568e2af88aaab432864a6b559f9e6a5652acec19f177155c629a86450042026c1e09570ab370c5436b8330a82b05ec0c185a30b425054abd55998d86168c82455978d8e4f6cabb55959602564e1b08b88ab230254066558f918623861b088e0815702ac8af4c3b8da21b5c3698c3aaaaf14f4aab507f8a6604ac83f9341037d56360f18568a4e743ec29d9272ab170d8457d5513aa262bfa5bcc6d70daa2de2ac4cb0306c22e2aac3d58717b214ec5e555878a7e14f45de54158ad65052aa8c3f32aa1561653283611499560e5878361172d56060ea81baaaff180c2fd8bf2aafb1244a84557baaee00bcabcc17f209155de1918325005d4bfe04192feaaeb07fc0e080e502cd301637d86d70daa3012ab9c12b0a6606fc824907f003e0292ab8c40b088555be16a8298aadb07742b4556b824242b40f955698c8a1702ab3c65127a555961b28b74aac70fcc3534b6786ca2d9aab0c3bb2ab9557e24884baaabb) (ReplayFast.packedGroup 6 0xd9458984f114c1296652c89532b56041418e8b33160a2c0c2789548966729644a995ab020a0c747b895e494b329644a995ab0b32041418e953506ca58a45894a5989d6254cad58599020a0c741898b33031e4b24aca95150bfa560c18c95e52c16544c29a8b792bca121c4269367102e58824a9c1052be61b140c185290a3e04ac29984c1037e10a44a9410594b24c1c0828b3316cd579e37986c728a7169ca29515f8c820ed48af4a59a60e0414300836514b134662778d18815714d405555938c022b72983d307020a48ea983c10516662f8a082c1052b561804527c35f06ca293a589ca61091a31441af8b1494c30d7c59149cd978a41dc5da477b8ff641ba082d5ab020a13c4279877b160641dc580477bab5604143bd907709e256223bdd5ab020a1ce62799592820b27340829077162656ac530853d29751cae5c484870ff62054b1084ac820b2c4cad5873906de0cb42cc84fd2b0e54543689589091a063cabc90e902e221fc440904910c22014104810509a21cac3bd93068e732c4cad587391ee25522acbc171212555262998b0315f614ec7fa909310e205c4417907d0af93dc65bc836117163dc41f995e72a251ce658984fd2b56063c530959506322de41b087391715547e5a18b19169e121462854fda1d253f444052c989e252445d54b13962658acaec8183093222ac29490490a3e15841b58025005a547c2024b13ab562c4cb1192c92a912c4eacb8b132b560d94b13962989e213cc5a056278da20d7c39c8b22ab2f58bc58955498c02295a964c3651627589cb14952f0e1a56ac0c185292b2e2c0c58084f1259255245895597830614a41b095892b2e2e22b15d62b0e1a58c4b1696252a6958b6b18962b0e1a58b4a9a5631ac561c34b18952f2c4b060cb1288aaac6358ac386952f2c5b060c29495f125661adc0f181d50a3a22d40de842d0e1558ae530962d2c6258aca9a5631ac5a58be53096232a6958b653096292a5e58ae48281832b465892b14ca612c4f588ca974d579aae2f5ab11c1832c4558962b092b2ac471b3424989052be21c6c99e509389e2424a845d08b162d2986ad584eb14c158861cc80aa94c3180453d836514c102ae320846f015610ec29c83ef0a01587e63483611699586e18a86dd109954663209518ac330f541f155f38a52060c27586c50d7e0c74af892690a3e15841bc80c9018a57cab08c641088941ce29e935521de42024f1c36118cd13ae27582b320e60acc275836106ca2e42275c4eb160d230687a846489d7278cad1818f2b3e56ac27588c0a89317f45ae4b2d8bfa2c3a460c4f306de0c641af8763965a2c9458a8599090e314218cc4f3160a2c3446288c115f6121c2cc86d71fea21ac3fd886121f212bc18b831907360e7c3b144eb86c20d94acf89e32b4656ac27995e516660acc2fe958328922e542758b870cde0f544e786c3201d57961b09600ab572cccad58a19162156ae599952786c2549aaa3c66f27261a748e4869aaa7328645eb461b939e2c7a155c5ff15410a862cc8c851956585c62a83f3073a0aac30d82a12c2154c62fe8b48aa530d84ad854038c022a02939c20f0f430b243d0526d81c61a3416690a09e4b17cc3008ad698a31b5c93649e393c62c1a4f2d4031fe9278e4f2835f2b3e2794628836f13c62de479284f306c22c1457d8b031fea3dc429d95ab10d621c41f9811b102a20bcad290fb0afa14d4aa34f2586be13cc4e6836f16f216641b08afb16063fd4242886b10d21eac3fd8313095a57941ce951298a327945998a192a612796792959f2a5213cc599961b06de31444f2859906ca2c8c58a86d5090a0c54430904b90d63012628c4f315fa2e545bc8b8b171a3dc41f783f3170e14d4b0b86410d7231440b8904b06a629941168e2898a314ec9398c512a71512632085f32a7a19bca8c4f2586de567ca9484f32c365864a24836516462cb458a8b1f0daa12142cc8f24ac3b11f4350561ba9520d942fe8b2eaa532ccca945619ac2e1ae4af2c1832bc950361ce940cac2f190480655ab89e61bec43587fb259a12bc24395aaac2b0fcc7e95317aace4c5aab8c65d28d120ee6248c6b2ae20e74242883b28d12d8e5b1836517bd584e05f880d0a955846152937cabeb2f842ff8a6eaaf31b6c2468543262a1c4aaa6c0292af12c1eaa68b06abe70fec782840509ce0084ad780a52be90fee294818307f657cab06c02501992cce599954d2c19583e1af8c5cac1b2ccc5835609862a1b8c4265061862a1b8c8308feeac0f13b479755cd8a6a5152aadd55b17a9565e96595492589439eafc90a50e292cce7e596072b2e41b459995cd21ce0d7cb0455cdab4a2cce599853d2b32582cae68b2cac170d94b04c9cd2b120fcc7f7881b110a43a2acbd5972bb1581e15990710a6a5154b0395e90a6a5154b025607ac120d7cb035609ac1217fc527560986ca581e2ff9584ac0b0d7cac1560386c22d72af4d5e9172d58061b28b8ca1cf0d848734b3396662e6a414c8290af957fe29e853f1a1557f63a987dd07e957ee64e835f17dd556629e9558a95b52b4afcc5990c2d57de1af8ca0abeb05440de55f3abe655da99ed33d2091565e29481831f96565cafa86e90932147c782840509ce00841c395af02a605441f292a3037957d685488b4ab2f4e24acb55f38252026c0df55979f96))) (q (ReplayFast.packedGroup 6 0x278e0c1851e8c37186c99e48d38402234a4e7c2a722ed234e055852f11a6163246ac6bd09751d8e0558493030641240168762919f02ac0c1890520920d7482e81e31193009497e48c7815614bc09595730986070496e95752681230e98b90068ec714bc5144419818a030c1bc43fb8d9a02acb0b852f07f61b141ab907f09750fee055852f0d9a0fec25e84190c370694943441986e60dc4055852f20924cf4012871b247a162a1fdc3fb015614bc9ab836f06e655340a786cd2c2e12dc10081672aea4b440e043fb815614bca7f43198b3218520ccc487090a342a00cd5d72b3e16640cc831d0d720c4c00c83192c2e0fec20c835f0b321064a89839d06c22c1457d84870dae4d9a20cc41906ca1d8a20ccb8d16ee2e1c24386d726d10fee055852f0d721c2cb0b86c513c6286218cd59f03320c74189801906320fec1af859906c22c1457d84870dae27921fdc1990d7202ac29785030d8a02ac4f183fa8633567c0cc831d0d721b1400c80ab0a5e0c644f183fb0a050c6657e836529510666aeb81991632006418c84190c36230ca9989cf118e0d7c57f48c781561064a99852f08e6545436886fb0c8221ac93787fb0a7243e49d595d091870d8430d472b84024a1a30dcb1906321064055852f0e56186c100936a8e57006458c819906321064b0089cf2b3202ac29795150da21bec1b2872b10d5186e30d8b2486330064ad88361063110661cd84188e730b641bc4199963200640cc95d706de0dcc39c80ab0b32233c46a8487139e0d844648c511626231c46148c9919202aa46ac59901560d8458288d51186547a467c36f0e72233c57ec76315f9233e1b987392482273c05583651193544cac788c883332d1c39c8b1900320dcc05585992a522d0c4678b0111860662464c64106e22322461c5590dde230a0ccc19918a20dbc58b4b19803229862fe8a59ac0a57a2529c6f50bcd288e3008a9e943f121c2428c6a8033006492c95a087f70c7436280ab0a5e060c934851f0aae0de406483fa94330c7436280ab030649a42ab8379018a08049c049e38aaa49a245ac881148920ee36281830a3e10b49a7464b8ab20dcc1b8939a8a07192c3854019803241b4ad042a18a5e164a00cc2a10032140cace84192a7220ec4e7952290772cf41b08c54883302ac29781832092007c1ae82df004a22d410084190b25140e4f18171030620eca9b8b471eda140c639836116a5140e24385430a06205c3fe90f9073a2cea41dc9e3030620ec50c8a1f139e56946234a1f98b20d845a04a1993c605c4abc961f139e315c1b08b3e90775404aea883a93c702ac297919d20920d74a4a82231ff60ec200cc2a100325682469c1e30add0e6e32080ab03060e6c0129048873f1b6c36e8c22873714bc0c18a1f06ba41742ab92fc86371f743f742118ade4b0200cc0ab003213f429794b926d6075c2b741018db6150c24693150e1d0066055852f28aa278c529832d06d60db450c8a232b6616641b088d311ae2d7c5a78b5d0ca21b6c242871110fe1fec4248861095a12bcafc835f073e0e6c080821106360062529c0ab0a5e51548ce95ef14460d7c055852f28aa54b4511d4811905278e055852f233a278c1b5836d2a022866055818320924174b0649e3abde5402464c473019a02549ca43958402164a150c3950e7202ac29788c90d661b94385864b1432288c34387390dca1acca9089e306c20a8250cc6e52a7123261ca88c90dfa2864511cb4b16e2273c59e4a198dfa548450c88c9072a1bf45dc89cf174d23261ca873906de23241b28b5b16322d0c5a78b370b320c543718a0b890a4da24a9d25b0b25232639c952e918714bc92f871e872b230c1ca86e514310e564618a1906ca0e541af88c8872b02ac29794550d92553439c933f14461b1c0bd837106ca554c1ca895314150666243819894170d7c2f88b2a9187230c35986e50dda585c470cbf50be22ffa461d4d70e7202acaa6852f0d92515499f817b14461b1c1b888e111862c3c1ca89530be22c2a470c0ab0d92553439c933f14460dc4363852f28aa2384ac1817b01561b2439c839512a60d842f88b9292a702ac0bd85a92af6026c92d8a0b2886015c4a94a3f890e123466e439587160e544a94a2382f61af4251802707160e4c1b889538a5e11d4ac8843c88eb11d40664739815614bc0c1855520920dcc8e88a1f06e2009451f905d0199129e9cb9006820b13c466a40ababb602ac5b181050d8a0acc39c95ab0156041418e86b912a60d945a28b1b16ae1b5c24384a72c2e17f45b249538e720d9429481050d8a060c28f83ef09d61afc93493db0a7256ac2cc80ab063a1b0c58d8b690dae4e144e983fb0c9a2d8478285e48e7356ac91d80ab820a1b1405582b38a66495a055c0ab2b560acc2798b468567041418e95ab015613ac61f82b30e720d945ad8b730a7a52f239cc105015656ac27582b30d8a49a429c831d187e0d94a5e8b72856702acad582b31e4d0c663008a528157254c83b810512a62964ad5831d09d602ac18c953521ca14f439c84f31e691ce61af876321150c661b280ab820a254c52c95ab063a063c0558319160102ae082895314b213acad583132bca1ce42cc95150da217f41b08b971712121c511884d26ce0fcc40b83990156544a52cd0772be5254e4a995ab0b32041418e8a592a6a) (q (ReplayFast.packedGroup 6 0x562e9348890a9a314e44a8806b00ce14fc27188ea911b223437894d1297624faa68c6f106be52ec485448f81fa123c268488d92a21b3c37d8871105e57bcac595e910d61fec35e95f3111a534415988e6a9a31be40338065259a53442be55f386be57beaf489510d9e1af4af7892105662242af7c6f90df621ac3fd806700ca4b344c194d182365342af4c6bf018e01ac03395e91e921bbc271856b2c4a2242a68c1e529a157a6a5d86f70de225b2af2c4570416433aaedc3ef0c59227e095889eabab18a420255b3a80a02aa44fc367113d50269349408a88b04aca0453f78c1e19fa9f0c485099d3d0627894ba83e303640f8897ba1c601c24b1c95112f614fc29e8962917b3d0445e50ed80d601a429f84cd0992266445e824b1f4917b609585ec968f030403580650f7e12041f5498b87764fba4c4c9a10a7e25aa479c3bb0be623ca4c1c4f321d925fe29e926e89d719ac2754951916625444c4938912a2262437e89511312032406386e506f125464a88b4692cb19ac44d495193061804ad98ea912fe25444c593f70b3a4fbca22896507322616844929910d5260e4c289830c0626224c1c983130a4f842ff897e926718f44994983930a17e44c155d38e7e01c2ae8c39908b60f9aad9c6030c0226144bf95b18c7e56ae1dd937eab4b1314a23895d09da2622a52c5e11e69507601d941ca19b112486652df859a4b7a9cbc637272d278e29489e2a2bf14c48af545b8c925292a00c1e328b54c9606a9324a4fb039c93e521981a648629e7c523279d2cb62948b2c9a6f191c69b52b18a4a4ac29f3c06127cd4d7e041935e8e5b017c396518b859e462a21fc05f280110f621f87090879433e2e990cf277556760e39316a41b433481b885d002a00149064ea380fe3a8aaccc04b210d56564f280aaab2318fcaa3558f85b64c82ac5c1ed0af94436886869aaaf714f48405573818a1a02aa9d369061555362c981fb206555260a693faaa6f05341a755359eda41faa99c33f0d8d54c635e86bf023154beabb802f024605fc24e923aaa5b039405255298b420ecc2e055238eea1cf2a90c5df0d8d547e24384b0a91b1bd42f54d378b4608dc2e14d0ba91a342c69b55019a8200baa7fc35f1771537629a9292a9af168c8d454bd8c521a6aa5cc31d16d152a637b95d2a2a305fc58dc12322a11b7e36f8b1aa92b0d640dc548183aa4acaa1dc23b04262da29f2c66d0c5d4f3e2a992baa73704ac94e53978cd218ba9cac6f329b94e36094805aa70b321435053819eda4daa596c18116594dae24c938ca6d30b5416d862ea6cf0d7cac5505d8b3e170c9ab905ca16b032c85a51a98c7e170a509c03f2351085e3618217142548c60149230a6c7204c938535780b2170299fc387005d43ae36890eaa67b04dc0068830a62f03f409b53158c260a0a983c39308054b46061856ea5934f6c98852b596d2497e1718262a4b3069c0d5816ea4af0b9c3425241899a3a8a91dc1430231350629484a1030228a2671ca3f1a82338a915c17d0a35451e35f93c92aed448e37a8f6d0d8d439601a8070a11f071c3e94b5f96be3aec9e78f78a117044c363507f8dee537282ec59f0c66441c2e14f6d863e3db2800c053228d3fee0f0816c9ee305040b34c85818a1a125afcc8516bd3db6190802e9e6b0b941314d278da24002686c6d12875342e29f8d0c96c333445b04c0b981619646044ce1895a43e42428d04990b09dc1358ec298a305f4ac0497b931625ec29d896c987f257c276896c82f305e40918ba983f206e25c6c6f7093a0c8436341278a663fcc017812709792e1e53c8b7986be2a825b9c14502cd2da637b908e96cf0d7c5d44b65813e4d8a5b1c2010b212d86669854319c12d7e7c793cf1d911d56031875496b7321429e8c9096af14bc8ce4b55821604343634b538c7a46721cfc6d1073d28760eb856c83ff07fc50e4b4f962e3e3c13a8ec8968f22cc2fd8982968722a42fd8930967b092c8284b3b8222139a599cadb0496354a596c4a10a352c6e3698d2696330d7c54f4b1784e609f47614b1397322ffc17c8a7895fb024c1604afb8e321b1a436c63d15f621b4365863d20192bee36593d090db0a442cf863d0c6621b42014a618c7a2796297870a91a7006c013806500d60f0c1f2483b893e10123b1c01b004e019403583c307d1084616a830a803302ac297801908e60e5200cc0190ec602aa00cca6104220064ad0839b8dee4f9200cc019073620eca9884ef119317f45aa483b907613bc1b285fd178d20ee2fe85038c022ada1cdd5a127120846055852f0422190423996170b261ae40fd839b0a064acc0d3922b0881140e05596170d720e6c0fd820308e619041b891230a06069c8164211842220ec463cb2d0bfa554a41dc2110bfa0d94ac142118422568230dc4210e15084630d906d015620ec96081e304210c9e19384b0907702ac297919d107657ba3b1d2b513c9186e7e595a08a074124464835c87f71bcc2f34019803202ac29783fb0d8a495a1fdc3fb00321b3405585032c2e1d8c463861b11a5231e00c850320ee1b34b0b88c687f700641fd85028c371b34055852f26c2124437b861a918f02ac10088c694331b4436a8d2c919f17cc2fe8bf28a07006436680ab0a5e140c00c80ab119e279629783b508da1efc26184950a5e164c0d8840b0879) (ReplayFast.packedGroup 6 0x1ec81948ad8d961ad435986c90d9a1c1435b88ad12ba33d44aa85fb0c0633c4b41968719e5257635a86b30d921b3438286b70bea18042ff8cfb12ba5a2468048ad8d961ad435986c90d9a1c1435b88ad15662ae42fe85f3156e2ad4b44c3d52d0f139c2f284e103c219c4066968588fa1a8c07783eaad071b2c36683d519e15a0636586cd19aa1804557567f8e0e11ec4a7c2050b25247e021891e91331b344a78899023a23aab3ec4cb09923a22a8bc5a50c5d281631f8a052a2e1a72b3dd5d129121a72b3cc5a50cea18bab3bc10920b547d636691f487270e4c288840a86871b1c2f79091068559d6146835cace719d42f25555aaaa17921a1c2e306860982b38c647058959be32385c2aa6b54d4017566d8dda19d42f349bb9eda26eab35c499260d10e636591270872191c9a0562b81b609f4347962aacd3017406d82c9017d599e1099228accb17f451856638922598637b814909cd545e8e49516acbf14f49e9556b81fa071cab5565d8a4614bc0c6552d808e54b2951c051254556de27995b6acb712349ad56598ca2185aa92d52506b94e5e2d29396acaf19142e456558212043428d44c18a661302b29c2e110cd594638381baac9f1744afc564d84260d2497c495988ae25629f5c0390702104c9f58fe381a201ba7d1cfa304f209bc7c74fa39f0209cc7bc4df78a62130a6b1cd631f4617347d34d638ba2173c7f14d619ac237dc0ce8da29ac3065c0c88da495d32b846b18ae315ea17c4575422d95c629e41188a5e845708ac1168bec95c335845748ae10bee2b7a574c5f30bfa2ba26b0c5fb0c02180c6b0554f8096553a6b1d64d1ad217e46b1564d8bea17fc6b7563b806e58eab25c27d00ed592601b8070ac8f0b9c340564580660222b21c103026d47de29591f6ac83040c0ba563f8a2a4ec20f8c1c703e158f627e818cac7709dc03756398ba21c8ab1bc4cb09e958d61c1844f079158ce019807092f725ec0fb56318226053ab17c08100fe3be2b16c3e10b2558ae1648300ac4f1f343a756258096090411d96238c8e1702b10c1e10ad5469607091a4944f521c0a749e793ce26bc1258a26ac3f086c16e8260ac17352467884f31ac558161c683d8ac03173c9de8799104e181aafcd237079257ce008801704891f5e3eb8660921718e448555ef80be018419a55e987fe48baae8c2e504cd56e60a4816c8e6b413c39a940eab4b19bc2f2424380b245541215541888e119a57fd54115fd562e12e823aa9fb13c4a7e54d188f20fb29b6c6c126da147a9a6d34d0e2551ee294919ca8af1bbc38f855f080551162a581750eea207aa0fc5a50bcd502624e84e6a7f317841f452cf80b24cfa956c42325594b3627688512b72413a4c2c4ef13094b1e27f8f54a4d30b2ca3d51df852a0a2405550ed83a2219a813c1ab0319408e02e90c49ed300d407f819101b23d060ba952300e13ace0e784c9262d30fe22a91c0968f112426591c0934303c403281e30199266616e80cc9313113c1c183c692f303fc0e2817492db104c8ef49698aea0724a0b4963821e416a4afc42328ea028c010805126f610123afc0350ebd249e0e58136923f0dfc48ec4ab0741243e075842301460084201490b8b3e18ba479c66b0d39239e335862e91bf1494a2b489f81b601ba44ec90f11bd22363a080709057169449945ed92a220ac2f6888d211221a47fe90e91e9122362f6895109e23d222f6c951105617b40338065111a227429f84ed12d225740b3929d03ca227c4bc48bb86ce219244fc06b00ca43a4442882f204e116c1f5489d91122272446c82b0bda2224446889d8dfa25aa446c95100ce019429f816703ca4b1a415c5ed1112019c032816703ca20ac37e89a0905725b44a8806b00ca13c4a07886b10e21fec417857d12c64a74a68895e8bdb17b4485889f0bda25b408d895100ce019461f895f259a20043fd8871105622340b681e5123e15f2446c96d018e0324a0789a106a20de22f6c11b12a217b47a4853f12d2569429f94bb258a25722f6c5ed288a23aa2f6c88d12c6227445d89690bd922ee7a08950913b25a44738950911b2544063856d117625a4446889d11cf3d04483489d92d2124c4a88f4106ce0acc44e488d8926223245dc493018e15b44a8853f111b5024475488991761ba4372896912c61af4967926900ce019481181672046254445d86e50dd225a44b1888d0aea1be447786b30d7a032406080230036009409892b10a4a0eec5a38241280a0c1c7598363111122ee4488951111a22ec27986bd11e6239c83b892091e70acca2348e792a2223445d84f30de60d7c47b88e711e6557245dc8ef11760d8c44e48bb911a1afc35e80c7123a22eca0f896b0ad61bdcb12491d911a1af4377896b11770accad2488d911a23bc45d8969117b0d7c483471b8d7a1c6c93448bb911a032406385391176507c37286eb06f122ee45e888d12a213144c486f10dda265c35e8353123a254429d89790a7201ac45d926927f2408c7b448bb80d2019c26688bb1e7d247e03580671f9213347a348bd92a214fc37286eb0dce247c29f899900d2019c87688bc91df254449d89690dca1ba449f853f12452236477888d0a721af4ac5853912a201ac03389270a76138c49148ef86be23baa68d04f2ba21602477c88d0a72254435e94d112161bbc475853b11de))))) (q (q (q (ReplayFast.packedGroup 6 0x37ac73d8e2b1cfe38fc66a84cb04de2b0a456c6b30d6e139c35a85e50d96521c36486cd1c9237847198e2d19aa132cb0588ad073a32f2724c6b50d6617942db858f19ab33542e785d11d15335672485cd1c81163e36586c90d9a2b7cb05826f1c89118e00e86cb290e03ec01580290d9a0c0c3438d872dca0cb40a08d8108c6365c34b8d9d0b1e36140e381350ede429c411847908de0f0c6c885b719aa098c6c485cf04de4ef266ac6cb0d6a1acc36685cb0bca18141ea8d9926723c0466a458f8046499a231c6cd0d965a9c8ad840d0b1e116cb7281411b020cb407d80230c861a1c34d958f1b36112c0e781350ee21fdc23185731b315a9e2c7845b2dca05046c0805f065a1b2ca438d8701f6008c014864305363644022869b0b6e563c6cd81cf026a1da43a48789240235f41578d8b01020834392823506fe09bc6c994a51b11163e6c296e5065a0c1407d86870b1e041c0848d811b06072c09a87710fee5a9ab72c6c906a6363ab53c1232d4e038423585791b315a9e015801d0d961b3420683c30146364420a8d7c8b1f116c18286430d0e5b846bf8d8501c2116c383858f1b3621d42bb87f10fe61dac3c281c903e60644b538dff021e05a2b53c6cb290e1b241a9832d0282218c6f0968f023a5a9c6f996e389de2f8ab70c0230d721adc81981e103ba0462b6fd0f508cd5b764598206adb74d1c9a182c2adb3116443c56d788463c12911c02d0042488ab6ac0dd2c924444715466385a2198aa0fc669283d5b4e3e9843f2da300541e34ebbada209d41378ebaada33de413d8ec29eef076c1ae4f2b83fa1642760c1fd0b193ae613782751d7d3ab6361862706b93aae7568f2b04e63aaa75bcec11eee3adc7608f771d713b0613c827b04de3b0275bc2731d6d5b3e31b93690cda1a72b66c4250a124ec2b65c3db0b811cae297872aab4b1b0435e95a4ad93121427784aead8f0eecaaf55e18a564a2a9aec3f32bc21402795c27504fa3caa7a6c6bf0d861792413c0330c1a3f8c41387449e4711e41f54f21a6ba3c82784cf091e9a065c7914f7784ea09f413d8f76ad8b48a40dc547f8d7e51fab61cedd0b6e3b9ab60c56d0a46147ab5fc19303e559ce37685a52ce55af624c8520ad77190c8ce56b9891a0fccb04884b0c295ade324900cad6b00ac1488325236a0d740c58402ad670a449bd96b185865abe07480a2a5531b2c95456ad86b61b1a8c0c55f23015aaea28858aad2b1b2cb4a56a98e0e164ab53c1f91be6567470e56a5a1fa215ab4fd69f17715a8e4678be70bee2faab50d15702d55a7e1ce8ba6ad2f1b24366969717555a7606e80db1cc90956105826d04a95a6e67a822f15715a66214922cad2f52445df50c1a1822afab4ac2b704795a4e06c807099ab1b2c3668aaf19aa08bc5d556918f9e201ab47c6cb0d9a3394558822f175d5a363eb83cca27f44fc4c4568b84165a1e1658252ad0b44fc03a4e979c3e3a5c70d56818ae21202abac7cf0f893a5e2ba85791d2d553621483c2a88f0fa41f5968327cb10c4916499d8d961b244ce8a3693eb165c4fa522781ae26242089226a5131b2c3648bed023a28da8a1cbbf06be31b28a0c0dd22213476206915a9133259c44c4cdd8e0e07f42ad858c98731ad438293e4986f1c1c618c1fd1837078c2c6496b8d921b340668c1b288e25aa60dc967019926d61ef869a935b1b2c36486cd183630e461884f30bfa30b44598c36933b1b2c3668a0909e628924b3c6b30d6e019c03584e691671c1c38288b292bb563c34d41f98e0e1b2c364870503f222b44b388af14d62b1c560811d09e617f44d68abf12ba2b124b3c9550d922f241af8c7692bb59fc23c954c92ab1c1c365870509e6180c3008d0f1a3a259c459c479228a4a2494348ad8d921b34b408cdc83f322b40fc899d09e622cc45686cb0d92255408e92d514e225742f98a7292ab1b2c4d885fd0be626d44ae89b291671c1c8a083950d9622cc56a89551e49450608d86b30d6e450427380670d961b244aa8ae908f23c9456a51418e0e1b2c8a082010b1a136c1ef8166a2832b541ea8f24933b07e43648b86932f11f4351495582361c1c35a86b30d6e0f5427385e50bd6051cb4341f983f225524aec6b30d6a0f542f286b709c2139c0f087050ce25a144ae41f9915a17d430085ff02361b243829143133a4414351957517ea265c08e8a3d03f21c1c8a055758d6a5064ae3807b2ae9267636586b50d661b2435b899d15d20f54ae384e70bca17ac03d814705ca03328a1c8ad0bea18042ff811b0e0e1b2c35a86b30d921adcb45899d15d24b541ea811d09ce17942f58a47028e450ab45c11b0d961b24366870508fa11bc3b1957517ea047451e81f9019a45cc678c2d90d3907e635986b7028e07e42728cf109cd55d635a86b30d6e0f5427385e5028e55d2b44d1330bcd55d633880cc92ab2554aba568785ca2574b4181ff03815a0e07580e507d555d636486cb2aab518c5f64cf18e0e55d438281672ca20f7c0ee903292ab22b427985fb0c062554678806b0bf61b2c36486cd0e0a0f54b058ae92d0659fc2ad903299e31c1c36586c90d9a0f54b0596830b15255635b86b309c2139c0f086cb0d6a2554678895d2aaa5a0e36586c90d9a582c23c8ae899e311f423d8d4a92bb019c066495583c2019c38386cb0e0a0fac0ab85931a96) (q (ReplayFast.packedGroup 6 0x488c8aad3f126a5386e68e879d08c61b3414d8e1b22aa48d470a8db110ca063c0ce946b1b9d48d615692230e0e1b2c3668643053601641e1840d088248d49a98da4a46b1b2c02c82410426082401286cd055a488c1e1840d08c60a6c343934528d64d4c6d58da91b3e0b3c01a80710e761d143cd87f70506119c91a860f0176368c20584fd1ed14d16383829b031e06f44328da9246a1fc439f827500ed48d634388751b76077489b51558d9a382c7158da710ca063c0ce8dc52197015c0984e1b9a3a1b2c36682b71c56014c70d8eb1870e553270dcd1d056e38ac02982af1c4a0204705805d08c61c1c36586cd0d6e0c0c3438e2f088e386c0388005006a371409881ab031e027c6fc851f22aa0f0c0e29287070a3ac43be875b02ea0b4427f8e3728e238d2758ce2d0fb21fdc89488750b9638d413194712689386e22387450fee50847194d1d8f3a0c0c14d8687073200e470d8d1d056e38c4038873f0e8a1fc47588e211c5d3ac615b80710e761dcc71882af08c61b3418186870fb21fdc43a8e35219648d4758809d0262416c6e2916f1bf1432e27e8515219637e291ac403208a101c016837d1c5a4e5c13184490792174471150cb838a1b340388f690e8237143c2804f0262063c8d28e329a3b0a6c181879d1c3600e41cc84630e0e1b343218687088a34746db8da7055a488c03887450fee21d46dd8e211b6a100c27e85151b4606f40e28f6928d6367a710c40f2a813476231829b0072388468e8e309c4300e4366807110ca1cf40c7819d0e9251ac9008dd49c3700e47058e1b21e6369468ecd1d24011e7602e86b50606190c34b8f290f3a382c70a90f3055a00e49118e0f0c5e1a5c71082d11b4a385434b8e210d961b3414d846f080a1d8c89b8e190386114c20990ca8f3b3ca434b86b50d660c0c321829b0f3a179c2f28069226e48d471590f30426485c6d8805510ca06746e752358386017435a80392d2e0abc15b8e250c5e38dc16896d71c5e48d40385697807201b4b4b82132132485c02a8b72ad2f070c034829b1c660b0c6d3961f00e22194196873b03261d9c6fc814522b2378471a84c90275574e6df92191b411e7634b805d0d6a0c0c32195d300d24d0c1319347005a0824712862f0d2e38dc1688081053611bc20291371c5e070c30984530f39574e794869715be574c012801b242d574e34b8f2915be0ab435c8f77226d2b7e36586cd1c6e388c71585cf04ea2b7c55a846f073a2aa2794c6970d961ad4359830308de0f6c2f2915504c63ca49a2ce371c5a388c169827512b1455636586cd003e455268ed5d30e95118e36586c9060a1a1c00e80fb290e118cb4b810702125b8c1a9815f02460cb4b748e331bc237e470581cb217e03643b890370fee1d0468e8e312c664d146d38e2b0862028a68ec0d90d961b342bc96d51a3a11aab74d6972dc6057c23186cb0d9a5ba48ad846f2dd6037406c8e1aadd71b3436596e922b611bc38396970d925b8c0af9287081a0d4c196810708c603ec34396eb2c92279c39d87450ece1fdc09c8ddf1be215e423556e988c600dc36496e306a60cb4b4b812302be0424083801d060a5bbcb76827b2dd15bbe06e80d901a2386c6d2846f01455bb636496e32d2e057c23187070d961b34b75928704f616dc5598ae309e62b52b75c6c92dc60d4c19696970212041c2318e071be6445cb2456e99c0244646f556e3ad2e041c231806d0046499c0b65697ad2e1ae435b8cbd827e32f2b4dd4a50d355a5e0119136a48f1b24923568f81ba11a488d8070a18338a46e68cd393ce07e2456c8ad13ce37842658e2c93cf1b2436689e719a613b42788bb899a7279c36496e32d1d279e36586c913ce5a3c2778d4d045e2b6a4f3c6cb0d921b3427684f12d3522b636581f92d2e37146ea8dc30af243022c7c6b30d6e139c3658e291cda39e473a8de91cde38f41bf84cb0ba657945e1822f1a35118e18284630d96521c01186b50d661b2436683030c8622b42c780cd027e334c2f589e707ba0f541a98e291cda39d471e85b704de5b9e5598ae32dc313bc5604cd38d3604fc01185e11166334ab53ce9712aa392626584c71be9334e35986b709ce00a48788023238e0cec9338e751d2e25546f48e6f099a39da4aac6c90d9a334c55f89551a2d32f60ed811893cf1acc35c86b7069e076c0b081188b1f0c0c01482630b1e190c1828463115a3924745869b00461b2c35986b90d9a22cc1f1915b13ce0d3c8e381611e0217446f18e451b8e32f40fc4f019bda3a1c6e8967d03f13a2e36483531cde174471e4e498056008c35986b707b203340a381e309c9163e181802904c6190c1828463115a1b2ca43802b00461acc35b8e4907ba0f6406688b3028e1394b7081611c5239b42db858e9c931b2ca438e491c5a0c0c0148263060a118c45680230d661b2436686b711660f8c719915b2c16279c2738de109962b0a724c02311660c0c0148263060a118c45686cb0d921b3432183e322b6279c7458e871c9239024f3c1530282056c0ab810f25b237fc7098e3d1ce639d46e681910af2279a745c58f0d661b2436686b709ce2b0c65e8de31be639261378ab515ae13cc5754cbd8d36008c26684cb238e3a6a561cd250c022b0a456c6cb290e008c01486b50d661adc34b83df07c211e423785e5019a098c09f84e7115a) (ReplayFast.packedGroup 6 0x428c11a8de50ba204ec2db8e51098a463472748a38d9a378c43190bf1b8e37ec0d593f0913308cc3648353067622641968663055e027401b8e0f1c1a09b485190bb0e7601d244cc6c904660d4c04e815f02b2234c10088af0d9a0cec933806b114622641368de31c82132c72248af9bae36fc19d92671b8e01ac4b3826d1ba2132c45748d38cc64d140ea938e846708cc182830322ae1b34231866304661d8c036816a8ec706c49f84233813a09ec70980d9013a198c1578e4d041a00dc182829b00de1cf43a287890fee08d411988d30ec6063c4b581ab1bfe07141af910092d70ca46e648d38d0e10342db8e6d1d6210c473895411ce51d8e91685b71cd9198e04e8037044e190c161866308b60374038873b0ece1d8c6d788d31b3e1c1c6dc81f913ce164c3648353065a05641ac8da1217e368a469c6c906a60cb4383815502be36e46d0859315be36923b1c66301ba027401b80710e7a1d2422d8643044e0b0c14d935324021034208896b053621940c7866301ba027401b80710e7a1d2490093530e761d9c22d8643044e0b0c23187070d921b341a9832d11a61d8c098815502be015c2c98e151cfe37ac56fc9e7038e04ea3b1c29b0cc603749a98411081a027401b80710e7a1d24900845b0c86089c1618dcf0ec6374a469c40d08b6065c36586cd06b2381c0fc89e711a622ca4b5c6431cda39c43b1c387297a1012331c643013a089c16184630d9a0c14181829b0cc61d8c4b5813100ae2b7c43283591bf2064c6d88e149bf338046d8c6cb04f616dc54c8d1d86be29c256fc6cb1b6209ec2db8a9913630d8c4d8496b8e0e1e761ac81bc8ec707543b1818f040221946dc89e712d51d8e366813100364e0a331c643013a089c161805d060a0c0c14d86631baa367c34b807d01a22194b198ddb031e1cec3b18dc3114a376422c879d1b82073441882d31b8e0754034923d040d1e7623c8f728ec7064c1ac8dc08cc7190c04e8227058601b438386c9060a0a6c331879d06a61d8c0e08b730c86027411382c30d9a0c1489c827b1145265626581f88ec71b2c366846f0ec6499a3cec6cd1b5e219413d818f033a065c4518e131bfe0744b6e46639b6e21940cb83591c09027633180dd013a2b7c15692230f3a0c0c34389951a3a37e46d891110e8a1fdc233844b089236eca1193209bf32b7c365805904820094933879c9a3b1b2c366840d1a3a36ae02c83c29a3b116c03683ec932b198c04e8adf055a488c3ce806d08c61b34182829b132a347420a8865031e51ac6e781971c0253447b94d1d81ba4d4a4cac0dd0d961b3402c91548cc7027456f82ad24461b2c366829b0cc601641e1840d08de36dc437c0d126a5198e04e879d0606198c4378db70d2e36f422c84571b76508c90e486f8cc602c43ce8adf013a0ab4911829b1a3a4d4c432840d031e10144378697114a265474984591d21265622984131d0521be73e84131d19198e04e8adf055a488c3ce86b50c86198c6db86970c5e21bc6da846f080921be34b8dbd055a190c35a862f1b561acc181861303aa217c6d985e50b9a265489b4663853603449a9809d15be0ab4911805d0d6a0c0c321840d0cc636dc6d58db10d2e020401c862f1b7a10141688db5070201c439d87cf10624b840e1885f1b65198e206809d15be0ab4911879d060a0a6c3438d1d080a37e42098e7d1c9e1a5c741861305a200cc03e805d00e2219439d818f0f361f0c3ed8831114a0a0c3318e81002e151c4374df9806601f402e8e8d1ca61a5c74982d100e2219439d818f1062070c23c82069a3b00cc15686b50c860a6c30793970c5e4d0c34b8e431caa083c1678275050644ac7f14adf813a1e7402e83050606190c14d82c31b4e01f4068803300e2219439d818f15be38c434b88a51c6e38d422c91571bc2073c41882d31c46075403492fc95bf02746d3803301a201c43a287f7053621940c79353081a1e7436586cd060a1a1c20884151c5e38ac1c38adf078638b402b84491b8a11a40cb85711ee637e256fc06b08b602746d380330c861e74343869b1c66563c71a844b0ae65a3a04ecf291a3a0adc3ce8303013a063c0d381b11bf2371401a80ff00d601c4919873b038645e204ecf2900d62b7c68e82b7055e3894040879d00ba118c36683030c861a1c9f88dc5006a3d0400f809d00a638ac91a958f294a48cc71a8e2300e2070c22582cf213d48d671286b50c5e38dc782844d1c5e0e0470d4f41860a028c794806b15be116c68e82b70f3a118c3218687246a1a6c225958f1c693ca656f845b1a3a0adc3ce806d08c60c143438e2d1e523d041f353f1809e04c29a2c2af0d72069c1ae4f4188920adc36586cd00a63ac47179235078648b4013818f034e06c4ac78df91b8a38d407f803509fe07347a052358d9a103404f846702621fc46e2873f21c93ca656f845b2a853ac602986cb0d9a3ac270dc40f1c42184c3f787dd07ed2b7e68e82b7055e3894181829b1c621a5c7948e3705a22b7c15786b91c35347615b82af1c4a1e7435c830506060a6c05780dd1c62347456f8e1b9eee217a56fce2b0d2e38dc35a86b31c5a17941bf92e115be1f4413190dd04120a0268ec6cb0d9a014c21880a30786009c0ff479d86061e7406c80d11c1643cc6d2479d9a3a1e7436586cd06060a6c70d8e311cfa43cc15680591b6e))) (q (ReplayFast.packedGroup 6 0x3b421383ec9b07178476f82730596172c170867b0cee3b84040820f21b609143cc87f703ae0f542b685710b0e3bb4347844708d63bac2068f049ac301dc74f4427870a367cb66842724a21012213d6cd1b3e109a66ac14f274204442ee4cd383ca071c0e28ed71db2510c4b14c518ba64bcc9ff866498271c342b647a38f46304c62892de9927183c2024c139826314613982791dca3b7c61bd0c31db9304e3d182cd0d1a038ca1547a3859a11243d287a30f52435c3ed87f725c2480c863837d0706183c20684051dd52bae38e8ead24ad2b7e22484571dda3bcc8e3871d273211dc9024aa981b2056476d4a2782b63b924dac6890d163bb477182d910bd26b62e9837f08ae0f3a4cec29d0501265615b900092d7024c0e0495589a6136484848d398d2324c2798cae915f08747bb48ad8dee139244cc5292455198e246935c84b3316c622965b18b107be29a843a827b03748698e20813b027409e81ef1b0a09640af81591afe36646c081f9099613246c98d9b00d6198a12cc09d1b1e07be0f792470d9207bc1a9813d1c26055c6f482591b9a01940fc84c91cee198e0eb913683df01940f744639c66378471689951b89096609e816102ba384a09ec09d08c61b243668687027a0cb41a996e500ca09640248153026237a40c79247038e198c73980e10af246943c387f710ea08cc234846b1cee39bc2268447081a44dc73c8e711e0a41141c686690ac20f62331d2470d920d4c6f486cb0d6a1acc35b869707be39e473785e52299096604e813d065a5b9436483530536373412c8daf24321d2c86b86630d2e0f8473c8e6d07be39bc398c37f25c1198e364813d065a0d4c6e6829b04b236bc90c874d0f0a06740f287070d9639cc3318de9248e164c0fc90c1234a13140e18a268cc748643a68785033a071c8d2924684b31b2409e832d06a637340f28707056e38a49438cd3248d07be1b69136827b07bc03481e508c61ad435986cd0606190c33182590e621a5c44c8169009204c41ef846f0bca5b6c9a38263035618bc0168405239237a46ff8e791cde39c473b81030b9a04f244cc69700d21ad4359830307be44dc2f2814504cd1cc60f287070b26198c12c81ef0e62054c73a80790b1e4302398c1e50cc609640f784630d721b340b4804902621cc415781ab06b91cc62c787070c861e74161425983ca09640b6466383de1b2419d83528b1f1b2c8a943a9a94a08962f0802d07b107be04e8643053607bc6c48e451c7a05840ad8dc71bc607e490d84cb099236a47208e47280226d20f7c1ef044a0966033809d2dca051489b422583de054c0ad8dcd03ca07bc0a9825902b60c0c1128e7484b3019c383858d03c244da112c1e50e0e0a6c6698e2921e60ab40e08daf1c9a067490c899d0e961e4c85185f504b107be1d4822503de118c14d86870cc61cc444c858f115a36cc6f6921b1ba122b607082330fe21fbc3b587492ba6228e0e384cb027522663668161009204c40c78daf1bd239bc73981c70af240ec8dd46638d661ae4923866310ab05841a7473187520f8434b822500ca07bc181913710aa26840ed8f011c921cc40fc80d31b3d1cc672481f91bb6373c6ec8dc105a61cc242ac6b30d6a17ac03286b902c20d3c66a89ac875308940f7809d0d0e36046c98d7d038e034c6cc84cb02761dc43ec87f70466365c34b92f31b3908ce2249458844b07bc0f2809d0e0e1b2418283030c8601ac1128353075236046cc88550b26365c2bc8d990d6e1a6c8e3951d0466366a42acd9900d61ad435986b70d2e217c8e485e71b3a30dca8e8d9b0b9e13243cac5751a210ea636481ef044a0d4c0b083df0536198c0f2870703821b2436685930b1e15e41d48da11b7e06740fc8a0709de28b21d4c57901c20794383859300d61adc182864305361a6c89b91c703b654741d446639b7237cc90d8dd68b1f36dc6ea921b1be10ea60f283a901fa486c6b090f71b750ea66ec823389922552112c1e5013a1c1c35986b90c860d3cb728daf1cea4a1c1ef83dd1ce611147368579082a304a0f7c1e5013a1c1c35986b9056e07bc112834f2dca38a4137928707be39d454285791ce5089635c86b5056e0abc112809d060a0c0c321823307521a6c42f81db07be163a1d4c643060a027415b823300d60abc2318697226e076c1d4858f9b02362c6c1826f0f290ea60358707008e05841ee802f2ca20e3421d9208846701ac6c38de102c20f7c7198dc50d3607e426491c71c6907be35c86b5056e0abc11281e5013a118c38386b30d6e0a6c2f581ef0d2e08cc1d4826f1b0e38b4a00928709ce5a9c71943a98d2e07941d48d811b16365c6c981c7059e0384224964e87531a5c38386b30d6e01940238161280200bc94383e309ce3c041d48387115a17445548e8f0a32395c42a83f3159d08ce35986b50bd61ae41a78e8b1c5209bc54441ef8d661ad42f586b9056e0abc112809d0c8618bc34d81ef07c2198c2c741ef84661acc35a85eb0d921a1c6c38d811b1636746c9820b04de071c04084570ba6580454d8aeb048a11e40f78f248cc7118c38386b50d6e0c14032804702c20f84017846f072e44dc0518c51080d08ce16782d31cb5027644c80d904661b241a9833d06760cb433182af013a00dc231829b2c921cec39e876721761e2445191eb04aa02e413685cb0416) (q (ReplayFast.packedGroup 6 0x172c1e2845723d60f349018ed703be0d32901c7d5206e375476d81c7087e04dc06f92f51dc6076c89951eb805213148e58ed72c1a13340f18ef092ab0b4477982c91dc60cdc4aa4e4f9c9e172cae851cb83be053a727c0af23963b8c84c8e4f1db9472e1649178a3070cb422480dd23061cec85d91b706763b7a8dbc2750ba248828c1c0dd2c9601dcb248ee304ea3b7476f833b213145e6b0f8ee091473b5c07782d71baa3b6c196830f289e3bbc8bc83e107be1a5c7738ee91de60dfc451903925c145e63438dd51db63bb48aa969b1dd1455607088a304661fdc3b8514d81e6455a89ec44722630e041fb512b85ca19fa845cedd2d86580272dc5cf10f345cc77947a9838e0d2476b43378bc23ba406780c3018a0cdc74f80f101da3ca47768edb1dc61a3c164829d04f20bfc3d487f704663bba19bc20d044e178477485cb019e00dc13d806f10e61cec39e87431dd61e6c19b87890f4e3b8c164829d25c608d417f860f2d861a3c1c38eed083a101219bc0f71dda0cdc224844d1dd21784779433781e63b6c07b8eed019e030c3b387cf006e172c0408d9f1cb63ba419b8859098a005443c80b905a23bcc2ec85df21163b5c266813522033bc419688daa1170d240a78111211521e602e887910623b5c0e28ed906924b7272dc0f31db603dc77680371c26172c39d874521761fdc72d8edf0bc23bcc34494211ddd396e10682cf04da094a66ac0ef1d3e00dc07b8eed019e030c6cf80bd088e1124225844d1dd63ba47788ef309b6581466a85e1065a396c76f8251215f42bc037495581de3a7c0798edb01ee3bb406780c522023b7c4aa912b04c5255606780ef1d3e03dc77680f31db6440476f80c522623ba44aa8262a26303cc76d80ef1d3e071c040805d01ee3bb406780c3241a1334b2484c51de21cec3a288310fee0b4477991ad0e3a1a1c898856c92ab033c0778e9f01ee3bb40798edb22023b7c01681c71b3e0f6426289551dde592477885790e761d9c40e813b0a9e0cb43868418a257367c223844908963bac7748ef112aa5812880c081059e09b48f58879065a434e225844d1de2236c779499d85922672867c7cf1bd240147f88ee90b960f326c5c0db1b15431e174845b03ca01ec07c501b8896406a380d0030e0243062268eec8e030b342b890031dda1a3423487010cc142860f1871d0c5240feb60856e986f30dc7724f418fe21fb43b5933c9e53019407780cc9d2748444b149a1934239dc748c1591dc939be16582cf1dc644f477049a19cde3bb41ef8ee908ae2684745c2e71de539be0338e6e884f02c405d86a901e61124223844b089a3b8c7748eeb1de23bcc21396049cef0cf40b74e71a15e01da737c44b089a3bc4779807b238d396e1368ee506823b7a72ac38b25dd394e07686a91d3e09dc728c0371c25393e13d803710e539362268ef29c8f086c10982bd01de0b5c8e54e4184263b74710821b043e0f742e296c31c2a44cc1ef81d51dda3bbc10e821b1db615e456a85911c4b07741ae4e159dc23b7477182bd053a3852710c21f04363b8411380ef1dc60af414e83dd0b8a5b0c70ac27914b5268622a89a11de1384e06e806e9c0b204427c4dff81c61a3c2344dfb85c218a4a398405080e00b42879405053137e61a08ee49be3252c76e4de986763b926f1d0bf1db13786040940698a3314406f8edb1bab058c7724c518d160b4c22b85d304e6375442986610c1e03c403282e92bf2070c32f90cf07064bf46288eea9bab174c22b90d70f260f2400b93ba9b83038c169827112b136ee7738da1883a532a628cee31dc20b3c10785d304a61e643ec85d308ae31447788eef098e0f32669c0df039236c2628c68b059e078c6d08c511db607146698ed90a2a101a628c7c10fb2115c62849a1889226847764da18592083c2e8827304a61e643e087d903c6020434587a308ae091477680df1db631462c38c5099270d6477090db0f321f04330860f0c263bac3d2c51520850c0605685cf04e6436c3cc87c10602183c3098eeb1926410a32fc68b0b9e09cc16580610412003c00b8007041e3b8416f829905360d6417f8ed90f4a435c39f92e100de3ba474f865f1de211640e682448cbf01ac16f81e313424bf477680ed089a49b40e28eda86031a2c2e78273059646dc32f844d08b21c347768ef103c60c041078ee105be268474f8da104ae0cb41bc43018d16173c13982cb207e094c3c987a506c20c026d8c68b0b9e09cc1228da5810201fc7708da386b23b62122c2cb00c209143ac90a10412083c421829b1dc219841ac860f06aa4122649c273038602ec2a0845b19261aa476d81c503923692649c06b0d16173c13982cb25fa3b8486d879921761f0439d86610c1e3c1420e8ee7242a0f7c74f45418d16173c05d81c305963bb43d18ee900d60e346d1854125fa3b8486d87990fee1f048638661081a324a6d2cef10a2a3b626d1c38d0d164114205840d0c1e119c8db870190861fd22a0ceed0f463ba432682e90d421a2c16585411db207140e581cd1db63b5c77884db2c0a056410287011dde4a746758af48a83173c05d85151de20d6477090db0f321fdc3e084690a8219926c1c003001e460a213c5cb03ae01ac2f08edf059609cc6c1921d019a3bb40768e9f1b46109c7754da38106111c3a84da1a176362e39d964a884f) (ReplayFast.packedGroup 6 0x8c0ca8df91dbe033406793a10a123bcc32f8eeb0e023b6c07a914d1dc615040118195019a1c0476d86a90a123bcc8a68ee30d1a11349d080cf1bf23b7c0878ed900fe411c12247019d5a3ba432f8eeb0a123bcc0118195019a033c6fc9047207e1164226922325ce49b47788eed1dc6169430784db0e0259b4942847d2669411e2848ef31bf2173c76f503f821e3b640e28df91dbe142477985cf1bf23b7c030810f1db201fc3138023032a03340678759108602fc3bc8ead1dd2197c77585091de603ec015817709fa102c30789b50cc13ab62848ef32742008c0ca80cd019e37e476f810f1db2189c2e984571d59197e2848ef32742008c0ca80cd019e37e476f810f1db2189c229865f1dd2174c756cead1db60714afc4ead819e37544ac8e9e8cbf3ab438685091de6114c9d08023032a03340678df91dbe01840878ed902260444313802b1b3e40fc1ec85cb0dda1b1c2d289b526be19940e288531db61e4c8a682530cbe3b8a81fcead0e1a142477984530046065406680cf1bf23b7c030810f1db201fc0888627098a411c77881cd09fe02fc40685509d5b142477984530046065406680cf1bf23b7c030810f1db201fc088862701f63ab4774903f208e4d14778503f8a123bcc22983ef0046065406680cf1bf23b7c0878ed90226189c07d9353207e3bc2756c5091de637e476f85d32785142608781130222367c28493191d5a1b1a98cd319032a0d2c1bc4509a632044c088810f0056367c92b86810b96177477493c31dd64bd420593f50a121c2a9e1d3a10046065406680cf1bf23b7c0878ed90c4e113cafc81c51db637543918e9ea6a7018403f9344a633008c0ca80cd019e37e476f8061021e3b6403f81130222189c07d802b1b3e1c6438e86c71de207349a98eeb08a24c629d0cdf9271f4cf476f53538c4a4bd29a2c1cd263302fc3bc9318924f09d4493533d832a09cc13a8ee3262b3ca474f52f588161014293851aa5e7008c0ca92ef819e0332973c111021e116422b84531de23ba477590472c0949b60158023032a113420292851dd937e66fc926c8bc7176c2f186c6a0ff00ac01489810bc21894190907f07b149b601482608c4f189c163802924da098296fd3191dd549b66f486268fc31764a904627815e0b1c07d802b003a008c01481951dbe0b4c16582cf1de63b8c7708e6f1dda499c0668f291db63a7cabb83591db2189c14c945f226e3b7497386810cfe00dc1368ef10e3215dc3f084a108163bac88a952326311f862e580bd015e367c36385dd1dd221cc9db8eeb081a4e62313cedf059e3b841ac802b00460074abb82d31de600a40ca8d9f0c4e1f8477890a1093a538c26e8118a1431c7485084a10add1f8676f82cf1dc20b4c77986291dd6183c1ac8ed905963b8c0ca82c71e523a7c01192671db602f407d84ff26321ddc3be873f0fc20fe400496929cdf065473752518e3e491e35d862c8a933a7c2b992471dc62b142a4964900ee3b7413a93431dbd15262258ac50e761d1440e87f708d211943438689081a3bcc82284e909fa1c342a452479d3e15cc2258ac52c9648d688d8dfea037072480d522b8dea09742f35223889a115c776885f1dd14886138889ea4371f647738ac5218e3ba4224823306fe4704343868d0792131c77985cb235a3bc2863c579218e3bc42258dfea18f15e46ff844d1de601ac86391c6a40b06548f5c2db1e513d061689314887f10fc1e34e25889a389210ec195058e0b3410e4e25838e017c56285790d123d04234421d9e523b8a0cac21d1dda2b140ea8edb03be076c0f18ed71db24bd47788eef032a43da562c0dd01c238921a6c76b0f0646941b181f6843b0d3474f821d0ee22b148f54927944e3a7a10ec7d9069a3a7c10e8edf07be0f847778ee91dce1744a3c84c70996249c77851eb87be3ba2493c1e11dad0d3649380d90699249e777821d1dbe09d40f18ef100ee1cec3b381df03b63b5c76c84c925ea249a8aac5a50c52179a723c0df01b6389676d8dd51d3d2b160e181df03b6078c76b92f5285e3bc210ec1df0439228e81b874100ed087610e834d03ca059a1a6c1d51db5087610e8dd5067605a210ec0cb04c2587c10e8e25069a587c06582611c823ba40ef8ed704ce252c77784cb1baa3b6c77884e30aea2a0c55f91eb0b2245d423c8ef307c2391c5638ac52b8a17f470a434d869a3b5c513921a869b0d34451921a869b032c130826701864814065826104263b7413385cb03863ba41a682791dc63bbc2658e471dda11241e687d5206e04dc0ed92f49c8f032c34b94ec869b032c13080c324360d3413348a39c8e097419681331baa3b6c4518ee304f23b7402582410b3a3bbcb1283dd07c23ba4776868f22a9391e06180cb266e098c76e82791dc6391c183521b9d3e032c13d8edd1dca0cec4a551eb8c9a0cb406180cb04c2587c13382131dc23b7404082d123d60d3474f4de38ece378a72dc831000e502a180c06b019a4bf417182d91dc23b7c7718081041e396c06d8301278548662e696850799481612e8d9f0bc2178c779834d21223a7c9028ed703be4e82902c2131dba09ec10d8ee105a20204171802523d60332901c0dd204547ae0ea81e31db65b64778434d8436084c17185a9069a3ba41ee85c52d86391c1838e14869b086c7708ef305a2097417185a90052)))) (q (q (ReplayFast.packedGroup 6 0x3b5c2658eee8bc7178c77181351dd20b640bb8ed900c23b5c31380fb004606541ac8ee101024bbc0e784cd0fa515460bb8ed9005615422f1c0611dae073c09a8ee9099a189c07d8e470fa6020477081771b45154604080831dc23bac314818b08150f3e91b95f3079d05de09a8ee900c23b5c313807f0cca3b8c72381771de2115492041778cca008c2a8854100c205c4a9881351dd205dc2278eeb15be17aa0bbc5e31de61c743328ee30cbe008c0ca8e47019a018476b81cb00fe05c402f862701f600ac00e87530eea55dc0bb811909fa127496846658bc63bcc0308ed7039601fc09a8ee90c4e03ec011819505b64bcc06680f71dda112492091010e5915460b8802b003a008c33281351dd2018476b8d9f032a05c4a9885e31de63b8c32f87291de2133401180cd1c8e072c313807f00be199c3ad88250ea61dd407d802b0ea21c342a884fd09fe3bac314840a8ea3321431492de8e53008c066802b003a00a49da8aeb2aee538c850835c8ccf197c2f18ef302e204d4774802b003a008c0ca8455089e03347788eeb276a18a4332d57706b9197e74585e38a823b7c0308ed7039604d477486270ba6115c32f86651dc637e42f18e9e8ccb0b6432fc023032a4bbc09a8ee908ae150476f80611dae072c03f805f0c4e1d64853865f1dc609cc6fc93bb1cb63a7a32fc0611dae150476f81351dd2115c0e5862700fe017c3ad87d90eb2210c3a987750cbe174c07d802b032a0de438686650cce05dc343860f09fa518474f94ed1dda102c8948eea8cbf04d4774845700c23b5c0e5807f0c4e03ec19692f30e591506014830185c6095e6f48260841f1c7496841358a823a7c12b85cb00c23b5c3138023026a3b7c18080ad038e072c76d8ed906b2499c7708ee3041e09c47388252860304d476f85411d3e09d431382570b960c042a08e9f0bc6065432f8ee310be3bb45628de11dc20d6476c807f0ea1197e2a08e9f0602095c2e586271c8e09c46c187508bc70b6416f8ee31dc2391c1388de0826b04d4196802925f115060308ed71baa3b6c0e38301004606541ef807b1dda033456282e705b20b8c7798ee31b623b7a180c3011d3e008c0ca807b019a0b9c779834187be4302180c301026a0cb401481950682031413e82751dc6109e8998ede8683098432f4301860202c403b4301826a0cb418090d31dd90c0607d80bb00c23b5c39d8767026e13140368eef09923bc41808ee304fa0d04213816686831cec85d8023032a03341a082e31dbd0d0612b85cb0046065486d92fd1dc10c0601191c884af018476b80fb00560f6426283411dda0f7c74f8257017602c409b90b10bc5095e01583411dda0f7c74f83db1dce00e403083d9098a3b5c07d8023032a0c0477881cf026e095c81b80cf01b61d040668ee300ea0b5c32f430186823bb4011830123923b8a180c3411dda0f7c74f80611dae008c0ca8e4704fa095c0e38edb0d52471c180434180c23b5c31380230a820d040e381cb1db63b649338ee306b21ca4770413d80722b1409e84671dd610349d147299d3e2b14b25868f04fa1d0c3d3942b2c550d0601583d900c2150474f8ac5098a3b5c31380fb026e095c97f90371dd61d041a080770cbf09d476f454180560f6477784c500c23b5c31380fb1baa3b6c0e38e25026e3bcc3b892050fee431c771425780560f6426280611dae189c07d81370a821f4a122c3591dc104d609a90370e82197c74f82571dbe09147718e472c95178e1ed91111dcd0d0603080291b3e11342258ef31de2260483f83210f4a0e4c08c4245805206542f182d70489095e32f8e9f026a40dc3a0876f214e189c1a082571dc602c42f1465f826a1dc43fb8dd507be0f7476d8eed1dde486c77185e3240a393212bc62704ea095c037434184e2488412bc00704a104d60308ed7005606546cf8135015a02ec0e781c70396178c7788edb1db23b8c6ea8115022e3a7c1a08edf04e2197c1ec82570bba1aa4180c3011de5197e0308ed701f6131409c42578bc63b8c313802b032a367c1ec85cb0bba095c77987990d1a1fdc3e084690cca15c4609434185c60d0209ac0611dae03ec09a45e385b2018476b862701f6008c0ca80cd1e52033c0798e9f1db6071c09a872d0a8340dc001888c8683008c0ca80cd00c23b5c0148d9f039e071c0e58ef11db63b6490381150bc6098a122d2231de617841314113a67a42ca030c2451d1609140898ee305aa0b5c7708edf06821e4403085cb124e436a030c341048a044c77182d71dbe01840878ed90a8201fc31392e70ea6289c7728aa91d3d0d060878ed9048a044c77182d51dc20b5c76f820f0a82189c07d802b21ba1dd414381770c1e184c27e840b1dd5044e0898111005600a46cf865f1dbe0d0477485e307b2053413243418cbe3b7c7238a271d3e115c13e8ee5021e3b642a0807f0c4e00a41a082650b961ca232fc2730cbd3ab616f8ee09bf31e8c6288eec8e03457486c465f9c8e189c00e80290cbe113422b92e71dda3ba42e583db07be3b9c74f868b242a422c3a187a710460bfc89786068cbf01847238541048a043c76c807f0c4e1d6485380c505be3b841078a2727763a7c2848ee88a830914062810f1db2189c01180ad017607340e28ef11db6471c6ea926705c63bcc74f8ee31dbe09c428489591dd114260ca8300848b) (q (ReplayFast.packedGroup 6 0x3b9c84c8213068e39521c8c73b066f087474f82750603009c067839084d3087474f8ee31b160ba41808ee909b63bc4777821d1d3e3b8c1348edf0c4a1fc419b8eed089615cc6ff4337903a0ba41808ee909b63bc47778ee304d23b7c10e8e9f04e2131401380c501ea3b6c0e485751dca0cf420c870d079e153a180cee304d23b7c165821d1d3e09c417484c506021cec3e790bb0ba2094c00b83ca8603087474f8ee3060209a61748027018a367c0a482691dd2135c26f93ac84d30ba40a48ee3004e033c062821d1d3e09a439d963b1be109a617481491dc6131401380cf018a087474f87cf1dca05644a580f913123b74775963b04d2172c1e6947908ae3b9c7798da1066e18a477042e980c206540a78027043a0ba43548e7685d301840ca814f004e08741748ee301e639da213c4f109e63162174c21d08b6009c1748e9101f10c0676f82711c8e01da039c0391c25009e03980271dd201ac18040739de6009c7748073084e1e3476f821d1d3e09c42844073804e3ba403584270f1a3b7c10e8e9f04e2391c0ca92fd1dc201cc77687231de60f6c773803900de1cec85d85cf21b501ce0398ef1004e3ba4035844d238e3bca391c0731de2009c774806b238d01ce0138ee900d6065422c8878804f01840ca87230176009c03984c51342053a391c78d1dbe174410e8e9f084e09c41658e470e4501ce0138067032a0334213878d1dbe0b2c10e8e9f04e2391c4ac8ef305c2174477090db0f3242ec3ec873b0796002491040278f523bb41e284270f1a3b7c165821d1d3e09c472381951dae009c2e580731de61c8c22a8ef120ea161c38e91c70ada4feca0c4073843a3a7c213878d1dbe0b2c1388e4712b1009e213878d1dbe0b2c10e8e9f04e2391c02e80271de6174c22b88f900e5009e76b87a91dda109c3c68edf0596087474f82711c8e0ba40ca85d110fa3bac83a80270f223b82013d65328e618a4013917f08091ea6213878d1dbe0b2c10e8e9f04e2391c22496388a17142c0c6478d85c601a40ca80cc853b0b2414e4427884e3b8a3b7d61f21320b0a3acc26d041600dc70982350f1a1d0a213c4270b961d6421381950b9e17447798ee90aa30b6caef4427843a3a7c21380691dbe09d445c84270ede15423d1c037215d1dbe37a806b00d251fc033834f0bd23ba410e8e9f23063ad47764551884e01ac03485e90192065446d837927260c3a213c21d1d3e06542a88275084d154610e8e9f032a1dbc76f9139019a3b842a887919ce2436a3b7c19522651d663328ede8ea342441314391843a35821a0c04b220d087603d821d1de60194180c19522e508760328061043a172c2e785cd1dbe3ba49a38ee107be3bb4562844d0d120c0476e804b042600bc1be8385071a3b9c70d8eea860308742e68ee90b9e3b7c2e58301018a38841314301843a172c2e68ee907be3bb4344844d158a173c76f93471dc20b446ea8edb032a3bbc2bc84690fea1e9c8998ee304f20a7614e82fe843b087477683011dd20d0476f80f100ca06546288ee305b203321a0c34111f20c047748457043a3bb41f08ee706fe0f243ec80f100c6375476d8195268e3b8416883910f521d6c72391331dc50e469a38ee12912521477182bd1dba09e414e8a5c86830c04326806500c217a41a0804b042600bc2d385e50dea426a1a0c64d060217a410e8eed07c203c403281952b8a266410e8eed07c25b0c07881952266385210eceef068223e41808ee90d122b1422b80631baa3b6c11987f10fee435c1e483cd070613142658eeb1dae1d4410e875a86830c0477487a31dc603bc3268195226617a2180c06500c20c043ac8ee304e609e476f8edd0096084c017838507225892180c3411dbe3904180434186823bc422c8dd51db6065466987531dc50d0610e8dd51db606541a080bb038a3b644da8c9286831d647718e47068236c23acc1950ea70b6479447298892071c265872900225b4a3a8cedb032a07240e28ef11db23a4c28a85688e53071c265843e8ccf11248c246659bd25222134c73b0f36031499b8edd067609a47f88209133a3b8232fc037019e5a4c0378edb04ee03cc771462780c2065426284cb1dae0d240a7462584e2391c8ae45e38b3e171a2a8ce4705b23b8a12bc2d704ad15060e48f74879f065403584591de6114477580b107b63b9c01c806f0e764a14782860f0c52462c770417785b6452209ac7830e7e5a4a030cd9f005604d477481771db2045408b806108ae115422784491de63bc47758eed0a2a102c20186250d8e1c5c236917a80c30f3c0308eda879f04d477485411dbe008c1e78ef30bc63bc4ac78ee30aa2375474f85d124d115461e78ef30a823b7c2f18ef10046018476d8dd52b1e3a7c1388ee280c319941e78ef30aa24bcc32f80611dae189c07d908e879f178c778866525e6197c0bb8ed9026a3ba40308ed7004606541e78ee322b23bb43338edb241a4c52333c6650bc63bc401183cf26423b8a1e7c1351dd2150476f85d30bc63bc433292f30cbe018476b8627004609cc1e781c71db6375490e8e9f1b823bb2332c65f0a823b7c09a8ee90cca0b9c77985d305b20b7c7718ee104e61e8c86d8eed0f321f6499689ad1dd6404c77346659d1605dc76c85e31de2145477584fd0cbe150476f81351dd2174c99886131d59197e09a8ee900c2) (ReplayFast.packedGroup 6 0x1bcc24884e09bc7378c5fd4df1a56236849304de997f2378e3018a749bc342245fe4dd5a96614626e0c4791b8214bc4fd4dc18b2608044fd4dbb88f244326d8c36313b92c365868369015627726b7c11d096535b66b68d6f0cb235d26b6c6510ca635b26bccd731af6193c6bc45618ac222626d2c59f1b470edc9f74d9f8c6618b4170868292bb25743514d8b8a6212ea6c1c0c50fc21a0a6b0d23128d5351617182668ea30d3c1718750894f0fcc25386149a6b18ec80645e38c72178a312c149212a18947b6943a864f1fec19388609a6700fc1d09627011534b612486c12bd13356278940e99a714cc0e044eb8dde13ac38f4c93847a0904321910a98a345b48d84c13a0da0d4a4b3c967238e304c0de818328e211ec2c94967982606f4035806718261c740f181830ade259c9fd94190e3a46b49579256986f11249064c2d838e07ca609c5290a5e51c234ac6950e152d963618321063e4dc49f74aeb876e595a456c8ad26f2053498d411388a6044a56fc4450a4e102c21e4341855a0d02562c0ed27052aa627a880710161f3c3c183c7017602c40f94a2788aa15d426383c72d2213d24dac7d10e7a0f1c0588070935b09ec2db807527d20e9209ac13512d126868d290ad2329267607f875e933311449864959837a013c0dd41bf80aa01440df4955a43e2622493c05d04e20b2c86248b985225ad44368efa911b04240c6487d809e540a43cc10903a20632421c0e71053013c05147f58a7a20a23e0c63327660b0a3d4cd0b1abd1e6631d8fe08f1b0ffc8eb47898b5a0922396d04322aa4e5a391d2630b891c0631e829105851aa675c8ec704f63df2332cf7b04ea3af232fc6691055189e33680cc8c4b0154025816a8bbf0f549e3454f8a56164a2a4c2050b21142632186a28a0f108c20345058a7634b226fcd090a7e34ca26bcd352bfe35121e7cd510a7a35c21c8d31308150d1e79a862e867f0fcc352850486730fccada965a866f2fc42fb8bf886031aec35e905285d31d8409042d382fe0d7415881b8859f18e414b937123b109a6081918e84af180455f425589de3cba128d5931a9d093e31e82910c6509261ff91da848f19245b2424591124b2211ac2e7264508760748051014a403486f421b8212409a0cacf3703263bd209ec2db0d2e0c3209dc0e123cd044e1c0930880c310f432490430a4e1112013c195065a04ec76f82471dae0184013811321323b744aa917882270654196813b1dbe087474f813d00c202f401380cf1dc603e416682c902263bcc7708ee91fe2393c2e585df1dd6483c9e28dba832b091c76b821d1d3e018401380cf032a3b8c1648ee12c960d646f1873a832b04ec76f8061048e3b5c01381951dc2255476e821304ad065609d8edf048a091c76b821d1d3e009c067821b06b23b6488c8031006e3b74156823a82773b9410e8e9f004e033c1248edd222a1cf43c4806105963b8c0ca83090536082c1228037046a0b4c77996c3027610641a987190df904ee1238ed7043a3a7c01380cf04923b7488a873b21761d9c03080bd0172367c196833f067204ec12a91b7071613142e583d91dd1065610e8e9f027a3b6c01380cf04923b7488a87450fee01841678ee105a63bcc0608e6f1dda0b2c77180bd032a367c34383050a0e21d42348ef10ae2236c38e94710ada0ce49b5424980c20b2c77182cf1dc20b4c7798027048a091c76b821d1d3e033c0628195055a08541ac830905323b643358379065a445c03b4245804e0314122938e827b018401380f31dc60b2477082cd1de60b2c76f80bd02263ba409e873b219e189c777413d804e03cc771806105963b7c7298c36822701841648ee1059a3bcc1658edf1bd24012030c02700c2044c09e90d30d5104f61238ed7043a41d2089c0610176091c76b8027019e031410e8e9f065a37a40898ede80c3018476f813d048b37a410e8e9f2136093a09ec13d06021cec3cd82471dae072c76c80611dbe36941a38ee306b23b8461b820d133904f60308edf1b4a091c76b8027019e087474f805d218a001401b872d1dba0cb41244061843a3a7c0308edd0416009c0678269066e1cec85d82510f360e44771899d1dc2094c1238ed71b4a0d649f381cb1db101861c88ee304d2091c76b8027043a3a7c6d282e90396073c0e38ed91de23b6c35483010e761d1485d87f700c23ba46e08ef311b60cb4851824480c3009c1238ed7038e3b6c35481cf1de2072c76c82690182087474f80611b3e481c1e78ee70d1e04f21e7c059070a00bc104903504a613642e5918c85d309a41748026872309a46d28347848e3b5c01380f31db6071c174c0cf043a3a7c02e870084d3009c062933c849f09ec76e42498426009c0628260848f0ba40a4826905d2091c76f86650de60e42123c02704d203cc76d82e9079e3ba426d8ef1039203dc776844b1dde15e410e8e9f28ce0d1c067805d04920f5456b8c2d11f2091c4184249804e09a40798edb01ee3bb417483cf1dd23bbc2bc84db28ce3bc41a384c5019e087474f805d0b96152477585410492093c54243cf868e1f3c013826901ee3bb417484c5089217441e64391868e1f3c013826905d213140628d9f0cca42642e58edd275a43c426b82091dd233541e6434785d2009c10e8e9f04d20e4476f86650de61cec06780c100c2367c32f91111dba))) (q (q (ReplayFast.packedGroup 6 0x197c4ed85fb1349421e4de836d112216b42cf85a520f652bc89b904720ff0144120507b93b617e44d250758bfe2692837d37b0e02178c074969887631b24127829107621bac18e836d2a4a3fe494049eda98e0d7c4f64fe999d6356c69584ed1a013d464bc95231fd13cee31e85ad051e18ba451c8a3026d3ce67a88f3b038a3ce27a8c1cb038e3d4282ac06f17fa00d401350478522458281fc18b0942046281cc07f2239401626488fc9fff036c13e911324292b165f28543177d294e7fa8fff148928f69d58bf8936728f44db85f3136528f62fa860114791bfe02683c28c6b1264272462182e218d429186ff0d6a188438546ff82e22b1416f82e70c6a242c171816303aa18bc31b86ff15d2294c8028555272140167be92b28dff1bfc80f93890d7e4aca31ac63501da07541034ac581da075403280cc8c431b04310851e8c6b05c4562806501da18d480286b50c424f42802c17100ca03b45628529046a34b4802862ea04f55dc959500d9eda54ca5b7cb6f16ea17c45b646358a52147c36082350c69401631e873302ba56ba7f6c4cb13113fae81c88fc9fd300d406c806e9af3020416490d89adb35b46bc4fe39ca644ec4c44f1f8c8e3c7c69b93709fc30a444854f7d8d7e1b0c2f34f7b8db214f43894f758cd254627b4c3b717e126e64dc8a389e5f0d4c0b44f1f9e3e1702793c02b004204c2778c14d0231008e00d802300ca3bc278fd26304721722783cd372b513bbe77787829c0b38143b84efb9352180c4fe4ef3a08a4c1c2734eed9eda3bb2778c13102d53bbe3b588fc9ddb1bdc85e4eeb89224af2774c11928a53b9e36183212b5127b61b389ec9dcb48b415e4ee38d7e139a770c3db27f53b7e64c835f17d53b7633591809db704448e54ed59fd23fac78f8ed5082221ba267c48d0a86133a612c6d70da2309276cc39f0dc6310a76bc35f0499351e6858d469d8f0494096802e937705044dd4997838a265a6f8c5251be13af607a82349cdf34d47374eb9838a3da275ac03902691ca60708728846703841194ead8db65262753c0812cd13a7e06d964a92bf03ac4af40198b620062729c44f1d4d1526207913c88f711ec2a44ac580ca2b12726c4492381384e2f0912a9bc703dc09e4dc18e3a591a6d8c5a52cd930fe068963297fb00cc7f14bfb898e30fa4bcc19112f1239e31b88e68dbf1be436f4bf98a4a4982421c1b1108521e60d2887897e318e48ec4be980fa58ba5efc0eb27c92f4e0329598978b3aa4aa34bb58a66541a5d1c0db24491b7e36886de863f0c7ca4e4b958c5a263c3194b8181ce48b2586c0e72881277628a956c939b0154843499781a65afa47ec1cb2c85087615b821c8da714b42c9457d853e59122bdc03704f6384a285c1db25f913ae0ee8109035a142a268c51508150cde17086292499093619b8bfb132e2fe4126863f1e4d09364cb8bf9049a0cdc5fd88fd2a8e54ea126cdc117be2ff472684d1066e2fec5ca8dc117be093427884f3178a2ed483b8db0849b2ff41268dc117be15f419b90eb17f509361268be9066e3c1c5fd448f99260b12126cb951b822f7c0f689dd049a55845da424d891e2f144cb8bf9172a37045ef81ed13ba0cdc5fd84a5049a14ec49a8bd283df15ec280845b07de07ba247c99717f2123c4e68ba317e21b4c438882f1b822f7c5ca81ed13ba41dc5da8b0d0ff618fc47e8de109d614e42b2855f0af62f4c22d90f9254e44141cc8f2907d913ae37790770e3e1394339814723ca13ac89b8862891f27345d18bf10da621a47fe8dc117be2e540f689dd20ee2ed458687fb132e2fe45fe8e4d1bc254745c0957b091d378624186c1282a12b25d1cdc117be2e540f689dd20ee2ed458687fb139a265c5fc88fd2b2249543798e4d07320f54256848309c12c364e6899717f20cdc5fd88fd10d61b4c5f895911bc127365ca8dc117be07b44ee833717f613c427989cc8da70cdc5fd86d30df5265e6f183379f96394c8ba8bf117fa265c6e08bdf0a7e0cdc5868bf90cfa194c7f64b0d9b822f7c29f917517e21b644fd8b0d132e5734321947b20de2e8c8fa8bd30ff620545da904f1fde103c9eb4e938a5256ca748d2ab05653a2e32191f49cdf5adc0554e5b8f7a0cc24cbc9971ca741b45e249979b822f7c2768bb5172a1bf435e82b31b6123fe299907a91f7098c9a185a30b85218e31f89968e434154a0744d18a7e14f45e2848f97a622ac4fd431785ca252a126cbb5178a121436a8dc117be13cc47d88ff172a1bec4c1886b10d221c40f687fb0f72200c41796c9209e1344267848f0af6010c1bf811f0eba1f3c3b387210cce218c12683170661393e24286d509e61bec4c1886b10d221c43fd8803105e5b2482784d1091e15ec02181c7023e03843b0917081f301ec04980f89c9b14e419b4de987da46341f543379b820cdc5ef8bfd1bd21bf4a7e8bfa9bd3370419b84c50ace1af42628dc1172a0d8caf889dc94eb147c0ee856c866f2f1419b906d17f637a46e08bdf09e62ed48368bfb14ea39342fd8bf09c9b41b45fd95b10c022fa2723c12d077a12fa6f4d4bb17f90cde5e28de917d241b45fd95cb066d39062ce93c72a9617926f4cbf90bfe29d26e0cde917f637048ba8bf09b8337045fc85f914e93896b1891bf097938861d584ba9bd337046f44e158de60f548924df987aa) (ReplayFast.packedGroup 6 0x6c876516d803649728b0c01b2b1d457600d9500a2b3006ca9741ff803607fa093c01b024d454e00d933ea293006c9c04475803611d27b6c01b1ed944f600d9284a277006cabb4bb580362ed289cc01b26e144de00d9382a267006c89c512f80364c82892c01b25f9448600d9266a163006c89b5033803648ca801c01b24b53fde00d923c9fe7006c90e4fe78036471a7d6c01b23913e4e00d9032819b006c0664f918036400a017c01b005d3e2e00d8ff29f0f006c7fb4f6385223aba7b0c66b12660a4436186bb23ae0d744ee871e9e93190c5e24f3d881e415a79bc63717893c8e48189328e4314ec39049538036254a77ad0211a6a006241dc83b0a393b3e00d866b0c821acc35a809d0e3e239c34f81e305be4482765c649013e0b0a757d1d711e6239a754c8bd13061a6a5a1c01b0c6e19ac34d88bd239249424c1c01b0de2472438f495188c23f3a49fc0292bb924ee00d95e9031649e41ff863706b2314431891c708ee0244a1249378d8a278a498c93106b257a2498c63b07fe092431885a5235924b693c86c10a4e0ffc12483590a39245648186c6920f08249784903803645b247bc675105523ce2d58402917b18dc47945558aaa16322afc55f09c922a619d961e913b006c9f8802f1fe60ebe1d78d8a91130dfc1d045819ec23e2c2bb8f8684d709ac6c44245a55e02aa064c63d0c5d031e29192ae81831964a56406b8a4a4a52034c449078d019e27e840280cb13f40ba40258c8e47d2011c44f24d1006e1228f63018e006c122802306a222f200dc01b115217ec47b401b818e1bd49e4806900ca03240608067061e009400d82411d6e47ea033c06b00ca3aa47918066818f031c2c0824512060be47b145ed8c8e2d5a033c88900d6019c2f693db09c5031e2c091fb018e227401180c9018201ac0348067061e0d4c8ba89072796092c79e84cb1f21241e03480651d9609d47c940c79e9241b406348ef815a01c2475d0b111f92246279935929811606011806b00ca0d4c37e83eb08f222220b2c4ef0e69031e1a9802382ca031c122802327bd031e06380c100ce0194892816d0256081a0b2c06500ce05b4100889080471c0c454890702ca2544252802282cb16040b2857111de0dbc2f64165915205942c088eb11df13cc035806709c6449429c811b24c916060f2806700ca05b20b2c4f300ce0194a07848510d61fec257811b27e61214279940f10d61fec257904f0086046c438882f098a15c445480c70182019c03289150b0223bc8a0873d21560594103818f23c2047c07e80ff1dea069c79b4915922a260a491c1c903e523be035806700ca3abc2668ece8047019c032816d0402008a454c35f048b0914454912f126d0916122893b11de1bf2122c8a9126e091449f8ea9168522a6454893b048a3f2c49f49218c9a4e42454c5f71262091449f86ed00d601a42fe93c71259091612288a90e1a17b4386806b00ce4c449fd93db226623ba454c245115244ec49148a9915209147d6893b0da21bec43587fb00d601942fe83e9125a0e641dd904f12413eb6343870d019201ac034917512621a0c3298fe70ba23eb2454c2452276248c4548890a27701ac03393fb226641b449d5133a83217dc49848a9a582131438680c70ade44cc49d824522ea24c42fc88a8a26713bc9cd8920848b24dc3869133124644bc1225133926e1c3426285ed225f11e49f14b0f80ae51b24e1c63d24f64a02441c9c311062c224e3c9c706ce2c3a48ac6d50dae2452894c6c30d7e1b142f592431e9944960329432a23b0fbc7f75119876e55a288bc6fd0d76171288ac5330985444e3668b55096e27325a8c5a30426170a5a2d62916a213bc5a24f218822215a77bcef71e413c26382869a9def3c240ce81911ded2b16ac38ac517994406291852b094510fe5b08c6880235b4c008843e9dff01f40418efea1eb1bdc27393fb0d8a433a83dd07b212d331e5558ccd0bfe331a179c2f305f22dd2612c6d5184943ae223841108ca43d404650dd8c864512869c52b0985433ea5495349f73132c2648fb895e7193c57950c78956289a862cec7097d43062468c5a874b12ac02183a4a17b1b1c859c4a1216529068a5849b148142ce24f802e956f13cc55b507ba0f6084c857c04b04821674b124ee98d823ba2856c6891fd141ee83d9096a14f2f1c4c28c00a14331941af8bb6a0f7426c032807b00960f74850823500ca012c109909b20f60eb47b693712c9a430c8438168a14713bc2798abea143084ca32824085ef2bd452f82f71541288e64c8a231955422e226868d08d1421e08692e9048141ee0259152861b03cc18650758b26075c2c5506f8b1a3af42c5495fa8d6432c2e34437886e48b21d8c9bd11220a441d8895f0d861aec2cf85a525023ddc83d94af23ae19ac38f905b226e521c9bd495f876226f4148893311ce19d484343b1937a0a44a7c83b113961b744af89330c9a1c4444087bd21163ddc189906f0cbe276c59e89a4a0df26f4148908b1eee0c8c192895f049e18f444894af20ea276483792cf0b81422e4de895f1266422c1d88378a11719dc3369087a0f652ba4afc3b1137a0a4431e86c30b4a3ddc83d8379295e0b9c1818631208e257c34f43b1937a22441b6836b07624dec38080e901990ec64de908707623cc4845908fa95e180c4d2508b937a)) (q (ReplayFast.packedGroup 6 0x48f49584635a16614820a2c1451dd22b3c90f86350e5640ba4d8c9b3159e28c44d8463586de051451e8ee90bb634742fd863529fa346a31ad135028a3ba468e85fb0bb628f437c86f7029241dc31a960b297544d60a28ee9159e40be68e8a318bf628c268ec1451dd234745674ee9828a17cc3008d65953635261af8a729a63190c85886a28c6b14e429e8635159a2b062fd8d38937726ec2ed853f158126ee792853f13752b965728f2515ba415a572c6f90bb6415c55ec4f3157a582a561cac315bb17cc3008f2515ab13cc55a4acf992a17ec54c4abd8bf62aca51eca3d1579176e2ed8ad4958717cc3008f25147a499c56749b38df217cc30089b306ce29ca560cac10bf6346a55ecae50bf6359251ec5f30c022bb24ddc6f90be62b0a2edc5fb1a91158624c85608bb3030c2b545d7818615b21dcd65f15790d2655f86011a1d05161dc921f241a05140f1927b205e078c37a89bb0d42498c2ed8bc50bca1c2496441458772487c906814525fa175c12e85d907520d2419d8a3d07c607541d58ec702d1175e97e921f0772051433885d7250a0faca46947f230a01ec0a081251dd203322ebd21f077205142eb836d147b4bf490f83b9028a498433486710d9a1bd4066807b063a2b7451e83ed0d8e3fe41de8d311f1539de73b81669a6334c41ae4145a53244d4061814503aa4e1c37a92cf067605b40b483df00f204948c285e4a59f179c2f486c10b52169c1ed90c4a26b4a6455686a1226a26ee94c8aad0d421b3437a85e722423ca436085a90b4e0fb472389bb1d8e059a94cc6f504be0b642f392652591498e12f92629a630a344de49af935e18045124acb959634c2942c079077a0fa289ac5db1e520faa2edc25d04be0f4c2ed8ec7216244d47949285047a0ef402d51d1877a47441f652858d9a3e2c89151d1809212fa551caa308b611e412b8d0d20ae09421dcc3b9243e2dcc0f191d124f719bc3389262a3a30ee40f191d1243e2dcc35082d906de498e2b6856f019a081492051d1a43e0ee45b9902f88f24b3a556c47d01990ee690f8b7327262ab497e83b906da53e4693864d24f61a821dcd21f25fa0ee4672c6370cd21a6a1dcd2fd243e1cac1dc825f19c9341e94c887e99cb0db456e4abd957a341a5dec35f17792b7605580f983fe033485880f8957b180455e4aada4c2095a1dcd21f24c24bf49c986f5283e4eac1dc91d1155a1934a7c921f16e6095c6934aada83e179c360945124c50ee690f92f300f62dcc12b8aa3077217a41f3864d07321bec693886b15921fec82784a39576180467b43b9a43e4bcc03d86f5283e2dcc1e992850bae2ab4320917f01e603a456f844107721c1c89184a3205e3dc2556c3d3243e1bd4a0f92f300f60db418e8b7319ca193412b8aa3243e34842ee84a3290e3adc37d8d2710d62b2456e8abb155a2b943fd9606a50b487c37a941f06da1a84672d0b1250a26f212bc25725fe1804082c10519c94bfe55784f115614bf690f92f988fa4bca12bd33909de13cc12b526188f211ecb558f2b24c12dce1ea81491d8242148a593fb093a1264ad2948d0ad609740eb8a4100f22dcc1f4812921954bce1b5836d01994bc61a7836b23c9348638286a295471b446904a7b94f60d7c55152ef9526180463752e79546180464e4d218daa2b26690860115914b7e7d6869aa5a31c242c1869aa59316a496452cf86de42a2964c6c10b4e3b1c25e5295857e41fc1605287813a42d2942c36d216202aa774c1db1dd149ee85889bca4db1c242c949d18c8211cc4e8926992ba1b4a933c6d10a7a415a932c7090d39498e9d58518a4c319c4066525d8a5e400c943525b83c60332928c3d50dee05248a5908527f61264a3885e4944717f45114e4f8a7e393a90fd21f0bfa48ce37c8a23a466288a921c205046943d60a690f49d8305248a583d50d824214a46855b04be03347c8807b2b8d253e7608f91129d490629185930b1a155c7c8523d87563b1a91bd2d108f5487e90f8edea4670d7c96a49538a5e254c7608f90a44b0974a4652238cf6033290fc6030df2487696a921b86be2a62907c36306ce2e42340c6f50d02179a906c3d52cc5481e64a8a3186c628c2902c7090975126e24d91828da711cc36951fb813e14d40de51e78cee03328ecc48d23e1475e160903520fd091674586cd0a660912760c55d1d811c862788720a39319ac34d494f929e03328e3c48d13e941be837871e9f831bb48c286c69e2f0e0caf24f159f823c5c208840f1e293c5e7df84151e2d3f0678c8fcf08263f028dbc0e9061d46c60ed958092a714bc4a95113815626f200dc01b2225263e00d898ea31f006ca5050f5803643d285ec01b217942ce00d90b29dd3006c774506f803641ba867c01b219d431600d90c49483006c52049cd80362732763c01b1d8d3c7e00d8f1ea01b006c8064eed80363bb24ddc01b1375409e00d9026972b006c5ca4f0780363c1a773c01b1dcd189600d86249d7b006c75e450b8036142a4aec01b12b9314600d8c50859f006c167472380361c8a5b2c01b16c9462e00d931ea30b006ca2951838036579a456c01b1159189e00d86269cab006c72a518180364b3a0bbc01b02ed40c600d9030846b006c11a51238036448a8bcc01b24c545ce00d94e2a2e3006cac84a0580362812459c01b1165219e00d8866a1db) (ReplayFast.packedGroup 6 0xd9c51d83cf1a7e05849ea43cf9ae20f3c9374985859e2614661d07b00c2045c57b86030bf635446b894b929fa348a57bc11700c22b5e56a835f153d26160308117059e33bc1ee8145075a0efc1cc8aeb28fa1b2c56b898519864524aa4917895af0514030811728fa2adc57b4ad594e617dc53b42cf80c2045c0a282cf156e0eec6898ad5271600b46644ad58776557c384920c956f33e455b85f715aa2b5a55bcab715b133e630185fb1aa213cc67c4a9f9a1a2a7a6c1c6471e0d35ae1dd8d138b8a172436092048617032c061830a9a1b17dc54d49858c0617ec6b88cf9130a348a167c1451a26018408b8bf1076e343431c859f1ad60b3c8cb862e9ad75ad49184d139a1a018408b81451a26180c2fd8d511ae22fcc36883670df628ec43480ab1ffa34dc11c8cc922b243a46914d1380c2045c57b4d0d828a018408b947d16ca2bde57b8d2715de19442fb8ae699df0514a3e85c90c8e444a664c02b0042425432381188dbf1b7c1314cc38c0617ec6b58cc919f235c46a895a71a7d2d9630185fb2bee2fca57bcaed0bee2bda286c0c50901045e030814516ca045c1dd8ce707d9045e0a28cc3077e0eb47b6859d0dea1b2c28683dd18ba4f1ca3e966f04ba00bc8918117209133ae675860319bf428c97f450d828a330c03081eb0b3a33bc68685bf19be1434b5a8f068a1b05142ce86f519de179c66f8cc300c20efc1d68f6d1a1a16fc36593c70bba07ac82e84030a1a1c2a66fc14500c233bc37a859d19bd343637a859d0bce51f4b234cef828a330c1df83ad1eda07ac2ce86f50d96097412f802f217a2d547b881ff0a6e467cb3789bc998701840a28cc319cf16742e28bf10dea41ec66fd6470bcd330e1f68b65828a167437a80610d962d943238d370b820f840f58f072d963b9c2409465278e03d46c1810d1ee12d960a2859d00c207ac5b287090c721204062957301ea03ac340946507b6171485c8b73838226f25b2c59d0dea4ff42e096cb077e562c9e34061998605140308b651e3e2dcc31f802b07b2451423c83e30c7e34c488690751e5651f4b6682ad2369330e0308b6508f234c40f1926096e711e431f8cc322192d960a2863f00c23ebc23c9105228a2d94183906301de337c642859f1b462dcc6f44cdf88f218fc9bf86f52b820efc1d6923104762d449e392e907aa44042c94cc38d96167c5c64cbb83c615aa456c4f309de32ea1a3d347068d046689c91790b8101864568119028a018431f8cc317e20efc436905d047641340c193b0998722b408c814516ca18fc0558f1f06da05fc1b5945f155a1a8a5e5ca9706be29ba5b9c6f70d96167c5c68f070d8e59ac82e4aaf8bf6330a456c145023218fc45685c30d822d948a84a0184c63cd4a7a48ad8c7e1724a6b91388233051431f811902cb0eec9064119940204640b2834f869e2abc2788ab0869f13cc2778d110bf62afa0b2ca01028a1b2c37b814902ca0d3c1df83ad0b7a45245e58f1f1a6e127445681e329b10d3e0a280611402059431f8b6502921b2c2e08bf10d8216848158405069e3c7c673810924ae078c8b190b124c90d3e37b8d612a9e2dca0b2c63f19be172208cc14500c228045b286cb137a3c7c0a08cef073204641a78de10b7a343481f96b51daa120c08b816528be19346894ed5805600748064de1828a28044de947d24ae4bcc23e83050d411b7e16b82be869f050431f86cb0dee1274a8e84e707b62e342cf85bd069e0b1416181e3060a44ca1a7d22d01d24e1208cccef073205144de8f1f028201845008b650c7e44d41a786df0d7a12cc08d811902d206145c0835921620b02686c11b0dbe12ce37d886b0ff612cc4f74cef828a26f478f8141005628040308b650c7e17045f886c120be33bc686811924ae076c8588d13ac3a4bca686c161271533be0a2863f1e3e05042e0905f0d822d94673816125f20fb2673d51d028204645b981dd00f64824858850b05812ef687c84b3209e046c81f8bbd18d52f2e67383ad077e1b2c0a48bcb246235842de910722924bcc1b5807b1a26059a673c63f0d961704ade86c10d7616849188d6117a62dcc1ec92f907cd337e0a48bcb8c7e170ca3e8ee122192dce0a4951d07da22940b34ab199ce17ec5584aaf99ae17ec5574b61ad9e033255dcb61157528060a2859d16e618fc9bf86f52b82317450081ff179644e478381e9272e02aa5e5c1231ee12dce37a867104be179a500c1452b622dcc500842717362f2a62ec3dd20f64f1a5e5c1452b6227ba5ddccef09e2337a5cdc4f306c62852213c42718da13bc62e4a01828a18fc9bf806116ca1bd4365859d077e26f469b90bd276256c45b98567053657041d6912309060594326946507b60f745cd86a114020adc1af8ac51da92e6e844886b0ff637844f74a15942a281a0b2c399173628041af8bbb02ca2f2a5cdd0891a1a21ac94b8b60940328041b38b9aa4bf18fc88640619b461aec36083b717e211bc57581eb0d960fb41f1954f00c20adc92b86a0a47b1844160520daa52170436085a32189417e361905e842f1b0c10b505f8d760d3a10bc2170b85355629d8d54869f417c1a75135a56a2d445b4511588ee033282fcb5124bd344e0ea8d12a05f3af40b34ee98a561b340958201222a164ca02900103813aa61af953c9a3b18dc3358ea89463417c5c649b3a53a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7c12b83d51a7d007e343864308f2018437c8353087e137c932847d08f2190c14d8687003e324c12082b1005a0c8c1e18f77019a3edc7698fc3058e3ffa00fc01f037e0f3c94a91df231d10fe14d8061057e587c2f48fa307aa0f6c1ef8cdf099d09660308c2510061bec2db886b06be20544c2843f04b1200e69394c48dff13cc2788cd88c6b2eec2798d1889bf0f7c83d85e8896716dcafd413f910604fc061847d1a610d2603082570de60f5457b4187831218d209fc883027e2c640c3834908f20ee62ae8f2a869334344414187827e220c3218bc51361061685882ad1eed04fe0308add184a220c3218349077236ec92b90a929f20d3c03088830df621a47fe86f906a63c7c01583d91a6e099409f8d270e264994a5a84df0b9e17347cb413f869e220c37d88691ffa21ac3fd8f1f0056007489d90b1030a04fc0f195bd030e0e645de8ab119a21c4a0c3cf1f003a34dc859802b0c860c0c85884b3030e101429044b388de2bac1db90f315bd0ee644180610c860ee47d788db24c10ee61a495c124aa0e644418f1f005607ac00e80a30df201841a98add184a190c8a381850582587c1448ad7019a193409f823502d2046c37f83b909651bfe6938427173627ba0c2d0b1030a517a1dcc8d317362eea1a4c06115ba30944418643159e2b74441864300c21be41a9834908f243747d788b313a2498485881d703c23cbc0b68f2700f21bfc09891fd07c50d264418643069242c4066867105121a8415f82c108de18421a4cadd0772220c0308c250df2095c37d88691ffa0d4c1a488030c9a1c42401c29b0d0e2df435083db07be133e7ee8fb71f863b4c1668ffe877326e41b192e686932b740308c250df2095c37d886910060d4c1dc8b7d078a269c4d782510692133c85481db03be075456593ab1ebe05b47b5851d032601e429380a31e35269e03086f906a653e40ed81df03aa53f47af8f471ed64bbc0f6910e8773220c04e8061184a095c37d88691ffa193434a83b90e2209421dcc061184a095c37d88691ffa21ac3fd94f927a60ee4522852715aa29fc4d34add91062b746b5c3731631343678f9293198600ac2028d0d0a6d2c6632190b122da1a7256ec8830c86018458c8f1f003a35ac6dd888316323c7c0a180610c8600746b586f9064a2b7410392b302123cba56ec32502861274065818503c61a1456e902b0d42517c8d44d6b9a6e177c0f5961f21e24b4a6a4c6b922512df67a685e92c3e3dda58cc8830c86018437c8353163230ec567ca3d1b76018455e86fb10d23ff43dc8acf0bf617cc5be8a86959f2b3c90386011a912c661ea8d6b1632051c24e8f8709c6007c0eb8131202135ae32190b1019a19c469f4d5187aa2dca69fd00f0bd216a4b0f92949a471bbc06691e50aca1392689c12303fe050c7974883910633be4de86cb19dd096612c8c629a1b12842b181870a41330e31f846f15d60edc6d1917f21be168456f48839986220a082d3390209137e26f853d267533e689c93ee99df18fcaca4ce7890e4d6a664cf051b420fa2661c72b01552b3e5678c5d8be6180454d4b7d948a19642e7959b04992b76815901727dd2af656e86f9157a176e79285da90770f4c1f1417d955a05f441d889896e7078c0ef84e2877314fc1dc4b658d2e543c2f24b198de60f548a74ad78c7e16742f496cb0d41293629c8e1493d3015401749a780c2269c30089e8905b20b47c349a384ae1bcc1ea93fb0bd5177e37985de91072b5c441860113460d9c5264af79dfa44a4b0c838b078529fe0308a7f0c020d9c5be4a7f94c62a1c53f839d1add2b5e1b2888306d2535256ac0612806306254fd23d057d28669e98ac506be556454b49c781d618424c2c329298505164e3814506d2277a4c1c3671351219e34e90990d360f6c2f44855a30a179a36fc3bb17e114460f0856884bf4d1c36f423b8476097a030c36f00c111ee5328603172d0f3e028805503810b3e34d89830d39097eabf8ad484770d7c54f86030bf632820a2c365138d045e859851880c3051408b806104be08ecaf083bb257a344c18086c5092a4e2c83d815310a9097e29596c702890186030825f16ca097c3018061028a0b3c3239583028a0b3c323825f00c2180caf542cf859e05142ce825f0c0601842e08399079e429c5db43cf84be180c03082cf14320f3ca7d806109de0d7c63a43cf828a16742e093fd00b20eb430186cb2246120ca7d86fb10d61fec95b42cf9d82045a12fc06115ae08ee1e7814504be191c31c859d00c211ec167823a88f7045c0a283cf04be16fc0308ce707da11ec0fe836b1f2111ee1e7814504be191c0f580610b7e339c02a83ed25461c245b9425f828a4dfc1d683cf00b23db437a8c5d0b3a045c36585111a6e3c1c85e847b03fa448c12f9465278e0fac172886688f71bd462e8059210e3dc212fcec1246e1bd41ed945d019a097c23d85e68a2301841e781170a22051223dc47b046a1642288d37f075a01647b681eb0b3a1bd4365823b16a248ac16793c720ba0f6c2ee9243080614442c843cf828a1674b3786f5022e01841e7820113791a0658c8a76879f4ff438495c528fa164c1ed8e40859f097491582e70d01045e08b82cf028a0f3c1dd8161241a1c2494543cf859e330c0a28d6b022f018408b8ab7059e26140b18af70c0617ec6b88bf32112) (q (ReplayFast.packedGroup 6 0xf5e1eb8d4889374e5424d802e99e713fc6824cd9a406408c0688f1899a333442e785d11f9933467cb85cd1f4132f6341862e9967240c31742a39ef23c341518f8c99630ab4adf4c37806a00cc013482d81b207da282c6c10d7a20b226bc50509ad309655583f315a1135e68a8d5d0a86135a282d5ff0a0a135a610c0f5090119fe16d867e977b3f342e88fa0959335b45644a29892628a41c3851e8abf4bac8c291228aab148c2aa449989321bbc2af46ab8d5612c25ddc52903064db25d5c53525512ea607087d281f32ab407c44f1996613c46584b9b8a5e4aa25bec0dd00e116062c08bab09e22eba5bbc12b16ca3b1a50fd0b520c63ca4a5f4199943e06625b2c323051a0d747bb888c83df14ec0f74a29892628a258ac36517152bde5c583651645275e1b189d695cb015411f49a7a6ce269c5bb4adf86be269256ec35f13b52b5e9ca918295ab0d8ca554ad386c62692567d4892ba21a7a4e5c36306be272a565cc4507e6316a564c67d1fb915962b280cc958753845c84ac18126033255dcb8b06ce27c24b6c0d112d92ac61928cbc954714d477a4a7f81c6422a527c6d51db115f6068857c936303844d84a4981b230da51dc52925210c3616c830c946b00ac6a04a1980fe3bfa50ac3451db5280e2238e1a935b00dc4d6492781b6249a4e8c457243125b601f896c93770734a2248fb85ae23ea169c32505a504ee0e4813a937318f4b59443981ce10e24d8c449238526be31c905c934f0d9458a499b942a13cc2788a0291a70e2c401c0570785142680181ba89470f5c2f7447b86e608ee1b880cc8333430462c401f91a6007c03086f9134e34dc323816508f608ec2ce81eb079e4dfc7838399075a3504091880319d6142485084a30331200e100852f1005142611d81eb0c06266c9bf83990df201841a98bcb19d611842848c250df6415c4358abb158a1fec827835f152514262848fd6934f007c52c86031347293cac2419990f606624cdca6706be2a3a4c8cea9287a54f24c2cbc106be31ba46ad27f1761234e469801f2465234e00f86f90bfa180c90e48af9f160aca441cc8906be2f6a433c6511d5920ee1e293e090073cbc96e81ba8fc3266c924899086230adc18845038a0633ca23dc7e1003e423c1b1847a8bb7176c2fb96648fc30d9c1af801f1df51b5e0ae85928bb728ec2f98a348b0313cc2778bbe8ac31be496a455d8a561bb4837855d1f2219ec17181470bd21b041ed92bc8a131b2c376859d2d9617946a493c71f0e1f820ccc1990959133e02d8c7489672f842798bb689471b5436b8c20887f29241b3949e879f0f5469b859d2b92177a1a7c16f020e05b21a4c5fd19f9096690794ab13ed016e1af8bc6803f007c441864323ea016a128c4790489016e00f88830c86059402d89b082fb3eb438f405b803e220c321805b0d9a2794122405b80b6007c44186432b5605f412881850d8a0c8c8e8824084a3220c0be830500b6007c366864304a21a54858932704b2028c161828d069212e441d8ec686933e2c25f83ab04c344ec65e802e84b3007c02d83bd00f20fb2128c8830c86016c34d417d9106190c02d86a2828f17a42f383db11a9016e23c801f048a220c00f80610df20d4c0a383030d2e42c45be817d07a60f6c1ef8f7d1eee0614157828d00b63e2c862405b825a016a0a3c47d08de190cad58a9f05120a341288241009601540a342518c8611f423782c510fa48240a3d6a102dd04fe25e8e211d8d007e441813f003e11bc0a3809d2c2d008e1b98d30803f007c0a3888321620dcc01188830c86007c88640239106007c09f80231e3e57040a38303069e42c20a3c5091105008e00f813f1106008c3388147013a094492e834884a3008c4418147216219c409f817b04a243cc82681d52d89095e02a81b884a3220c00f8f490df204fc3218147013a279403080232162354461286fb10d61fec74985670c9a0d4c8908d270946094456485810966413a0bed61f115e09820a3c883003e1422011c01f2a86220a00fc883003e3c7c015840500c21be41a98023028e220c23e8256828f220c00f8d3700c204fc78f802b080a11e437c8353004609940be83032162051c12c834fa1e605e212cd5bd07c20f6c75d8fc91fa23f747ce8f171f11051e03086f91a260d3a011cd370d9611e432180610b96167492a95c12d960f848948f870d8e1bcc0a386970fc22d3c66f8fc91fa23b4c7db80231f39051e321806110cd007e23c845b110604fc00f825921620dcc2ed8061187628f4572853d137615845618ac1028d096600f847d110605f412bcd6b24ad05f644186430d39051e5618acc803f018423c8883027e007c04e90b10d2e474c294817d04ae051c84c8f7d030905f637983d516c9051e20388831e921be4030835308f22df40bd8d5107b60f7c2b38fd11da63e247af8fc31fb609ec27f85b71599007e4418f4908fa04fc00f864d0ce203340a385610a5205f429c8aa2828f11f4441813f003e19c406681470c8605ec826929504820ac402a8ba8828f11f4441813f003e19c406684790c86018415f961f04b2095c0a389a284b31be40308353110604fc32182bf2c3e3e8c00f840708fa19c4066864d11063d2423c86f900c20d4c09f817b1aa2309455186fb158a21a412c8ffd1f0a3d4c50c84ff15a5007e23c864300c2) (ReplayFast.packedGroup 6 0x174e8e083cd1f8e174c7ca4b6d99963334a778cce93932724588422d8afe46a2115c22d16da08aca4b8b1096db2b8c1158b6c8bb3509469285d887af0f5c24d4ff983c64492686c59f28b61b2c49682911266343489d919725023ddc33b8ff920591f06246854323e1178e323859f10da0a442f187c1049226e28bec36f07f930de11c8237005d285e61b80709337266c50b4a2d945a32e28acc0d900ed45469f785a10b3e10128a7c0630106113c86c5149820e0e2c4e651478e120b0c16282d528c13ba63668533228e3ba4ad951478d9a14cc957513d8c6e27922bfc23d0d9618fc4f280ab042a15fc5f8417d8cd618dc45e91c901ee44f447386bb02f944f61b99132a26b0d9c4f55129a5021b0c12750078b32401c25388190fd21a24a69512383064f4457dc6b906b90ff6365892d0b3e3f84148945b07fa44ec17392811eee29747fc8afaa203135426e9034a1e71364269903486373ee418d83f4a1e34a8c15d9018938f01444e3843527a140762d2862f055a08f2333c415203a199a582c86b10d220547fe8b049f7b03546bc4fb9888e103c43b4f6789b64b727a2c7670f9e133422a96d128613d0e01c8071228203647b3461b9e863ef220fc41f0c353d0e7dc8f45098e3d0a875c0cb01860c3a86ed3a508053db67cb84551f3d1a1631486849ddb0efc1d68eed22711d4636586c10b421bdc7b68751005d3bb60a684c11dda098a2e3c6470b4608dc2e350cfacc60f4476344c18dee1302862c123040d3bf629d935c84bb177c12e83d50d96586477e90f522713bc61908ef099ef14ac6744cbd8b3e32f251cca3917de047467b503f8c6e40fa7a3d25115d135ce7a389b696972be42fa8d7293932d2c08e89c889830c84a9b412f825e0ef4260406b825e01aa683cd071d59328ea538be297eb328c1af8bf4a18353fc63350b999560d7c5ff50a797c652445dc50a3999e0e7468148ada78212ea278c8ad09e1157e18e855ea14308d46594ef1893a3bc25b5d55d27360acc1d586c116d542663358d590e3e423e0f19114a1171b1486743958a5e0e5233ac01f069214d45118675013e411c04e94048ceb19d4511409b8a6a026ca585087a5aa0d94463507582fe0d72511c6f90b62288a824d0fd17f9283631d853529664122254c39d0952530237fc6ff141941be0bf81230375417e83b8348a0bb085491450579b3221946dc504987fe278a81fc6270d35403601694ce98730a44a028c390d72388252ec2911c4119d6237801f0c0216c4672900d14b918762d286752cf20f54b0f861c9f9b1f0c8be4b05acbe3f349bb492d87fe093c360892c93832c141b389c1160919de148882b0cee38821d8c36307612b561f7937695870d243348ad50cd20d2456144b1873a12c2816c5a522450d2600f89bd0be610fc32f8348a04b13f48224ed38c6e032c16f8ed2944b28941b38bda94531494514501b8d9a55f2527c4c5149d0ff62d583fc875f12541d7501786021bf2284c52f0a112276027889c9407148c2c9493b81c2406a498c381140524b649d893112590876b4a821c96d7100c1274a5b8d9a18f495f48c7918e296c3018b6aa01b17cc8064a5d94b617cc52e500d86ca29ca5b4cf6d16d1045e8a98116a0131bdc0a6849d29b11d460a687509fb702649c64fd181ae43aa7e6c64d2bb53f2624890c496ab167c31c93b10c65257e5aa895e824f0a5c0934fc3a27659d27dbd3ab2d790cd63dd83349f13191c9fe4b05960a0da44ea4f878cd6242a3e0c2910f813e16b528bfc9677127459d49b99372014c3804b3b8dde2ceca844f7d83ba03327b5c6f322e53d7e0b7816b03a6053a7a9d04511353b1692b90b10d4119a6a3e801e8ccb148c28d42f78c6e19a47d7426f8cca09ec1378ec485e70bcc17b4f4da27a0faa7a4c15d07d53d1e2ff8a469dff18fc8a2466f8cde3bfa79ac67512153cbe06185689e4b058cb164f1b936e2aac0438a5e96633ca40b342f385e632ac1798b308b5f40d42d746798cf203326a9cd530bf2356a78ccaab0bfe333278bcab919ea17fc680431180a20c4277fd3912b8656326acc63726952cc617a8b308867190c062830305be2a7c16084330d3d33a67c88592945b28b46624c1d99d23072694d2e519e933a677f8c22866b132419a4a0d941a33a267fcd291ab213b467f4b518c722d441324f0794be0da44db4eff89da30ba77dc4ed1839087e132961f043e239a77accdf15b62b1c2768ab89dcf22944ae4cf9a2f233e2516c4ed197d285e5168a0f09da285a6f0c3e31bc20fa276dcbf1003d33b6676839d1989349623a902c88874e942214d1b8db61b6468d4d0b9a16333267dcd2519f613b46a94ed9969632e40438a0e91870e74461406b877a01aa479c62f11e618c276ac9b9009e1c02769c6270c5d3b061ef84e69d5300bc2008c509cb718ec8044d6f8cd21694ae149ff93fe2cc44ff8d6e9c830f4427144eb83c613ac9594e219eee0de270dcffb297d38560c18529093e100428f43978d7a1aec1cb4de181e21202341c0c50d0535c636e87111cb622026b7c363139135aeb5882be9abb0f442704d4988da18ec8124d47a5ea14824ffc36913fd35065ba8369148d34fe35f86c5229d0ff61fe91da9a3315b428d4d0b873a34023d4cd0b0f52351c29d8d2e89af1a3c26b4d138c7e171a686c3fd2369))) (q (ReplayFast.packedGroup 6 0x3d940e480ef1d86006c7cd844b019e195432b86671f2a27a43f8882108ca15342068b1789fa4ec24f4c73f187d21667618f6500fa006c7cd813b0e7630fa311c07d00c6006c7cd82cd0d1a29fc49d87f11eca150639f80ed0c45079e2ee8f971f3e21647cc80e91f1e0394761801b1f363e7c2a081e71f2915062258039081e2c5c9db41e79f32020c0738f6501d23e3c031801b1f36079c7c682c90d1e24ea0f3c0531f32039c7b280e91f1e039400d8f9b018a079c2a082b1249a26bc11f45419d862d7c7288f7883cf0724031801b1f36112c067873b0e821d142a087850fee079c234485981ce3d940e480e91f1e018c00d8f9b0896033c4f4873b0e8a1cfc3e787f71af221642328a7f1f1a0df420695d51f4127a60748f8f00363e6c22589e91bfd216600d8f9b01d23e3c53f8fa10896033c232840d273211a434380e71eca07240728ec3018638f41e38859098a13342e58f3f28e61a0c7c6870d1d4e20342a684fd260e100c363802b0de2053a4f4c0e71eca0394761801b1f36033c3f890d7240603a47c780e51d86006c7cd8e3d059a0b247d08f8d0c5227a4202837d274a216438c85cb24ad27a60748f8f05923e341668fa101ca3b0c00d89e91f35177600d8f9b1f3e112c90792191f320e342ee8f0d01ca03a47618f8f059a0b248a68fa11f1a1fc4aea873f13d3025c21483371f2a2d7c03945dd9f3e006c7cd844b0bba1d2c3a7873f0fee45347c780ef0c4517767cf920f24323e641c685dd1d8603bc0768f8f1eca0b341648fa11f1a5754314840d20864c947bf85271ef23cb4b2a821513d1177690c8f9900363e6c225922b1f1e03cc2ee522b871a0b34164914d1f423e343f895d50e7e10345fe82eb10ad177690c8f990172006c7cd844b019e38f47b28c3f0e761d043a2881d0f0a1fdc2328469081a411427e854b0a9a131432b96051f4217747ce851712d248760c98f54a433006c7cd844b24321fc43f7873f0fba48747c780e901de188c786521d80363e6c1648f8d243a3c349158f9501ea48ce1ee8ec2a4570fd427f862aa43b039474f8ec2a433006c7cd80cf08ca104478680e91bfe3e3a907c01b1f363e7c225875b1e1a039407480e71f1e37fc7618f6500363e6c067920380ba1fc43f6873f0276000c038514d803637fc7cd475b80363e6c7cf844b019e01f48a68f3f00be073c418875b0fda2094232840d08223e6482284fd0a9647462648f9ca29b006c7cd8f9f0896033c06292031eca03b48a68ec31f1e00cc8e8923500dd47468e88ec2a0733b0c019805d1f1e006c7cd844b019e10447e88465053e1fb47c690390c55480e03e801b1f363e7c225920f240604ea907c01b1f36033c39d87ed08ca10547ca83dd2c663b0a901c05d00f63b0a85bcf2d199348347cc4471833a42dcace41e785e207da00dc0f701d603c47c78f0d1d86006c07ac27d17f9006e39e87490e761f3c3cd81e71f4203c476180eb1e1a00cc07a8f6501ee3e3c0678e3d08e202e405d81c9038a071c7cf8f551e7e259c1ac89631f1a480c7cc92ed08263de47ca801b15cb0f6c7cb44718e7a1d2439d877301e23b0c07a8f6501d63c3407b8f8f08e23cb40ce857d1f1a0d648b78f5488e31cf43a481e71f4203c476180eb1e1a03d47b280f71f1e033c5728471240a1034664520d831e064c7aa81092869332639e87490e7e3b0c02e83e91992404c3148f8d1af215f47b681930a2a3d52903d05b1ea94816437932505360a7c7bc8e55866e3e32238c38d0e761e6c0f38fa101e203ac78680f71f1e11c466495d50c1e3e34164829f05092b9639e874901e23b0c0758f0d01ee3e3c7cc8e551f2e0f6c5a78f950826484c9f5932505360a7c2d88f7915ca3e3272acf9d0e761f3c0f38fa101862624b1a84c5098e172c7cf91ad0e3a11fc2b6493f8aea3e7a315c3591ea9079e0f38f9c8c4730fc76141e781ee3e3c16680f11d8601740758f0d006601f407a8f65019e5a4c39d81e71f3e11640e4883083cf033c07b80f101d63c3407a8f65127e3e5476180332d26079c39e87491f1e031472a8f55032625b42be8089133a3e647c6829b1e5a493402a862b0c46170411f4e558e7a1d2439d893f1f2a03dc7c782cd01e23b0c02e80eb1e1a00cc03e80f51eca033c72a8831038e3cfc90184131f32258c0c7857d23bd480e046829f23bf0d647c64e5588ae114c7cb8f9908e24e8a0f3c7430f4e1cf43a4873f1f1e0b34761805d16be3de4a0e93250f2e0a9c7968413031e064c17e8f991eaa079c08493af20b611647cf493f81ee3e3c16680f11d8601740758f0d006601f407a8f65019e38f41ed8f9708ae5a4c39d873d0e861f3c41887490f4e07240e281c71f3e3d5479f801b1ef21e5c15381e716be0bf200dc0f101ea05bc087801b098a137426a83c706fa273200dc10f01e203d40619477142a0d2c72a838b043240d400d8513127d474613e8f8ea3871b24737519f8306270a33fc6a90cfe3ada8a2c367136d3696a518bfe9a1b21b46864a9fa6d22a7a5aacda516aa2fc204dd4870d2a474c04d8f229d530a24160480183163aa2355c5b910021aaa795c01f1e6134c68a282db0b223cac6989062a28b162c3849144a1a314fc8688eac9dfb145420148e191c22fb24c0c48d1df908961128980a30750044b3517f8d12119a665c4fd0acd) (q (ReplayFast.packedGroup 6 0x53a110c3451f2a03148978f8f018640cc78680ed1d86000c35f86c500363e6c71e8c3f0e761e6c1a5840d08223e641c38efd080a3d5430783b310ca065c796810b00ae00bc4e682211ef24b8c7c643b380060a9c7bc805922750d2e61f873d0e9200cc00186bf0d8a033c71e886f264a022c14d819b1ef2063c7aa8059230e065c89d83b31e4e3cb21a2c0c5225e3e3c06190331e1a03b476180030d7e1b1400d8f9b019e38f420a83451eaa4784437819705360a9c7968f79021601544e6918706fa16c49f64345818603148198f0d00363e6c20a912f1f1e03b4761819b10dd086e27e834a8337000c36186bf0d8a38f414f821a809b006c7cd84c5009a3e541a28ec322821cec3e787671c9a3e5c26d819b1e7d0e4643c84fd0a2a0d2e1fa8f98868b01347ca84c500363e6c06780ef01ca03b41a28f8f1e1a3d947cb84db1f3a3cfc2bc81c708e23cb4024834b0e961d343b5880b0f0a23f427a8c2d1eaa12940c78fde8697006c7cd8a132402064c14f91df1ea90d160268f9501ca3c3401f801b1f3610542628e4d0fa21f743a4862284375ab47c640f59d8630fc8ac8f0d01d22d3a026c04d1f3902fe16483551f19013605f80030d7e1b1402680f509ce0e1489d40f581da3d940728f0d009a1314001801b1f36136c7cb81531e5a067401d92271f320e1c89d40bf898a000c00d8f9b1d8602fc7b2857904363cfc08884db02de3e5c02b90cd0f0a1f1c27a84a5068a071407a4345a322469210dc01b1f3602fc7b28579019e071c1a6819b898a066c00140bf898a000c06180c520663c3461f873b0f9e1d9c05f8f3f033723f407ac3571ea902fe26280030d86006c7cd834509b63e5c03489890832236c1be8f9906aa51bc1c8408f8af225ea001c01b1f36023c07a8f0d03363e5400180bf1c7a113422484471f423e5c7cc84d309b210a49cf40bf81ea3c347ce80bf1d86039c7b2801b1f3615e40748f8f04361a3cb47421b800613140cd8f9501ea3c340738f65017e3b0c047801b1f3638f40028035006e3cb47bc821b1f2e292479f84dd09aa452210dc003098a03d478680e71eca03a405f8ec3011e033c26d8f3f169e071c451400383363e547ce80bf1d8603d478680e71eca006c7cd857901d23e3c02e808f019e030c71e860b1f2e11243158fa1059a1a3453f87292d1e1fb479f8003006a00dc41894771e5a3de40e2810706963d541c589cd0a26086a315c01b01ea3c34073808f0e3a083c50190a88c17066c7ca8f9d017e3b0c07a8f0d01ce3d9400d8f9b0af203a47c7808f070a0f642e58b4f0d1e3a7c3a1874510461fdc3058a7f00c23e8438e8418833702fc00d839907d903d60cd808f018a18ac7b2912f1f1e02fc761801b1f3630fc437874505360a9c14f87f71ef23e3487f924d1f4218a407a82a9888e3e620cdc08f018a18ac7b2912f1f1e02fc761801b1f36103420884151f323e541c38efd1eaa0aa40cd886493d338f4385462b817e3b0c0198f9d011e006c7cd85792d261cf43a087450e921e143fb89971eaa27a47ca8cc9081a10443154cc980363e6c06780c31efe022c2328f2d088e33224f4c0bf1d863e7401996930e8a1fdc39e874900363e6c2bc808f018610545098fb91efe42da3bcd20d1e5902fe7ce808f00363e6c06780c301ca03b47868f650af202fc7ca84150ef2063c0ce81931e5a3d54906888d0efb3e6427e84471f9a0fd23bcc0e51e1a006c7cd80bf1f2a10547ce80ed1eca15e40678a130e9a1d3c3c287f708ca02ec8d240bf817e195e1ee8f96817f0394786807d01da3d940778f8f1f3a023c00d8f9b019e195c7ca89e9081a10447cc838727623bf427e8f550326071405f897902ea3cb40fac103133102fe22480630af21df43bc87730fee02fc3bf823305e207d24f4c01b1f3611240768f6501ca3c347ce808f13621fc43f790d70fba1d247bf8f2d0c4600241e384cb1333054c79f462381ca3c340768f651efe3cb406780c30116188c0c78859832613f4333c88d1ea9195e0768f6501ca3c3400d8f9b082a26c43f890d70f922d1c48f8f3f02a63cb232acf550c5758fc7cc4623819e030c7bf808b1ca642da2eec0e50732006c1f342eb889a45fa07ac01b1f36033c07a868f2605023e047801b1f363e7c0f3c5731f39023e00d8f9b1f3e112c2ee8f9703ce3c340478f6501da03cc7618f8f006615347cc841120723f4417593b68a9b03b4761803301e63e3c2a6801b1f36112c067862308ca4edc3f78b5f0e92215c14d829f1ca9188e0798f8f01da3b0c00d8f9b0896103420a86231f2a3e341c384050c1e18ac4f4879e8c570a7c164806305064b8c1048f79230218ac7de81cd039e3d540878f3e8c571cfc07a42a582a23cfa047c07d00c6006c7cd844b019e0724047893b21b227a476180ef0d1e3e3a047c54d00363e6c22582a51d8603bc7c782c91f1a45343f787dd0e92023c7cc838308222664315408f80363e6c06780c50c52188c9928f79249a0a6c1ac921d011d188e20684152baa0e1c7ca42a58a9a006c7cd844b019e00cc4f4874b0fe211942068411082a3e647ca83872baa3e3415281a10111153600d8f9b0896033c7d086231f1e03bc761854d1f32104432a84648a9b3e843118f8f01de3b0c0798f6500c6006c7cd88590a9a21d432ac9e90fe115363118f8f01e6) (ReplayFast.packedGroup 6 0x4f0486f8f9f09ae3e3a1adc43d22ce1e3a18fd209208a3c54662834919810bd6b028ae91f32457c2078aa7155e331209fc12b01ce3e6c00083b5096e12e41d5922d07ba3c341ec8ec3187e1d043e3813f1f3a12940008e3d063e051c7cf857309f60d2451241479c36075c103410ba282103c1c093dd0e79039e0a38f9502163e641c080e7094a00047ce812b10523c3401f841307421f143e687cf0e8a30fc76183df02a63e5c7f68f3e84430f7c761410b9f3a039c0008481028e12949588403260e101c822802d005600841be84bb1f2e2ed411084c50996042c79f4221836e3c347cb83e9059e05747b28a271f3e416c0f08f551e7e064c887414781ce00041ed8f9d1f2e0f841d581472026368424093f504420b3c17a818911bd0bd60eb8ffa859f1a1c3078f970002033431382c71f42334422b968c8443000426284cb098e3cfc7cf81e1237e15b431382ce828f0f8476180e700020f6c7cb8f9d097212dc2528f99028e08847cf848116860bd4262834b94ea159a17ace3d13121f643a28e9f019d08861c184c7144e066c7b288431e19051e073800107b612e40a38480841f5a4427b41479c7a051c349870a828f1c0c2f4811599a2007c5fa40e7822a3e5c10783af0a6200047ca8d8b25621b0424883df07b23b0c0a391bd00721af424886c50d8210342528f3f04423d94b4980e70e7a10843d68f9907020e82110c001046904567ce84a5022a3d941da8f951b164ac41bf8491144e56347cf421b91fa3d5208ac115041f10bc8fc41e78996066e89f8c3e822b3e747ca8d8b256212448b2887902a23e7c7aa8f3f09923fac5fd41119d463cfa085c1511eca289c2888f9e81cf3e74298840d094a38f401c96930e761cf43b387ad11120e847cb801507020e3c42e8f99028e1324a8586291f3e59e42b340cfa3a63e3a061c15d1ec902fe1708f8c812b035cb6f808a803711342258fa122c23e7a003c4151a65000e20884648003001c78680e51d8603a47c780011f3e02547b2801b1f36033c05f80031f1902fe02e81c90aee112c04082c91d4e35e449d87850e7e07dc17c915880070d54001400780023e7c04a8f650392006c7cd85770896033c05f84650fe61e140f980e71e5a02547b280070186063c0c98666817f006c7cd8415017e3e52073c01b1f3600047cf80951eca15dc22580cf0076067407a8f95017e230404540bf800e006c7cd840d082202e69d88f98812b00047cf80c3018a40cc0798f0d1f1e025479680b90eee02fc0cd8f55039a065c07f8172817f02e43a580c3018a40cc78680ed1d8600cc003801b1f36033c9008f21011a3e547cc840d276102e606180c520661504786409581da03cc00380011f3e21e47aa81cd169e000c06180c520663c3403e80ed1d8600cc0798f8f00363e6c0008f9f089602fc66c404da1fa4802003c00100061b1400d8f9b09fa001c0268f550a361c2429380951e1a064c0cb8f651e5a03b40798f8f0172015402b8b5f1ef20b147ca82a7082a294205cc00309fa001c0268f55012a3c340cb8f2d0216000446f9190812b000400184fd009a237c7aa8007031e039c7b281911e5a042c9f8404d86ae000a003c01b1f3600047cf81e7009a3d9407980ed000e3c340008f9f012a02e43ad90391f2e15347cc4095819e006c7cd80011f3e112c0038f0d009a3d940768ec301e63e3c04a80030a9613140888470812b00cc410881f101a1cfc3a487f317fa022417a8468809b006c7cd80011f3e112c00180cf0aee072404a8f3f009a044600091d11f3d03d620a88c11425001e00d8f9b00023e7c2258003019e039c7b28577000e02560e48a15098a01362a588250f0e07ca003c01b1f3600047cf80e71eca15dc07280cf1e7e30b43c1873f01e90006001801b019e01341108f6509a600047ca807b1d863d0c39d87410ee61e1408a8f55012a00047ca801b044201ec7618f430e8a1fdc0268f9b02223c340748f8f000e3cbc2b88a7f041e3e82003c1111e1a08847b281151eaa064479680030216000400392b127e104560008f950036088403d8ec31e861cec3e1800700063e6c0618115031a416c10d411180023e5400d822100f63b0c7a1873b0f86001c7b280031f36030c0c9834b1eaa3e6408a818d007b13f41fa400780023e54110801b1f36063c003803d1eaa063c0008f95000601341108f6509a6006c0678ec31e861cec3a087730f0a02560f985711e5e13f450a817502063cfa01ec18f00023e54001804d04423d9426986c30d7e1b1400d8f9b019e38f401e8ec300ba3d0c8f0873f1e1a03a42ee80951f1e5ab49d18f8d1f32111c6bc403d831e00047ca822100363e6c003c0ef01ca3e3c786841514261d3c3fb93a923063e82000cf9d02223b0c0728f0d01de3e3c001804d04423d94269801b1f36033c0618579007a064c1a58f551f32066c2238fd106b6000400387a11f1900f60888ec301ca3c34001804d04423d94269801b1f3646943c387f7076600f41c283871f2e3e6420889b08767006c7cd82211eca000c02684d3234a1e043a4857902223b0c0728f0d01de3e3c06791bb01160ecc26ac411070e3e62269c1c708e3285479f403d81ca3c3400186bf0d8a38f401e803b1ef23cb40858bd282230884036811102d90d2e0ce8778868b3ae47aa4111800601340618111063a)))) (q (q (ReplayFast.packedGroup 6 0xc7a07acec300ea30fc5a78ebb21be3c32058c08f1f2a00e40c7896d1e1a06c40d58f651eaa23acb49408f80060f841ed8f9d1d863e5c0478f3f099602c47cc819b13123c343ea8bdf206e06ac10d40b19d863e5c7ce8f3f09960bd40008da109020b3c0ea816c811f000c02b8001020e023c6d0841d1206120476991e4811f000400181511eca0f6c7cb83e11d863e747cc80b103b203d40c781ab011e3c347cf819b098a03342b6837525b903d60ec8bdf1e1a066c26284c725ba3e7c1b7856c81633e64073800302a23d941ed8f9707c23b0c7ce8f5501622f7c786819b03261314263899b1f3e4e2470d40b18002000c0a88f651eaa07141ed8f971f32113c1f08ec301b23e740c7808f1f3e078406682c70eaa131470d83750ad9023e263816512d1000e7cd8f9d000615e47b281511e7e3e740478f9b000615e47a48f64811f3e6c07a8f9500063e742bc8f650162023c7cf81d700ae000415284c5061502c605e80b1089a1124223845d08be006c7d08f971f323e3c1ee8b4f1d863a7c39e87430e921e9c90282ff21923c32001c08f1f3e03d47ca8f9b0002000c0a88f3f026a11342248fa11f2e0f748c5801b1f1e2d3c3478ad90e0619b400f8ada826b023c7cf800303ae03d47ca80571f3a000409a84c509963e5c185c38507b228743769223218a215209ac00301ea3e5402b80e7054a3e5c09a81cb1eaa06947ef42f188223c32152c08f1f3e075c07a8f951f3600041ee8ec301ba03341638ea31eaa06947b941359f3a3e6c81d80090e7604d45be8ec2826b0574001c0f51f2a3e747cd8f6500060f740a98f971e7e132c2248729038e0b1c00487ed046637fc34394611f1d00263e78767078e005409b40039f363d94070808f1f3e03d47ca8ec3026a00247868c3f028e05b43a281e10fee48347cc8447000500260708001213a20a420684291f32111c23287f10fde1cfc3ee96932c9200247bc83f705623f9c9b741359d863e6c7b2808f1f3e03d47ca818f028e3c3409a816c828f03840198c3f0e7a1d043a4878501164c3c4cb840d0ca904d60c78ec3011e3e7c7ce8f9b03563d540e291a50f061e0439f87752d2600140ba84fd207a0faa047cf9d1f3615cc225808f031e04d479f81531d8603740a38f65039225a48d787830f0e1cfc3fb8c3f2c9211947868f79081a0c445a74147854a04d6047818f1f36112c7ce8573039e13241858ec3028e1d9c17881371eca001409a430b811e063c7cd80f51f2a0f747cb84210185023e7cd844b1f3a15cc0478f6502a23cfc178818d028f13240a342f18992073c3b3881d200a152c7aa84fd10f1051e06e844b0ae61cec3f6880700ee11a430184f8811f3e6c07a8f95011e3e7479f84c903ca15cc29c816d07ba3e5c2718f45157e201c27c87ed0c0621d2047c1c91f3603842258f9d0ae603d47ca800102a63b0c02e814710ea1194343840d245a3c3403e8033187e023c39d82f10275051e0e480e10fe21fcc901873f0f0a30fc03b9649105a3c341768f7921be3e3a07acf9d1f36051c7cf857308960c2c7b280f51e7e054c76191411d6a1d140c787f707ea21da07ac1c901c2112c2b984c9061e152c27e80f51eaa040c80290f70ee2063c3fb83f508c903d60848d77031e06ac07a8f0c861f038440688250fe61e1c23284d318590c2e7cd81471f3e112c7ce857302a23cfc264830b039e3d5443c84fd0a9605744108ec30e7e4502185c1471f3e3e747cd81511e7e401481b8741228206360ae8ec2828f06347b2815d000206347b281511e7e3e6c761830f22821cec3b387c307223d5447e90bf098a0cb40a3418d8732063479f815307d906367cd8f9d0af2038426e83f506163d5408481dd20b61df40c6430b9f3613741fa8f9d0af20384073830b098a23f421787711f2e1fdc40883d508d613e43438ab68617000426e830b1f363e742bc89971e1a42740738fe703c642a47d08b19203e42b2185cf9b09ba0fd426c8ec31f3a15e407080e71c7a1e0c3c0878721ae1dac3a487f7168e11942358f97089a1a1c7d0868f1f1e47ac0ee830b1eaa0a6c47e9201098a3c348fe93f089bb071c7cd8f9d031e46943c087750e92284c78681ab260a3d5226cc13303ca135e036816c89a7063c1fa403d807a15a2238cfe71f4110f616380cc885f3fac726442181c215dc7a2877f18590fd6000840d082a0ece4148f0c843b2d3c75d911f04390c3e0c781b123c23c32178c2c705e20c3c7c743af8e7e444218fcfdf1ea90bd6218841d1e1a066c7cc41658eda262209fc1531d8504b60a88f64825715e42b98f6520523e7a092c8fd1e7d039e7ce80e71f361294000812b024a47149a488291e1a04b41e88ec7027e1f1c3a08c3f1d860f740ae92b12abe3d94384857902ca0c7a09fc4c51c7a13d427b8573158643cc7cf412d9f36000409591c510523c3406b934909223e742528f9707c60fac22483bb02ba054c7b28f3f229615e457496370d0e202c096412582563e740738f9b094a00040928f9707c60fac22483b5077648b40ae81531e1a3d9479f80d70af2132cb1b8d0f157e202c2ff812d8fe211a2092c70302560494096813f077645e45f88d83003e27fa09fc12b1f3a039c7cd813f1f2a0fb4958815d1eca15e417a83d31d8e0c7c29887bf0d7a0d6c821872d0c7636c48aa84450ace) (q (ReplayFast.packedGroup 6 0x2fec7cf90f120323de415a80451f1a3e8c1069198824b001478681b11eca06ac7aa81c5031e000c09283db027e05961f08ec2827f15c406c81f30f061e1439f813f2c923de209fd001086238f44ca82b121e23e3c7c68f6d1d4d04960028f0d03623d940d58f55038a01fc0c780030ae23e6c07081f30f061e1c39f87f7024a3e5c0318449233604fc76191592c92030c23482ef1ef20c447c7413f9f3604947cb8449000a3c340d88f65000615c40c780e1027e3e72092d233000a3c340d88f6503563d540e280030ae2063c7cd80e103e61e0c39f80011c7a59247bc911f13c9030e206842905521192002c003031e15c40028f9501863b0c0928f6502ca3e6c0a3c0d1187e051c3a08f9f0f0a248a0b2c1651eaa04947b280c31d863e740c78001187e1cf43a087490f0a25a47cf850b1f5a06867c6857d1f1d05960928085000614bca6641258402000a067c1cb006601b461f840d08221cec7cc8773162e5902061c0c3024a3e6c00180051f2a033c7ce818f0ae20f747cb8449027f2664096c1c7185a132c004877e824b0014073c3e11f29033e069808e800b001406880d301863b0a002c0051f3900461d78782800b001479f8011027e02367aa80030ae230fc3a08785132e04b2008c0051e7e0e640c780030ae2000471e81d9034a3d940088f97011a103420a84131f363e6406681531d863ad461f8f9f0e761d0480c85150f9e1e1420381f30c3e02ec1b585d3098a46fa046c03f00da04fa008c1a51eca001479f803f031e000c2b8800100221034045874d0f0a07cc0e48f9f25e63d9a008c1a51eca00fc0c780030ae20004008808b0e8e1d343e1878503e602ec0e48f9f2746142c7f38f9926de44c2008c41508263e6c0468f98800b001426584c91f2e3e7c001803f031e15c4008808b0e9a1e14616808f84023d92008c03f031e10547cd83df0b0e3b0c7b2886506c207c2002c003007e063c00887d50e9a0014509808b1f2e3e6c20684131f32411427e808d1eaa072c134408d831e4e8c0d28f9f1eca3ad41104011831e000c2b890370f0a23f46168f55034a3d92002c37f007e15c471e8b4717f60f2c1e389891f363e7c2e580bb08ae3e642c38fa11eca30b48dd87830f020a6c3b587491bc623f40458f8f1eaa103414f8dfb1f19000e71e8003000a107c008406d987e03448ee4011800600140468f0d00da023c07380111eca06940d9815d000212043818f9d1c7a474c7aa8ec307d22d3c61f90451dea1cec26292bb09b61d9c09240119f3a023c7ca8003000a01b40008481011a05947cb818f07d21c0c0a98f3f09960044b3584e309ce1bbc8bd910f1ea9004607381531e7e071c7cb84cb0092023c7ca837f00c6023478680d3007e01f40368005000638f477a8123022606848d081031eaa27740d68011019d0686104822919f209047bc416583ca063c1ef90451f3a3b0c2948eb51f3e4e8c0de41138b02429a046c113000501b60028003000201b4211882880db000c002808f1f2a3c340368ec307be054c7ce8f971e7e132c0ae8f6501a605947bc85b7011a56f43818ac3034228da046cf790b6e0dfc786803f0002120420683a30f8a1f243e7874b25c20f2c0468fa10b9651cc151416580da3b0c00080e700060f7c7cb8f9d02a63cfc2658049011e38f40b2848103ee086c67587031a5617fc2fc8d1f03d633ea10dc7031de907de9a493fb2ad23d1c574947f0a0a2b5a0b2c00300da3b0c1ef8f971f3a000407381531e7e132c0478f9506fe0014237870302ca3bd4b3584e309ce1bbc8bd8f5511fa1dc43ec92e108e10596001806d1d860f7c7cb8f9d02a63cfc265815d1eca07dc7c7869702ca137c6688f9f09c61e520fbc06d1d86054c79f815d1eca3c34069800307be3e740b28011838e3e5c2658f9f1eda3d142ba80110efe0bb40fb416580da3b0c0ae8f6500061c0c1ef8f971f3a039c0a98f3f09963c34002808f02ca2fc4a1b82cf157a2fd40ee85f51eaa064c51b416588de3c9c202406d9e1a000c0478f95043601b40b2808f000600140738001054a11bc8a8948680db04247aa8c3f0e761d9c0838f3f11fa131401587cf00da000c002808f1f2a2d3c75d82f508de454434b8699080a3e8480e87312c0a3e5a17ac00301ce0004152c481081a21bc14d8d60843701b4073821b28d63aea10dc003011e3e54073946b02cb3c3461f873d0e9200047bc85b702ca1034237886f264a0a6c15181b784223e3a0b2c48115861a1c4134005800600147868113809e10d40db89e88163041c9f84005800a054c04783e91d863e547cc8381000625b461f80d108261cec43793ed0f860a6c2d885b71ef201540a8823f1eca3e340c9829f02263d547c78fa103b20b6c42f40059f32023c7ca8f9d000a013c02480551e1a3b0c7bc8ebb0b6e4faa002cf3f0006001426484cb1f3e3e5c1ef80b1026b22940b640b19d863e640478f95031e25b478681b102d9001679f8f99011e3e5400180b107be3e5c4c487d10faa1d2481b88fd1eaa00140c781a503563d94786803f01a6506a002c00307be3e5c4c487d5206e23f47aa808f1f2a05747b281c7026e001409a840d08264824786413593121f543e387d10f5a023c7ca83811fc60e8c27e8349111a13e40ee893e81633cfc7cc808f1f2a039c7618039016203d439d876711fa) (ReplayFast.packedGroup 6 0x3e6c0008f9d000a3cfc07e80111eca16440e389a1033a06447868f5503ba482c2c9401183fa08047ca8f9d00063cb425587030022007ca6f40119f3600045f8903f00023c5c2818ae90d12479c7d04005800a055c1f64005854216447b28f951f3a000c79684ab02de001438189ab141e180400f8bf1141100160f080031e5a00040ce81911e1a3d5402380a32416258c1ad40038006001402b8f9500223cfc083803f1f360fd402481531d86006c02f40498a5605442c9403f807e3e5c02b8f95000a01241ef8ec3007203d2024c73d0f5a00fc7cb80571f2a0014001800107be11b423c8ec310521c0c01c8f0d00920df41c683d31f32104c82083a2809300fc7cb870307be004479f810700ae3e540028e3d00921b1435f86c3139a3de475d85c5158616dc5714049807e3e5c0008005000611b44148f0d0e821e140088f3f0ae205447b289971eaa012426d8f6707b21bd4978404980223cfc001810703b259740a8858c8023015c7ca8f9d000a000c2b88001009204247aa808d1d8600e40088f9b01ea1cec3a087670f0a40147cf846d0b0e20a47b289971e1900460468ec3009204247aa803f1f2e015c7ca8e3d00224504226873b1f421d9c8fe84c511f9023602481091eaa015c0158029007e3e5c7ca8f9d000a38f40ae8f65011a3e6c1fa80e1016247f41ec8fa10b9642bc34482eb1ef21fc402285b70ed61f2442083a711fa13bc30240b180920234001815d1eca3e6c07081091eaa072c7ce8571098a0d3447e408d807e013e1ef8f96809304cc01f8f97000a000c02784d71d86012409883df0a9d013e02b8f95000a000c0008e3d009e3e7c0eb85870b0a3e6c1fa815d1d86006c0088f0d089a42744148fa12312263c3b188ad1139013e0278f551f3a000c2b884c9200a1dc481b88110e8213d4252818d000a30fc02fd3f11e19013e02f8f9d011a3e7c26481cf0162001402b88792562057476184fd0002463c09882c7000615c402780551e1a3de403e8c3f01a21cecb09879b08b24bb405f8fa081630234099803f1f2e000c2c883df02d90236099805f007e3e5c02b8f95000a00040ee905b111a03347cc84fd058e020c0468f6502da071c1ef8f9b088e0384afe408d80ae3e5400185710b0e05747cd831b1d8501de01c9692807f015c7ce8005000615c401f84a50a5612ec08680771e7e132cb1b88070f9e1d9c7a2898911fa3e7c9038f9880ef000c01f8057256212947ca80050ae200040a890651eca3d540a98ec300720364038873d0e821eb43c28889132e10341d9403f800a01dc786803f01623cfa01fc03f0002001403b8f0d213a1924001852d1f3a015c7ca83c5099611b47cd843b07ca10bc7aa815d0212416c2c84077807e000c03b846d1f3500fe7ce80571f2a001400088291e1a02347cc8413007e3cfc0a98ec312da30fc0cd873b098e1f0c0a88f9f1ca63d940f08858807f02347cc844f000200144148f0d00ae3e54209803f06fe3e740018571099647043e887d50f5a1f1c1d1834909f10236000800510523c3403b8f9b078a3e740018571011a3cfc26580b91eda161c7b280cf2cee3d52067ceef132d02367ce80571f2a00140a98ec3187e1cec3e78bfb1f3e258c04640b9800a3e7402b8f95000615c426591c10faa40dc3e388fd09f23d54561810928d501de7ce80571f2a0014001857108920fd406b801108ca3b0c3f8815321ae2d1c79f40578006015c296852300ee3e5c05c80050002015c21b8f0d0006148c7ce8571089e033c76181531e7e05747b280d3025a064c7aa81db1119033e22780050002015c21b8f0d1f3a000c61f819b0e8a131c3fb8f9f019e160c7cd40579f3a0014001800100ee3e5c0928f9b17be3c3402b8f99027e3b0c0cd84c5098e3e7c2c392f31c3504fe09283e11f35015e0928f9b07c23b0c0028bdf1e1a01dc7cb80571f3a30fc39d87410ece1e143e3813f094a04c408381091e7e3d5426588fc827f3e7400280030ae258dc27a8f3f098e041c0a88f9f20b604fa092c07708b604941f5413f9eaa265c7b2412588b61b5c00140cf800615c406e812505e2119203bd23300ee0f6c7cd407780ee3c3401980cf070a000c2b88c3f0e8a1fdc00d840d08223e648228f05027e5a3c34381a50d123e820d2c571000237fc7c782db21d6033209fc001089611347cf8fa10aa6155c8f383d8803730fc3a287f70e821e1439e874901a20014001857108ca112c22684471f3e3e847cc905b240a3d547c7899700363d9203bc00517be3e6c1ee8ec301ba04943f8873f2c9201dc7bc90df169d033e00280030ae200040678f0d10522f7c06f8f9a824b00145ef8f9b000220a4001857101ba030a06fc00107ba3b0c06e80c30fe21cfc10e8076819f041c79f81091eaa072c03f805f1f3a000471e83dd07b63b0c7cd80d1187e033c39d81930ece3d9480288fd1f3e13140eb91fd019a3e8416391ce80230014001857107ea450488d8876800b000c0028f0d002206c41504011824a3e540028f0d03623d940d58f55038a000c0c7857101be3b0c06c801103e5037e1ef80031f2e11b40928f9506fe3e7403180051e1a06c47b281ab1eaa071403f804f031e000c0008e3d014a037c15c82b7265240647bc8f8d1f3e01141068bfb0fa207d439240df853615c471e8f8f01be07cc3c190d70f16))) (q (q (ReplayFast.packedGroup 6 0x68c8ca40b980063cb40d1800681630fbc04a80031e5a3e7406981c9033a15d400381f307c21e0c7ca90d717f6013a04acec301a2012202bcf9d00063cb421196d7208a4a741ed83df1f2a2fc476184ab01b63e3c1888f791d7616dc55940499f32015c1f68f9d00ae3e6c2b98ec30896000c796803500e21d143fb8465081a4ec427e8ec31f3a3e6c0018f2d006a01c439d87671d663cfc03687450fee15cc225804907d501b60018f2d03a607641a28f6480af3e740018f2d1d8600d4000805700da1204038873b0e821f3c3b387db0f8e3acc79f80951b420f6c7cb84c703be0b3a04ac00109023e740018f2d1f2a45442558bfb1f2e3c14822929d02de183c343800122ae0b1c3368fa108b219842e59605098a2af427b406d9c7a107a02bc0031e5a3b0c01a8057081a108c78681a300d9015e2b885391f3a000c7968ec3006a000404a806f0e761d043e787670f8e3acc79f80b11f2a12ac5fd84f509f63e5c2628f05208a0e34b0284fd0b4a018496e8f5500ae3d448f381fd1ec902c67ce8ec300063cb401a800107b63e5c26389d1237a3e8204acec3012a2d3c75d83db06223e5c78680b901623d5204ac5711f3a000c79680351f2a434c25580710e761d043e787c717f613ec7cb8f0508f22fc43018502811744fc0384015800e059400380031e5a00ec000806d187e2194206873b0e7a0a6c3e787732156022c7c780151eaa4cac2528243027a000c79680ff000204b416a80cd038605ca00acf8f0536000c796809502223e8409683db1f2e4b841be8015284e36aa096cfa1121636847cc8ae507064b82088c001027902567c7829b00b2000c796823f196208542df85bd23d2000c79680fb01fa454c79f862d03b205da045c29b00b2064a003c0070222016404a8ec301163e3c5a791770536064a045c09502660a6c761800700063cb404580ff1eaa051c7cd803b00da10342088f99070e3bf47cf812d061a3d9204ac0031e5a022c07e8f3f01fe3d540ec8f9b012a1a243478fa123d63e3a04acf9b000e022c0018f2d01fa3cfc1ee8f9708923e740ab8f65007604fc26a80948223051c04280011ef2044414d82a3054e06da088cf9b01ae000c796803b01121d2c86b80070222022c07e8f3f002a00040ab83dd1eca3e747cb8579237611241e481c919a23f9c7cf4111828e0444099c8651d85022e04583eb00063cb401d800702a2022c7618c3f0e7a42ac09084a510ca0a6c036840d028e3c140888059048616f40998f8f03270a7c8838f8c826718e4000955282230a6c042800102660844151408b800e0f747cd80071f3a05440018f2d00763e5c045840d022204843ae87650ee620440c98f9f098e15cc27a4193870e000c7968efd276210147aa84fd12f218847b2418d82ae3d92088cf9b01ae051c0a88007070e3e5c224808b02220634344868f1f423e3c16d9460831b3e6c7cb844901ae000c796803b08d21fc48d387ee822310347ce80010af215cc2768f651f3e462c77e82c71eaa055c088408b9f363e5c2248f9d01ae000c796803b0002022c04a874b0e9e435c3b087f7024211944d8857309da3d947cf83cd23161a3c66882db1f1d05467cd80d700063cb401d8f990822022c3a587610242001c0018f2d00763e6c7ce8f99082201b476180d701161d3c3fb844708ca13b49138656800f3e6c7ca80031e5a3e74509874b0ec2035c2559195002a001a0a3cf9b01ae000c796803b1f3a051c7ca84ab1426001c3a5801505d1051e3438f9b00063cb401d81471f3210442238094828f05447ce86871f36000c796803b028e3e7c2b9844b2d1e48ca0a3c1511f3a3e6c0c68f650af2051c919418d82a20e14919816d80063cb401d8c3f00da103477e810d821a3d520a8cf9d0d0e3e6c06b80031e5a00ec0428f970892025420684111f320e1c09f8f6502a23bf49d884051eaa1884761810d142d05467cd8f9708923e743438f9f0ae65a3c2348ec30fda3d140ab8f3e827f11240018f2d007602542088f99081a035c2bc82330fe61e140f9899703923d5477e8f9e82673b0c7bc8f8f16be273a096c0031e5a06742bb8146824b01f40018f2d000203f40e787d3262e0b1c3b4918f0e923dfc7b2410d8e7a1d240018f2d032e000489b91210341041ea21906481cf0dac06640bf80063cb40c880ff1f3a02fc8ca80e71d85033e0018f2d0eee45ba05fc0031e5a07148d28f9b01b226747ca901309fa3ae205cc4550ae2000c000808501723d948c78f9d058e131c05f80ad039e3cfc16f91211f1a3e3c14f81571d86285c39d879b0f9e46e414040bf9f3a01f405f80d522423e3a05fc4c708aa018c86c961321ae13f45fd90131f2902e603e845500c6000c79680010392034c0ce919b03e60b1c3c180cd0ed6076479f84cd262d02c60018f2d0ae2065c7ce808d80063cb407f8455098e26ec27e90131f2a017e5fd95cf2329015e9e7866507b21af42f3403f898e3e72002c00507ba00147cd8ec301ba000c79680350ae2000403887030e761d043a287670f0a1fdc01f8049089a46340668fa123ce19c400f82db1f1e2d3c3478af4809300042348dff0d123e3c2a88fa0807f3e742b880031e5a00fc7cf85911d66074c79f403f80063cb40f081d703ba3cfc7b28f55032230b200dc611158500468a0911b1f7100160018f2d1f2a) (ReplayFast.packedGroup 6 0x147cc800b089e3e5c223805c80cb063c061922c80bb0f7c7cd404f80ba036484f807680170794001816f1f3e00040058470802b03fc7aa400b802a3e7c0f18001001644947d68f8f1f1a0b440028f990c263e54345804f0e6217343eb40158016059406c80031e5a00d47cf81e30002002c89296930e7a1d240328f0d033a022400a82a280cb1cec3cd81e3000244947c6800520023f9c92d829b26de0b1c142400b9f3a3e7c0028f9900063cb40008f9b00be03842bc8f0d1fce3e840058ec3006a0044b49968f1f2a1cec3a2868d00a61e6c3fb8f8f01860294994831105363e347bc820d1e81002e7ce8f9b00023e7c7f38fa101c2002c7cb80051f320e0c34492e121ae1fc4119400b80023f9c7d081e3000a3e64066912505b23e347c7868d1262002a02fc0031e5a0674003405780021a3c3448f8f20623e82024c4fd081500eea1884cd00431dc43ec91c0800b012402b800500170f747ca4005800a063c02b838d0092002c7aa80211f3e07340018f2d01fe00ec7868f9d232a1d743b387731d6605d479f84fd0806108c7cd89a10319001602b803b1e1a012402380211f3e002c7aa8f9d00063cb400080a3084610a46fb8f9b1f2a15cc255805f09ea13ec26284c90df2001479f899b02ae06447b2405f80063cb407f8809100e42ac3b391951d660644032405780763c34024804700423e7c7ce80031e5a00047cb84c700ae028c206842308523e6c7ca8e4d2aea247a02bc0211f3e3e747cb84c71eda01240018f2d00163d5407f803b1e1a063c02f8f9508520f847cd8573162e26ea024c0211f3e002c7aa803b1e1a3e741f780011c7a3b0c024809501b603647cd8f8f1eca108c02b83111f2e02840c781b5011a474cb4040a1898e000c7968bdf15863e54255820f17f501960c68f3e8043008401d8f0d085a10ac4f4402180063cb40058f5501fe00ec7868f9d000201947ca80a1014e0294a96818f00423b0c8ca899d08061d7405684fd235502860018f2d00ca3e54021800b1eaa03fc03f803b1e1a000414d80a10042011c0288403080a3b0c7bc84fd0c1e017475c8f6523160b1c1458f8d041a0a0c3cf873f0e4e4504038837f1f36015c7cb40a180ca3e540018f2d00163d5407f803b1e1a3e7400080a3031e46543ae877301623d940da80a1080e13f40ba80ad03961d7c79f80b982ae3b0a058c0031e5a3e740058f5501fe46543b080ce814338f4952406580763c340008e3d26825b3495294ca802f44ec1ae400b80763c34000800b1f3e07740668017031e416c014801d0056028c05084d1085a0a247f382d91e164a5200bc0651f363e7401d8f0d00163e7c28a93b31f2a000c79684ab0086077400080cd01623cfc07e91950eba1d943cd87cf0f9a2d1c7cb90450f4a10341d080170c1e0b1c14a82871f1902c60058f9f00763c344b1925900763c340058f9f12c6069c7b28515021e4ecc7ca81dd000203340328f9b1f3a011c058840d085a02e426882951fce32ca05cc0031e5a12ac021837d071a0e847cb87c90fe226c2058c03b1e1a011c7ce80651f36002c7cf8963034e3d942bc8515021e4ecc7ca80031e5a12ac0ee80012a5a100c9d1840706fa3e5c7918aa90cf213142b7400b80ca3e6c01d8f0d1f3a0fbc0018f2d0ae6025405d80bf034e3d940e480b101c207cc3c1876b1d663cfc0ec810f00163e542148001019a02e4202400b81c215cc0e481f30f061d843bf80031e5a00048ca800b001a10f409d40bf817600ec78683ef00ca3e6c04a8f9d0ae614e40018f2d241210a42158f951bee12ac2c58a06817701947cd803b1e1a063c1f78095241210ac3c7864913d1025676180dd0091019601d8f0d000238f421180950a1e01940c780a328ea0084952840480cb025428b8e3d000200ec78680651f3e108c7ce80bb113207449048bdf1eca3b0c75a8f94817702542878003253a000401d8f0d08463e7479680cd0176028ca3a8bdf0c2200847ca8ac3080a12ac5a98a0e8177025471e800100763c340328f9f08463e741f781a7165a3d94058840501723b0c06c80488173011ca96802f05ce3cea058c57500063cb41be8387071a3e547cb84ab098e2aa204ace3d000200ec78680651f3e108c7ce80031e5a243c9d990450806069c7ca8f9706fa431c7b24065884614540ee8efd0a0e00842d580a50c7a24cc80c86790ad500ee7ce80031e5a0004042803b012a3d94069819d0162001c7cf80651eaa14540ee9013019a3e5425580b91e7e03f4ab591b30ae210348bd89dd0dde3bca05cc51512c6041c2038295242245ec757850c80cb02547b280031e5a06740038f9d01fe07140678761232a02fc7ca878120261dd4032409581763b0c61f810d01763b0c7ce80d71f2e30fc3a087c70e7a1eb439d87cf07de02547cf80031e5a145405c901322ca3e5426284ab06fe04b4a3c40d787de02ec04a8f9f1d86000c06b8f550222001c0c7896302d5044628a8587207a05aa06bc38d00063cb40cb816c817702ec1ef80bb07ba3e540428f9d00063cb40008f9b000e10540cb8f5503a2055c8c78f3f01ae3e7c9d187a50a2a35241b8856a81af035c22584c9024902ee05d8f9507c202e205dcf9d02ae3cfc7cb837f00063cb425580fd099604448e0947901764c5c3b487710f5a2044096c3a50be613da088c7d12156)) (q (ReplayFast.packedGroup 6 0x1394a048001208615941ef82c7003e2fd400a85cf05ce013a028cd5315b5013e07d8fd51f8e3d2c7ee8fd90106111c2558f3302ba04247b78f391751010e836907b0bbe006c5f8801f17ea050c01580291f9203ec262867d1ada58949fd8ac91f8e3d2c1ef80151fb212ac799815d02123dbc79c85791c0a04da01fc6530ca22b9a01ecf1500772aac2fc8ccc8037304c03d92f2802b34042fc8ab88023007c5fa8f070bf23502005ca95000f0d7c5364003818a0b6cb44400180163d94008840d00023e5400383db1f3600147cc84111e1a2e041c2805300123b0c0018f2d006a0374038873d2156063c5868f5501fe04842528439078500460048ec300063cb401a800700023e541ed8f9b01ba01c43a287f7000a3e642238f9d00163d9423284670ae63e7c0eb805680033e740018f2d00123b0c01a800b1eca00147cc8e3d070212ac0858f9b135a3de4000873d187e01d407a8f0d169e0144893831122d610d2000c0031e5a3e7425580091d8600147cc8381006a26b47bc800b1eca00043d690ab074210342098f0d0c22063c0d380152329002600383dd1f3a00247cd80051f32000c7968f9500860e0420784ab07421f7c3e287cb09fa1f0c3e385490c1e007c27d84f70ae21314095400987be001e0058f650012055c76180031e5a00d400d8011031e001c0028f991f2e0e0c031800b1eca020c71e819b131226d478687d92156069c3a28f5500ea439407f80db0e4a047c7c78229224e3de402882b88037002c7b28f9b0012006c06e80b8803700147cc80071f2e26243ec874500163d9400480031e5a439405c4011800e00247cb800b1eca00147cc80031e5a00447cd81571d8600d406e808a8023001c0058f65001200147cc8f970706000c796800102ae3b0c01a8f9d03363c344c489b517be1f543d68f950f8e247c255840d003613da003c00b1eca00240e98001000e081c7cb8f9d098e3e7c003800b1eca00240028f99089e15c42c38f9b0172002c7b280051f32000c796803501ba00440388f950e8a1fdc232840d08222e047864007807a3b0c0c784c500163d947cb80031f3a131c7cf803f003a3d7c100800b1eca00240e9800700ba3c347cd805300763e5201fc4c5007a3e5c01f818f00163d9400481d3000a013cb18814f25ba03ec03285290a3d01967ce84c71f3e3b0c0018f2d006a13140058f650ace459480f8f9b01ba01c439e90ab024213b42778ca2809f002c7b2800903a6131401e8f971f3a131c7cf803f1d86000c7968035031e00147cc838300c6020c0a0804f000e3c340d38f5501fe01747cd83e501ba0e240388907005d001e0058f650012074c0028f991f2e0e0c2278001000e30fc8b2856d0e7644dc27e871d0f864dbc1fc404f9f2e3e742638f9f031e13140058f650012074c0278f0d000e01762b683751fe5013e0058f651f2e3e742638f9f007a131400281a724fa147c8b283ea807f002c047403d80163d940ab80099f2e3cfc01f80091e7e00147cc8f97007a2622023c71d24ad00f60018f2d01fa00147cc8383089e00043e887d50fba40dc1fb943111fa3e7c7aa8fe706b24dba01dc00b1eca075c0028f9922821cec3e1803c8013000c7968f3f01fa00147cc8f97089e002c7b280011c7a10340278f9b00ba3e542098f0d00123b0c01d8f9f03ae161c2408047098a40a42b6901f138e3de4ade8ebb168616dc02fc01f15c5011e02191c10faa1f6481b874511de4c5a004c0031e5a03f40028f99089e002c7b2804724122c340c78f551f3a072c265919500121d7202ecf3f009e3e6c7cb805d1e1a05940028f9903ce3e7202ecf3f009e3e6c0028f991f2e113c0058f6500063cb471e8bdf034e3d540e5805d1f1e0f84761803501b63e74265807100121cea02ecbdf00a60ae4893404f881a000c79680fd000a3e647cb838300c6002c7b28083000210442078f0d1f2a014c5c09341161a063c7aa81cb009e038c7c782af056e3e747c68f79099640ec10691a0809f072c0018f2d01fa3e5c0058f65000a3e6402787690ed61dd48a78175058e13fc7cf81d72065013e0e580031e5a3e5c98b803f89963e72005c00b009e3e6c2bb80e1000a3e6422880031e5a00fc7ca80430702103c23287f10f9224747ce403f807e3e5c027805f1e1a002c7cd85770392000c796800107ba3b0c04480df00b900fe027805f1e1a002c7cd857701c207240028f9900020e0c01f8f951f3a131c03487d521ae1e143f88065234900fe0028f990706002c0278f9b0aee0384228840f08ca1fc401f90d700d101760c7922c809f3e740028f99010601747ca800b08a20724036804f1d86000c79684ab07020f7c5138f9680db002c04a806d011a3b0a01fc03f001502361ef803f1f2d01b6163800b011a000c79680011f3a3acc79f80cd000a3e640ec92c700d9025605780951d86000c796805d1f2a010c00580710e821f1c7ce857525ed02560028f9900ba3e541c0800b00063cb41ef8f97218e3e72046d0370e8202bc02e91111f2901767ce805d001607240018f2d0aea0594044c0352d26438ca0b405d80063cb40c7819d17be3c32005c0051f32002c22784471f2e3e6c02e83db1f2901767cf80051f32002c2298fa11f3a000c796805d1d8600d4b49873d0f5a0004255838107420fc475c8f5503ba01de17380cc80bb) (ReplayFast.packedGroup 6 0x2b6b0f909b057d000e365863f296e000a052c1850d3902569ab85c28007000c05289c480070254001863f03c615bc858869d0d4611fc8b64095a52614bc4de40038ab20254001925f0c7e1b2c80c40038ab618fc2ce86f3015a3fdc33880030d3902b62ad863f1f261a8c07795c6814f438434d40a58c7e1b2c05285870b0a1a8c34a869a814b18fc052863f0d961622052cd310d3502563658e5b0129028684a91072905025677f859f0d9602549f780c727610256a3e863f0b3e18cc15689ae81230d4c00d408f812a0244320808f014226f2048c6410a4e0ffc69687890f1a476c318880103121b043368627222a146404885d88143060c57d9594812b02541ff80a10a2a4eaa050c641011e02541ff80a105264eac05380a508e649a2053c6410ac6445438e869a814b023c04a83ff0a4e19049d583930142088c82c80a5221a56ec0f18d18814b023c04a83ff0c824eac0508293211d028614c956f2915025632085270e161adc1ac922e811f023c32085270e161adc4f1892d28aa3caa047c0950c82149c28a80a10e161ae404e81e306ba449404b8477011d006e00d80008143025428a8641064a078c1ae91252162025c16285272526521a04ac92d2756149c3208dd4811f190416082c52c220a348c0408d926e0d72045c7ab0b6612b203ad1e7105501c65c1824b14ed001603a8561011609342cf8a59049e001468693b11db5001652c8561011609342f18a77046e167c12786390df223dc1b78bf3068e2e0c1258353000901b62b0859f0c7201d45ea806d176e2f8425980712111022e307801e80eb007c52c856100ea19a4044c59f049e08dc11c96b5080200ba03ac52722d21582038c487160901b6036834900e101b6036801f16d62962038cbeb07763b6a036c07117d601b43668aa280e301b432291f480db14c43669021028901a6125800080cb5a8c470406381b64b8c01b912c807f00fc577405d81320b0202bc6ff19fd0146b078bae809f2ab485892a6808714a48cf403da10e568201dcd73146d006e0218bf48023004400495c120da006c8d485a3007609941a98eba80770044ade95c123520efc01d9179029a3b84a3e925e8077006c00891a90b461b04ade863f2b8251f40048a011d6e00ec882869b007a0ddc06693b52a3900f600d8009002218fcae091a90b4628046098eba80770f6c7d6865a803700448d486c12b7a0efc31f866920da45e400d8a5f00762be401e81431dc100f688286a3060a348a01dd06d15d619a4008947d2b7a570431f83bf075a1c346dd801b14be46a48bc85a300760f6c6d0847d1dc2196c0a5810f2c4242c48b1915d086e59c201dc70d2219006e334906d0075004683686690036004452f803b86c22a8200dc01b27fa41b4334947d00221c2401d864b015627fa01dd47d2b96006e008830920da19a400880091d6e351419d82f31d9209ec7c04015802a09f413c8ebe802b3b3413d8f82802341b400486471a6e59bc2ce825f0cd251f45c38ebb0cfe35b41b78c1280130044575866920da002400d83dd02c6056c0b093fb0b8659bc384952d0029006e0088aeb0cd241b49e685c90e1254b4004816302c207047984015838227fa004c01100f200242e485c307ba0052004c07900360044575866928fa41b4323952d0076177c5fa80090b8a1c8c35d85a10286502420283df0079002683680110076177c3238079003651f41ee83ad16d2002201dc01100f601e401d83e107ba16ec027900f04ba0b947f38b7309c6488ca25404f802201e401d83dd00f6013c6a2825b16e60332027ceed04c900ee2e295c50b461d44132401b802256f48d483dd077e00569fd814322f10046008801501de218a00ac011002a012c8bc93ef07c2360c00d91d5254d006e008863f002a012c8bc93ef07c21a6a008c0110b7e16f41d683bb076e005483d85df20da1b2c89c8c3700360854317807b07c20f7401d907b00c2002201dc62f268241ec02b803b02c61894004403b9ada2fd4025907b007605840988625299627940288d62807735b45fa803b1ac610249df89fe807700ec02784111e3a17447874057a0f60dbc004401ba0f600441db83ad002a30dc1ee85df20da006c4d793b107ba51bc8cb401b8012011c84240098612007c1a98bf505e600242e88fb2802341ec2ef8bf124a62fc483d85df20da00441ef807b20f64bcc00f835300ae2fd2008c6cb20da012c83d85df17e200548bc8d830b821c241f183d1005e43cc2c580ab00210056365906d20f6177c00a85bd0b7e006c03283dd1676012c02e814309c6018c6cf867d06a6015a032c3dd16762fd400f814309c6367c031d6cd0e15017601490f480af010c004405180a200ec027846108223104a4d8af4809f3ea42e88fe48087173c5de401b8d9600541ee85bd16760eec1db83e1005641ec2ef814300f6138ca04801b008654c409196b51ac1010e0ee8efd0c4e226a00dc5bf2219005683d85df20da16c45f8801b028601ec00f8bf5002a4fbc9fd902b07be010c0b4810902461a1c83d84c101f6131400485cf00ae017402788db1fb1017646d8fdc80af236c7b7404f81c215e427c880f100e202c41187670fe21834235824b081a27ac09c86110329010e1ef863f12b9005683d801b17e201ec0a1802b00523f2424e85df20da131402186ef0932))))) (q (q (q (ReplayFast.packedGroup 6 0x10647c8c3b06be2ecc27988910c024224529886b10d220d43fd87b9095212b402086af0916122482895ef277a082c3974137869241dc035801f026e17cc2fe8ca51ade32b209bc18b026e062c00f8d6f0be631820c5c6d10312007c1ce85f30bfa062c279908910d6530c41a87fb09520ca40028d6f1725062e6458d6f191d06260358675003e0d240b9818918ae312c58f8097188a13cc844804312fe31220c4c34920ee04fc035867502e606245b383490cea062c0c685f31969063633a801f069213cc84488691ffa063460a80431ef630420c6c4f3211221a47fe83490cea007cabd835f00862e720c5cb3f166a13cca5d85390a7a22ac59b4189803e05d66b78a2280d7007c0ba86f90b6201ac00f867502ee06242f985fd1941062600f867502ee0d7c46741779dba3d8a0bac6f90b62007c03581278be62642035c61d1ade18f401e401780d638540c18127002d05ce0b983650bfa05d4774800482eb05d414d951502ee0da41b280fb05360d84ac48e4f2b3d05de511801f1ade0d8462e417586ca1be400f85fd02fa047a0b9c29b137905be83d800082db0d8c447416b8a564aa40b5402d805a09020b5d0770161053e8eb82be829b007c83b8f30826b442c16240b1a8223cc204bc0b107a2025c94692b120ee2d947e440e782c20fb2058c097251a02c40a983e8816312448e28097251a4ac4058840709ce0e5c5bb40b18922025c958928d1c8e41dc8e2802d026a02c41208ed4805b00b40734135812e3f2404b8eeb238a0f446f040e78c7a16b40734097812e18f4366870b20ee471404b83ab077612447238525137218f4120821901cf0a3c07340978776124472386cd012e1bbc8d19077012e3f2c0b541159f8600ba04bc3ab029a045409a8b73075641dc8e280971d8e0a3420c87391dc904d62488e4720ee471494187091ad60d641aa828d247600ba08ac14d16e60eec2488e4720ee1b3408a86f31bf240d44d9856b26c22d9412041158776045494e84911c8e41dc1209487029d04560b69349029a425c09a815309c6011c08a4135829a05b483b83eb02de04d4271416f87761244723824107561b348808df116ed05b60a6849102de0554771816c82df2dcc1d584911c8e41dc04b9361253a15ac2719065204d05b61d583bb0d9a12442d786e9029a391c83b816102aa0faca2384e31f5a324c574414d829a0f541dd83db1d8a41b4574414da38a0f7478283ab03aa078c0ef8bf916ee059a04bd663029205b40a6831d012e1bdc24886cd22960f442d7416d873641dc0b5cac31e61053618e930b0b46433c9474097863a025a073c4030c65025e07386f709221b349469077012e0ef448a40e7a61616ac2d68ec6812f1bdc0a6817302da1274272816b1de200ac00e940907b605bc38286cd0e0e456c0ba84d10882025c9d38166812f1c1c3828ef10056134422081dd012e039a0bac16d02de1b348ad86b5029a1bdc24e914b02d63bc427281dd06b24bec12491ad0e3a22cc2b5416f829a12740b58ef10dee13940ee816f26c24a741b7900882df053424e816b02da1bdc0b984e522b6521c0a6849d22963bc4518802903ba3dc49c48175007a44840b741758c763b9a0b9c3dd281105b60b9801082d705ac0b681738d9616f45c6416d80520074120816b829a1bdc9c4849d09ca00a400e8a4100563b1c0b5815f0022456c008816d15d105be32482c5252a025c892416d8da605b40478cba82db1c74a8c416b8642053401486f728120f5495a41698b3a19ba0b2cdcd0e15055e1cf8a4f1a5d0546109907e829f35dc82640158d52522400a414bac3e522415f407180e22fca0a3c22f073a0cac3d987b510721aaa0a2c35f084d050e3008ef482830c0c339869c827f0d7c07d40c98b3e032465e8683153d04f6b5d8529080d04ee3849544811b060c04640d59e26038c06a8ea481a718fc36580d32b2904e62768d0681c30384686413798ca17fc548413389da1dea098c3991db502e605c840480c709dc031412d86422c6a095cd312d5504962d49224824318dc8e4411f800a2ffa088c2e70865043e2ce86cb0c8e34dc04a8f6b09360c741eb410d91ee441c79a410b87e655ec87794e4820f06bc82340a5a4ae029207fc59f049e21b48c083fd2d6903f65998c2e81f729bc07d8bdb01fe17fc5f040fb971e042c08389d701f62f74583859d003e2f8c8368d83146a042c1268107173e2f341f980fd17ca03fc5f08bbf158a1a94b2d40fd9f9603f4085cb8f13ae042c5ed80ff2be9042e4368b06820f29bc07f8be101f62f742ff81eb17b503fe58380fb17ba197c07d8bdd22ea03f600f8be281f703ec030938917c503ee07e80fb17c503f67e580fd0a7203ec5f18b0714de17e42fa8be117b641b478f86fd158a00ac35e808f03165ad46a340fd81f62f8c5838b7b17ca1b84840887f11021fec3de883f14de17e42fa824b167a2f845ed832f0d5a41b480b8f1f0dfa2efc02886bb27de368c1cc96b5209e093426586590ba903ee2fd8a6e81eb0dd41bb804e81c32eac8be40df86a601a206ecacf0001035e1818ea881a718dc365859f045a4f445aa40cf8112178a063caef007e2bca061c0c30aa90316068930120a9030e10281d5047502fe00f95a0815f2f5c5e480af174d02ee88e862c8173023c20540b18b3e262a057d65b0499) (q (ReplayFast.packedGroup 6 0x2d2050c6390b3e025405040b59f9616545eb40b3990e2f6204dc1f91ba1022e0fc8dcc81131bb437285f917e9021e3728a3281071b944ff408186ce266a03ec6e50dda2ba2036cd5721f21ffc3fc87e91026105c8f6845b0a7242e4798885116c6328a035c39d253e56b2020c5350c762eac9b98ecb013a026a007cba713c2021c588400d808201840b9860f008200342fe85f711f216940c988b100d619a404a810d001e020445f400f801e01f40358193010221fc0b98a450c9a3f84450406b83260034020800f00fa17dc47c85fd10fe05cc46c88f71056536c4c9400f8102229a006c081114e020403e887f02e601ac0418a452102193400680891fc201b2006c07d10d601047fa87bb02e6183c007800d016e02cc05a866110a61dac3c9825323e60cba044c0410be622da041c083010205cc0be88be81071a04040c07d10d605cc02085fb11f2020409f80831fea1804044899f132635bc00186df0c690226020806b00fa21ac04186011fea04fc0b985fb11f2169443f860f148a0d8432688b1126618bc46c88dd2c3e0bdc2ef86df1689020e09f804100fa21ac2fd88f902e6246c0ba82f7122e335448c40818082180c0408173008217ec47c88f7291e0012040c173008217ec79b88f880fb02040c6807d102a05cc0358041010603ec0b69077008623b404588f08107296c0b9407f819e22e203ec19100fa022440a806b00fe0624496817280ff020c03f8815247205cc4a188e506ce010c44a408980d6062c0358361119a2314041807f102a48e446b817306ce2834445407d80fa0204041807f102a064491c808902e601043348ac3008625ca044c40d00d60d7c40a817311ea0224097419386c201aa0c5c36111a101f63f2807d102a062c0b9806b06c20d8c4688043112d0646035835f11d106361af806a81030204035418b80d606261af812e82eb01042fd88f91ade007a03ec08300fa4a6a0b9c01f008104be03f8083025d032614880e1019104fe3018040825f23a491c88f080d7238c4928041003e01ac497886d06ce224a035c04100d617f449c406b808204bc449806b0a5e238c00f836511964a9409f809d128211e46ac413f80821c34035813f003e04bc449852f187104fe030804080d7010400f804100d624bc09ec061002d01ae471812f112621b44924041808201ac449812f86ce238a035c04106be05b2020c04100d62422054cf631d9e5ada035c04106be24f2020c06b008101b61b088a080830104036808186c22494462406d808224944714041a38601b4041807d008202047888359143101b603680a90522101a054c06d00822fa40bd83570d92101c86e90470dd61b9439c406d808201fc03e80810a52060c0de8ef9051207fa020c04100b7024c23d404180b6027c03f80830082190c745947b015204f40368947128a250c938853d1032206c4238885249242044a48911063a4a02036c12f00d904f6321809f00fe020c040886d027a3d5c15892a0825f01fc041807d025e25c40289239073a4a7a097c12f12520d7c478412f80fe020c03e92710a7a206440d87e9108e221420d9249073a255c8409281063a244a036c92f06be23d2020c05b013e01b40b9804100fe020c4c6897d129a04bc92590770fc653244b0404180b601b40b980930132027c020813f1255010603f808100824a0431e912905220c949568cb31eb242847f38f4f0aee3d6a020c0830082250c353894882e701fc0418987133e25dc938853d1032206c42388852102246c18e835d25020ac43f08f7b1f1223e2036c05b013e14a404c8043146a045424f806d0a3d010603f808300fa491402087e326c625d209bc903049d04be03f808300fa267c4be896f248a493c87d40a992820d7c486405b835e016a036cf05255a0e1c1f1406b81522d5a02dc0a923390106041807d010249dc92240178082016c00b842700da19d40b98c0510d601ac0978b1f03122c82097c8150cea007c1a4812f0086022c624412f902a007c1a481890086022c62d406b802e01b402d867518960624028401780b619d400f834902e6005c5b58b26802f0d24299806d00b6007c0b9801700d62c94849872102e241f2045d093026e3fba036c04100b6007c1a48173164601b40218c6a80db010402d8675188e13f4036842718b20664a068c0480db010402d867502e62c8c00f8b6b069101ae1a4801f0cea2daa02dc13f0692007c035867516d6016c1a4801f00d6005c29986cd02e601b4957808a80db01b414b88af077a5572036c35d00da1b14097408b82e2424ca24406d86ba0c8c457405b80d601040b9805b11920d2429986cd255e007a02dc34900d614cc36680410bfa501402d406b808219d4300806b09e22a941a4867502e62bfc2fe85f3003e0a44021806d281e21ac3fd848510d21b54045831306be0d745ce959701f501b665a865f196d01ae2fe86010be601b41ce817506be007c1a4804303120e740358a831a1256dc68841898daa0954277887a82eb05cc5a2873514a901b600f817300a2062c66a835f10d23ff455a806b02ea0622035c01f11ee197c036806a8317335c66d865f168106265a6817d169105d68748b40826f05c41f791288083007c2f98175008101ae1af85fd1801010682f8137031201ac020839d06be2eca020c5b1147a04fc02086011511) (ReplayFast.packedGroup 6 0x1fec40a882f095a0e644418487003e18ec0c340f980ae022437880170222038424386cf0df621ac3fd84ad07320502070c01f01c21b940a5801b29ce047a00dc0f90035052e00f80e10d662f3c1b38d35143504463788089003e18ec070801700ae1bbc36781110df621ac43887fb102a20bc0a58a43095a0e640b68187930a07bc12c416d8de2022400b80b482971b3c376805701121bec43587fb003e03843778141073243e482785f71a11044604486f1003e038402b86ef0d9e1bec43587fb19c20e6408881419db60222088c0171105035e35d80d681fb165c2cd8d6681c31aec35e87990e2e49e2044c6e50112038408f811101fa03e45f640fd8dca03f453c41118dca1bb45fa8a790bea05b45f640e18dca1bb45fa808901bf17e453c40d78e3224ca044c6e501be035c0448ada81af035c37295a081af037c372811101c2037c06b86e50dda2fd437886ef0d9e1afc03f871b19c605042fc8af08283193c2cd8141028b0c54426884b26ea17e46124141984630a44c08c1681c3037c34380d70dca050407083672a1a54420a0c6e502820d9c05595108283037c06b86e517560446044914481bf035c37280df1a02044408bc66b1fc2006a088c6e50012067a06fc0d70dca1bb45fa86f10dde1b3c0888681188234ac18a848501be35d42cd88610f7641aa06fc6e50de2310434086ed17ea2d4406f411181ae05b407cc6ef1ec2002206bc0d70dca518a06bc0f902221b9455c86ef158e0c5402b80d70dca1bb45fa85970d9e282a088c6e501fb1bb42fa8bf481f31b943768bf50de217d454640d795561b943598367154626da02bc6ed0dde1b9402b8fe901ae2fd407c85f11a5103e637286ef0de2035c60e86ed17ea03e407e823704ca037c77a40fd81f2191c37286ef0de2035c60e86ed17ea3bd41a9814b00d103e637295a101af1bbc37281450225015e37786f10d76015c00f801711ce18dc08291a927de006c0f480fe80af1bbc3728ef50de2035c0c486ed17ea03e402b821f01bd03e630780f9001205b207cc6ef0dca3bd43768bf50bea34a206bc6ef0dca035c6a6863f0de21bb4b3d80fc81af1b943768bf50bea2b6a051c4f1145902468419069004d013e1c58442808f08b45aa401da0da00440b6801d2712011c00890b502da1ce2023c01102da18fc34e917524ae004431f869d0d4605b49c4906d22ea011c8da947d17e2404c91883e114423af48e586fd02ce0c04a3540478eae18a44d740118d965014008859f00110046b118009032a109412740098282013c0088008803b000c85440118022405449a88a48023075c001856b0022075c00189352162081c350810f190900460eb80030ad9002602781410006191c00485d70ace023c78f801d146a028c06b925a80130024836804f00220d4c1a78f1e80230c741b6810f008e0dac0088aad030a1a82027c04f0022013c0878091014b00ac78f409184720504323913b0149013e04896230c8e02549d58d3701f206840c381170222013a08bd4b5022d068607c80910006262c6d186cb0a6e50120bcc2731de903e604886470b86588c1d6809522763c7c0bf835d05620a240bc80f881231b0c2ce86bb0d960e3c2ce814124ae1aec323869d060a23ec979801f0dfa02420a0c3730c8e0504027419d8d3a4b7c38f419b970a092c53c419785c21a120cac59f2d6a360a0c9cc7106be2f0a0c8c35f031505d62cf8174831b065400f418b831a319c548818b18ca45d42fc8c60831b06340cb801e831b0634633936518bd06360c6917518c106360c88c5e831706347e5818a831b06340c5cc67031631842fd8a90831b06340c98c5e831b31a40c68051033614fc8368c588337065c63186c9031a31a40c58c6113de274c74994dd1595065eacf819590da27ba0c9c18b18c206462fa8a90831b2a440c68c670006180462f418dab3e190c36489e513dd062e5c4818b18c6197c781418b8c1e45d400f8c6681fb3f2c1a98ef500022fd407e824b03133bec611417d819a45b467840a7814e1a720b6ccef003719ac5028f870b3e05f4689857f02da006a0bec9650d6219ac7c3859f0d96006c377945707820a5c8b9401b9a3a19ac50283531f0e45c47f889652c0a006c68e859f0df218fc1a988bd26d2287a0b6c9650d6219ac7c3859f0c7e1b2c377836f28ae1c7c16f909906a60d54831901b2a1205b480841758d960a4412780e12a4a43720b9c619209d05b6365895e801b00344934169801a408a045c08b1ce9051e38e90a8825f0e7411781470d5a1abc2dc865d09610436a42814a819f545c5fa40b7999e32fc65c92c5198902d6a788bce81670d7c5e84019816a02dc05980b50032033c7e586432a7103d6ab89606819f02cc05a8019019e3f2c69e8bc517ea17d456840cf81ea033c5a140f599de000c0b4863f01ea59ec7e58bf515a20d4c0348c288033043400c812f175605b400c810d025e038400f412f821a04bc33a8d3a825f04bc00f4019821a05ccaad812f2a5600644e0412f8df23dd468e821f0cea0d4c0974173821a2964365961702db3da4661410d821a5762097cc271a7201a4566410d803e3d8c05bd4e717a902d605980b5016e04340978a11027f21b400f412f81660434a7980b4821b02cc7e58d56819f167c5f89119276102de05980b706ca02d205bc0b32a7e))) (q (ReplayFast.packedGroup 6 0x9e03f827504e63632009c01302361ad435980a9205e179a009c6cb0d922ba406f807f0e0e1b2c35a86b30d921b3406e83d307aa03cc2f3802702aa057c0098e671bce3844048858d01fa39a2009c0df01ba0f4c079802702be055435a86b30bce0f5438386cb0d921b340098d991b023614048858d1b3603f67f480bb0aea13242fe8d1681231c1c17381e319d2051a009c0df01ba0f4c079802702be055435a86b30bce172c36580db04fa3a7c39d874321761e9c8f1809120ba036c03f87050582395c71c8de51c1e03acb4381c70026228c7f384c91cb1024614d82c921b60bf41bd8e0c804f1ad435985e70b9601fc3658d7f1b96373c6e38eab242a0b2c39d873d21761d2486d82531b9208240138091066e374c909836912d9009e03f8dcb05360ac40138f8524261034aea8dd281e701fc36585e12cce376c11e8d7f1b96373c166868b05363ffa06ec0f300c2037207cc5d117e903de2e58ae881e71ad435989f3062e17aa077c33d0d920d4a074c6cb0d9a0e1c20e83c281bf037c73680e180b201fc36586cd0e0a08f48069217078610c409a40df8d9608f46c7807f1cba0a6c36586c90d9a09f490a92d50e7a1d2406f806115c62ae41ce83671556215c4db809f1b5d037e36486cb25aa2ba435c86c90d9a2de40368677003d032601c80371c5502ee0828d28813b1b2c36486cd02263bd44f3822f020a347a03fc07f013a032205cc5eb15d1027607780f707d501fe35a870501724da405d885f019a03cc07480df00fe018436486cb007a1b3403686b914b901fe03f87070d961ad4382809d19ca08f4b028ac30f3a18ca06fc6b50e0a02e49b480bb1e52217c03f80dd19ca37a206ec6c90d964b5485c835f0556326a05cc01f017100ee36586c9007502e603f80c901de03dc074967f01ba0e3405c86cd0d921b2cad092d505360d9c82b8fe91a5217fc77a40dd80fe1c1c36586c90e0a110406e809d1e1208f411583a91c62388c6c38e2f1b4e09d42088aaa81bb1c1c38284410d921b2cad0829b25aa035c06f80dd1b2e22ec6db40df8d9242e206ec6cb0d92118456d85ff1a99035e36586c9198d032605d82d9019902fe1189288811f131435b808f229502c635a95ba80ff02c405f809d0e0a01fc35a86b705b246dc3b783fb11b6546a05fc0bb0d920d4c36586cd047a38a4115806d0e7102ee94390ea816301fc35b83d52cc101fe03f80a98d961b24574407f80fe4a1c3a9408f82a6056c045407f80fe02a404e86cb0d9208f41a996e5000238a413689a280ff02748f782d921c25aa488186cb02921b3438286b7014e547403f896728e23c9c047880307d902a604e80a905ae03bc18340a985ae0274133833b23de56e2044c86d0191021e04992f280830a44020408394524ee203fd0b520c62cc2036c01f00da1be4058836f00fe01b408b8003064605d44de407f80da167c31c947d0b8203fc4de406d80da01f437c803d003e000c31c859f0d962fc4a3e8095042e26bc88395251a6a4ec203ec01f10da23dc570406d803e000c33586370339015e02180a8803742c43218afd0199001603d8e768007000c00286b31cb6000c06b805700361bb4093907080af000c00286b30c72279400186bf00fe26f200dc0050036000c02b86390d661afc4f2807f0105015e00180050d66396c001807d0c6e1aec335862d000a01b41c3805680db01f4001800508f218dc33586ef0dda1aec316960507ca11e46ac80ef08f2356435d88e7077244ca02bc6bb0c6e19ac31680c30805006e00d8003803e000c37286ed00ae1a1c032801f28c6007c2f88bf480af001435980572016021a02bc6e50de2007c3768bf5000603f400280c300ae2fb45eb969f023e09345d383f300da1cac115800f26f901b623c8bf50c860d4c0cd80dc80af0014378801f0dca030c3768bf5000603f43778ce300ae1b3c04380891aea35a46208d2b1a863334685831507e65ae4036886123e2173c19a4089800a1acca2686e5003e000c05840878dca02fa001c0890dca0014001811f2aca1b94001811f1736021a044c089287e0012044c089000a1b9405d824d16e22e6c51540bb8dca001406180890dde338c3768bf50de21b3c06f859b0186051458e8b9b22690226372952680af567c02b818d000a015c5cd86e529bd015e37286ed00ae2fd467a85f51571015e46a8005003e0d2429786b3254a567a00dc0050d66396a002c00503160d7c04486e5000a1bc400b801f0dda2ec45d9801b0bee047a002c0890dda001434380bb2d46022437880170176220c02b80890de2005c07080bb0d9e1bec43588150ff61bbc08890f906be03e2088c08901760d9c00286870e1a0064376871b0bb502ee04486cf0dda015c00286fb10d61fec3778111090a17dc0c9400581c21bc40448017003e015c37780bb000a04c424281410036133a0a0c6ef090a2612002c01f000a006c5e78b910e36524a098c05701121bc400b80e101760d7c37886ef20961fec257811d026231f438d89f68263007c00d8c830e3627f205dc6cf090e02ec37d886b0ff6044609884ac8177121c00f86ef0dca1b3c37d886b0ff62054256888301f202ec31b835f023d02ee37786bb06be00145e0866b017503e66268c6f0a763cf47f740e18de2022400b80570dde1b3c08880e1090e03e437d886b10e2) (q (ReplayFast.packedGroup 6 0x65c15f4027801e01fc690401389de07e2007c013001e01fc05485cb0062009c0198d8d1c9638ecb4e87908067009c01880a90b96004c007807f0d961c14031823d252a0824019969d006a390c7389686806b1a3c3404033804e1a040078090804f004c013827d0069009e03f8013004e38ea018c00f00fe1b2c019823d042a442414d921700b200c47328d8d1b5a013472f4031806200cc10a921700b21b2c11e829b2212004c007803704e2390c6d48e3f009b105443740378062004c01ac0271b1100c60199109001e085490b805900aa00c4365823d0536004c03f8681006a0354048868f1c8636dc165806f018a1d0c3d39428806b01fc7328d8d1b5a397c0268072806702a42e58013001e01fc36586b50d661b243668705006a1a040318e651b1a389c71d8037041617ac019829b058a02c42bd875907a61cec2fe85b721763c5c5638e5f04a6014c05e83c31cce103427693b680c7004c01a8681001e018c048c68f1b2d018e00980350d02003c031868f1c85018e0548013006a1a0403180370b965a2c85d873b2441018e007805f8d1e38c201ac03500be361c1388e2280bf09dc135403580fe3634713826d1c7500ce05485cb0026003c03f86b50d6617ac75b868100661a3c6cb8e431c625a743d1968a80671b24365868100fe389c11585fd006a399a009c6cb0d922ba4007807f0e0e1b2c38280331cca017c109809102a208f472f84451b5a004c94a405f80be01fc0198d8d1c4e09ec340405f80fe00cc0078e650d1239ac2f083ea8067172c007803300be1a2c3478e990bc23a141f38063012301642c7406384fa01fcb4e86cb0d921c14718803710e63a347588db7058a0a9c463822a80bf00cc13e8680808b0d241ca80168067003c6cb868f00fe1c1c36587050d0209e46c382130b1e054411e8059088a35f494a8d910027587c20a806101ad003e03f8013001e0fa40198d8d1b32361c0778279006900ce00783e9002601fc0198e671c4e397c13d85b7006b1b2c36486cd15d22b8c55983d52dc100ce00783e90026011436586c90d9a036c13e806f0e7642ec019803515d2172c1ea8ef508da017c5718f1715560e74715968b1c7d017e364806106a6037a01ac0330026003c02280db04fa01bc3a1882307d21b2c35a86c90d9a1c1405485cb27f20f54340868b1c6e3a0c2db86090176007c236862f0c5a2b0c82282dd04024902019c013001e011406d827d00de1d0c41187a70e7642ec1f48e331cfe16dc0198e8f006a017c048868b1d3a384ca39860f00c6395a048c6cb0d9235a414e80611fe2395a02fc5cb27f2181c3458e9c806b004c71986cb0d92391457485cb2d1500ce0098e33001e39fc2db804501b609f4037873d0f5a1b2c35a86c90e0a0fbc9f583811b720e8c075840d090200cc0658b9500bd00ce3838c310199003e00983db01c203fc0078d99006a00cc747403580fe399c71986cb0d9a1c141c38eb1083a36840748803058a36e456181108067003c6cc807f1cce004c719803707b603dc743400f87b6038407f807f01e6003c05f8033019203647088ff301a239a2019c01300660f6ca23818f01d602fc00780f301c203fc01a803701ba03dc3a087850122026c07e8e8912d2385c10089e681fb3df428484808123063c07581b11c2e25a492d8e88806b063c07583db01fe38b407b80351b8a06c47058e9f0e821e1492d89691c6900ce05f800f01e6004c1ed8091019203f47168da7006603da07ec70500fe0b1436586cd22b61b2401b80dd0e7a1d2407b8db3054e1e5c0c790cb158627246e840f78d961b2407b8ba28193004c03f86cb0d923984713827b006e03dc43940bf801e03cc00983db01c203fc03f86cb0d921b34206846d08623d3404881c3017e3984713827b006e255443984c51fd217c405d40bf812209f405f8e2d1b4e113c01981691746255416685cb098e38dc8d68e34817f00dc06e873b0e7a1f0c3a493251b662e8c22783830b9617341fb93f71b79003e079801300fe003c206841d086238bc73180c91b69003e079801307b6038407f807f001e03aca238eb1031e38bc731803701ba1d043c28481019a15c480181c3282e3862007c6cb0d9a456c079801307b6038407f807f0d921c1416280fd21962b0c08b8e271b5a372c76c800f017e272208bc01315861c1403f82c50d961b2408b822b1b4d045e13e801315861b2478d41118c1e1b2c35986c90d9a018c15389c916de4f146e440fd812201fc0c780e91c5e398c6da827923fe43f43cb40e98e0e1b2c366838701d2200c08840f380260f6c07080ff0e0e1b2c36680f31b2a0e1c758841d01d2200c07e8111961e43b40e040ff8d6a1acc17285e5015103ce07983db0e0e03fc0759447090203348018c1a81ff03cc1ed8d930026361c03f8d8d0d961b246be80fd031e1e5c3a590d701ee58d207ecd8700fe36346be82a70e0a0b1436586cd22b61b248658ac3139235fa079c3db1b260e0c22780131b0e01fc6c680e1081a10c46be93250e961d1c86b87c325c258d41fb8d9d0b96183c89540ef9b0e16dc6c840e18d961ad435986c90171037e03f8b5f000238a4b458e5c81bb09dc44f40d180fe036c0488e611086131c0fc8dca819309dc8249324812301fc06d80d11b5901160648d91008a361a009c0e101be430c06f80ef0025) (ReplayFast.packedGroup 6 0x2c00990170032001c635818b0db6003c63d853f09da01147568d0721a2011e440839908b6201441d83e2808b002c00e80071906006432686530ca231fc64081eb1ea653a2007c0070016004c00785ed20cd004e05a8007001645d454a85f518fd001e1af800b000e2f3c00e8bd522ea004a01cc1332c0d00de328824c806b43a49619606800f001c2fa80b322ea002a019c0870e01002e01a800f0016355c00f8037053600cca954037806a00dc01c94f0806f00dc01a8d57003e003c4368bce806f00d46ab801f0016003c0198b58806b00346ab8045003e002c007913d002d002e01a800b006e180c6ab4037808e320c01b9602808f011405a803d001a355c31e800f13ca005a022c0611aad00e66ab8039001e295c069860316b900ee00689e48073355c00f803790da003a01ac01f1aad00ce2cf8046804f193432980ce80430034805400f801e0d9ca754013a9ee29b2007ca1113a90036006802702c61c1c01080130b26003c03f87050d3e1b2c35a86c90d9a2ba4ae18fe91dea17fc05d4013801e003403f86cb0d921c140094027801e003403f86cb0d921c14013801387be004a013c00f00fe1c1434f80330042003438386cb0d921b340138e791cba39b473996a9072a1a340ae811f02ca528c25585028067003c006807f0d961b2438283dd00271a740094021801e01fc382869d0d921b2c574800f1d3a01fc733868b001a1ad435985e720f638cc13c8680802727cc574400f801a003c01a86cb0d6e056c359803309ca058c383858d20f6004c35a86c90d9a00841ef85eb006e2fd405d85f51de90086006800f0e0a00d4365823d02c201fc0ad816320f6004c35a86b30d921b3435b86a32d522ba478b92d5229617ac1ee804500724b6401d811d1b8e00840bc8dca808b01fc38286cb006a003411e804b242e04d4383843b241200d4006804b242e1c14365823d00fe04d40728077001a003c0b08707236100e6007800d006a058c38286cb047a012c90b81610e0e01fc09a9209037641ec35986b50bd61adc0ad914b01ca403478289dd080622648f340358026003c03f86cb0d921c1401c80351c6600dc11588a9057d00d601c80350026003c006804d07c2056c0fc811b08c6011473d84cb1bd5013601a81f9098a00e408d800f07c600343838f25013a056c2314039806a004c00683df07ba00e40fc84c500a60ea4026405380fe1c1435186c90d9a12ac0228d0100be389a026c1f9098a01fc38286a300261b243668e3f1cbe39f4139868f1dea0e546d240458d961b2436684ab0b6e33d201cc07f0e0a1a8c36586c91cce00e47194035801e00d401040399d2a39fc34785b71ad100de72286b50d661b2474385eb01f10086010800c806b004c007800d00fe1c1c36586b30d921adc0ad81611b8a372c13c8ae30b6e373c1ee8f2509ce0272009c00f001a058c0098033801a01ec7f34013801e00cc009800d0d661adc0ad816109ca36fc6e18dd91bae13242ba9142804305846eb4013806a1c1c08d81bb031e00cc366806d0c9a01fc3658021002600dc7338e1d1d363a5407181c90896387c02881f30f0e1fdc232839d1a4e353a010c11b001a1b2c35986cd0d6e0f7c1f084e100c2005c96e81051be63c0470e8e9b1cfe1334ace8455004100d6019800f001a1acc35b8039006a0f7c27080450d9a01b432686cb069204146938a38808b1b2c36486cd1bae050c05d4035801e00e401986cd00da19340098035006e3a5470f805101f604746938a2e806f1b342558e9700a100d601c86cd001a1acc36486b71bae3a5c07d815b09ca0202009c6cd006a3a5c02880370026373a01cc161001900de366805109de003403f86cb0d661b2438286b707ba1a8c2708d150bfa02ea01ac07f0d961c147338e951c3e1a8c3478061008a352a019c7070b19003e007802780fe397400686c90d9a39d40138ef5013a09cc0b78e28804f003403f86cb0d661b2438286b7098a023c0458ae902a63b04351400f80fe39740078e730d1e22cc00687070b26162c076918b05ca00041398680801f22cc00686cb0d6a1acc36483df017200341f08e6d1cea01fc72e907b05ca38a47c882790b6e337436586c90d9a5b9a006c00d001e01fc38286a30d3a11f47f3400d801a009c007847d006601fc382869d237a08d41738aad03b600dc6f98e9b1cce3874743827d006a456201bc00d07d2003c013846f0e0e1adc28d93b10d961b348ad86b309c211e401981672196063c01b8df51bde377c6ee8ded0aea13fc7248d04806f01fcb3e910f1bfa38247018e9f006b3d1439d400d8066009c007807f0e0a0f6c34e803505ce00346f58e811cbe39fc0e784c901b609f455688a303b6040c700400d80fe1c1434e82e70d661adc272846f08f211f43838235155a070c0ed851b208a00347348de71cce38446fe8e63099215d4679400d88de1c1c35b851b208a00e435984e500fe1c1434e827d242a1cec3b380371be63a6c7478e0708a242fc006832d044a391201bc6cd08f21b2477a4035801e01fc382802708fa46f434e4033804e1acc35b8d9b006636046cc84e5099207e46bf800f0d961b24366847908de02ec08980a31b1e057c6c2857500a2345c0978cde8067363c6cd80270e0e1b340ac81551b3236142c68d7f0aea07e402884c70956364c1ed8d908063)))) (q (q (ReplayFast.packedGroup 6 0x190c001847900f242a4011803124ae1a7439c81db15620452018c6bb0d7e000c7698a5c80471bf435d917507be0f8400e900d072e4eac499864300061a5c01840038066008c00180330242444a019c3730065010e0478363026500ce1b88aac8007010c00180330e3e11e496886a105b2253a019c04300061c7423c803280873f2c8fb864302b900ce698871e803751a4ab38ce6801300240e2824502b500260e2808100120304004815b0086015400493970346006c2f181ab0b2e190c15f8303058602040e280b7006602646288e210e72411469f80ac8013190c02a801b057e0b0c0428303060a020406a8009035602c406980f5000e101c0ad809902760db48e68171032e060c1f9806a8277388439c86c31a7e44ec1c28a4a81eb4bcc710873906ae078c7db40d38162190c02a801b057e0c0c18281c501a64bcc71090a90d8a0d5c9d5852081a7056c0e280b100aa002406a81ab0b3202b41ae801b027601ea056c313063a02b40da40b18c86015400d82bf060a034a00dc05501620dcc1b8801b02b503060bb8f608163020402a81c5016206540da9397034606ac2cb82270db203041af814303160e742dc815b1066010c7fe81650e2503062cb818901f616e40ad883300863ff47bd80068163056c02a86432246020411380d5001206ac00380b102e2065c0c18487118502c60ad8055036e0d74058809904ad02de1929074816300241918240815b001c0bc816d02ae4d32040c00f02b501560568055052200240d5830501aa09fc32180d30102068c0cf86d90181020602a830525e606dc02a82af06b2056c0dc8291001206f42998355038a09fc06a81ab0a52101c321830501a602dc05880070e720d4c27580810312354407a40b7800e046c36780c10dea1bcc1a984eb02f2585405b40c1834603040cf40d386e605f2056c359036e47ec0ad405582b60a44004828d036e190c02a82c501264bcc32180ad06a63e8c0d240558562090402a80d2838b190c0e141b783aa42c40db40f586be054403e818b0286013c11780f4838700ec0ad41b78c861a8c75e869c8307060c0a141b581d206ce1af80fe8363190c24741818302001a0c1c35f028d020e2498183010504be482800681ab3b5c0974017802e03520d7c0171e3106ae00b9554804f005c01341a7802e2de20d2c017170d02de00b80b682af005c0ab40af802e02ba0d1c01717e9068600b8b6c833f005c5a5419d802e428a0cdc0171ae5066600b90b8832f005c860418f802e328a0c6c01713fd062600b969e830f005c6764179802e1ea20bac0171a8105be00b8d6c82db005c51f4169802e2c4a0b2c01716b5057600b95a082b7005c7984159802e34aa0aac0171a2d054e00b8bc882a3005c648414f802e32aa0a5c0171971052600b8c16828f005c5d34145802e32fa0a1c01718a9050600b8ccc827f005c662413d802e26da09bc017148d04ce00b8b988263005c5dc412f802e32a2093c017181d047600b8ada822f005c57c4111802e2dd2082c0171ab5040e00b8c2e81ff005c65740fd802e35ea07cc017199d03de00b8d2e81e7005c6af40ef802e310a075c0171a0503a600b8c0281cb005c62040e3802e2aaa06dc017158d028600b8b108123005c52f408f802e2782045c01714f101f600b8aa080db005c6804061802e256a020c733161e3f6a01bc017180600dc08f402d965a001a00fc493000d005e045801f002e01b4299808f00fa007c045801700da14cc04786f92ac200f200bc01f01160244016801f002e19a4045886d014100b600f80170cd2022c43680e2802f005c030808b003e0a4490f802d0606388402180410d86093c49993b1208a1a5c1f1402d852218f49b9937b00ba010c0164017802e41c2045d411137a036c00f8f69282101be037824f260e093c148808a81c714a40c180e1837e464a06dc195003d005e0308349003e036c05c801681bf146400340dd91be001a06dc13d137a14bc00f85fd011e296206ccbe701af0d7c64a40d5988230f4ab18c1681a7525416040d1891a3ab4080887f02e2205456a9128819f4f5400340cb82fe0a4409b824f0c6201742d284e881930d7c02740a38bea2fda040cfc51f7e13fc7ae4057892a169c040404f9716015c639804f01962bdc32180c9188e0d9c4f880a30076001c63683f31f9631e429e89d322ea064a02bc04f019600746378af70c86032462391750326165c5c5836713e2028c01d805705223a2c003819918da31e40c5853d0db20e74479864d0e1e21fc41a83270b71032e0658c6f18ea17fc54940cb95ee032c4368aba81972aec6398c7515ee0324623804f019631b406780072ac63f2c63c40cf946a2eec6c140cb95ee191c5ab804e81932e2c1b283671646003c4f8404f98ee4bbc58a8b23171631dc1b3813f13e10036006804e818b00340a740bf801a157a05ec00d205902ee00692a48173003453040b5801a52da059c00d1f8102c600688d2815300349d240a3801a4f4204ec00d1545026e00690bc8123003469a408f801a4aba045c00d2a490206006834280ff0034b0b407b801a501203bc00d212101ce006918880df00343634063876a55748fc86491379017e0068e6e80a70034360908a809b00343854045823650b200cc043000d004e0c18006801f0034b5b400b801a5132003c00b20da) (q (ReplayFast.packedGroup 6 0xf6004817100d2017c18e853d02964c7440d888503421bd401e80d50b4a01ba01ec03d0e2902461f992712a0a56b40aa907700a1023e07c80eb033a02ba034c0ff00230d7c021400181220004008886d01aa2eac034407d83320d7c32880fe80d3010c059819906be03fc03e9551015a013a02dc1a301660d7c06080fe804b0d740f192da80030dbc1a980010c8e016c1628647002202444368bab012a00ec02180d5265e060c1af83f3029e25440a8400181220004323803b1756004443680d5008608dc012836b012a0d4c0d380b1011e068c1328068804b024400086470076010c43680d517560254012836f01630d4c1af814302a20fcc7e9853b079e013a047c0e50292049c081846107e60be47e7932f1f69009611b80430346098c1b78353034e01a41af8126800300443238001073214e401d804310da03545d5802501660fcc0cc819723da20640c787e910a1000643680d5016a191c02180110002024c9bf81a306e2023a000c0b510da2eac04a86470076010c06a80110162000205acbab008602ce1af814280030fcc00040b186de0d4a000c5c70c8e3c54286932f09024dfc1318fb501e200047688271034d024604292a8811f14e42b2808f0c9e0d7c0a7408f8b36198c064407780260214047406386be054201ec1410ca203e201bc03722ea02c201bc3bb016a00f40d580770162018c2ae80370bfe069a03bc0b50331018e05a83bb035602c422d839907c2018c1de83db26661434610932f09025a0c0488077020a05040ac80b30a760ce406a85a5017a1af424b84b71f16334c2f5963d024a066c340894b1d4209ec77b40bd80c6050429d833901aa0acc09b8369208e0442059c063016a02c41ed8091017a004c00f8083097a02c405a806307b60ef41d58091017a042403b84812d064cbc0ba913b208e02cc6d090a901ad02f6041801f01ba023499a96731b41024604b9077031901de05a83db00c6308499983bd07c202c403b84b5096e3e2c0928e2502cd01de1dd81ab0bfe036c05a8063265e0eec1ed83ab077a06ac05883990122020c25e80df017a368406b808d069604243769185005e01dc2f540bd810617fc03193332ce602f499a8e2501ae0fbc0d7811710a214fc3f1861b1ffa1a2c75640df877606ac2ff811c812306ac0318481265e4ccc22d943901be03540d585ff2d060acc823809081bf018c0d7859929a60fcc19c95510fc614ec42280f31242185206bc08301bd02d6128815a816302c405080b50006067c1dd81aa816b02c41dd8ae8812302441b4813c81430eec05080b1034606ac2fa807c814302c4386835f006e0d8405040b1816a02c406b80f506c63a4456f85f515b903d607a8b93087e3a2ca1e40f58bea09144c18a6481af02c400e8e9104b102c605a80b1065a018c999850d27b102c606b80f527120eec05840f5a712035c00e8e91139629f42fa8c0681d32a0c2fa8c1e81af3a4421f40c3803e020c25e40b5877602d406180c7818e034e5f385f914e1031e2ff85f114e5030e23c8beb0d0217d45f940b588f202d4af680d70bf2486a05ac0b506be17c42ff8a9a816b0d7c65085f50d0102c605885f90bea30d2058c6810be22a1a057c487200d026e27e856e812b13f420340078a36001a047c51d000d023628f80068117127c00340898942001a042c529000d020e29280068103148c00340798db61f02035c639011101961af83b080af000c88640558b96031a01fc70d007d010e0ad800f00aa035401b8003023e051c02181ab00d603ec23080650102193402b800700f205340a9853b06720e64aae815a80f3051c06a800707e6047c23081310312121c96694d302a61f8c4098a4d0a01015e01b80572b46056a02bc07902a601ac07d80430356051c01b8003023e015c09881892599015e01b80650102193402a815b09261bb44f184051e0a015a040c0370006047c0a3806b01f6015406a80430356166403c8319109e1fac4288399031205340a989812562001a03cc03700ca1bb40a3805501aa0fbc1f9800702660d8c0478bbb13c614a404686c5009a0ad4146809b025228ea032c0370006010c032406b808600dc0018065006e01ac33d895302b501ae01b8055008606ac0e18709028e030c00390d52722054c1b883730a72123406680af102e056c3fe900312d6046c67b84b10261010e323804300d6068c03c864d0c8e051cad580370006047c23085710dda022c2ce8647015a4ff42f385e50226430cb658fd680f3191c03c804381f600ec0214079806e000c08f814708c215c403581a30b3a191c02a80d502d21a4442d87e50ff6056c03c800729a60e64b114079ab46020c0a980b1026101ae0458037000617e408f403780f24b5c07480850012047c0358055006e015406a859d023e051c323810f02a6020405a9551000d02060a98647012a34dc07d808108c2434400381132166414a035c06b011503061f9908c8163044c0b94085a87e0212056c5f9021e068a042c009023e03a407d808124d6001a040c08101aa21b40214081aac6051c96b8bab0085015602a80798012047a035c5f9034501560ad886d25ad00ce0a080f90a7e3ab443381a10c9a20ac06a4031804611bca968479137a03c438181610dfa1aec0118163037205ec5b080aa804741b49c4870301e245d437e81610d7a) (ReplayFast.packedGroup 6 0x49d4827406d801a12f2034d0eb0e71019e126835f193d018e02d84bc807f00fc5698a6480c3000c53d4031801a00241ec918d092a12ea000c0310001007600e800080bf445c000405ba556000202ac6fd0001014e374800080a31b9c0004049800241b46f4404386a20002020cfcb000100fe1af8982807b41b40004033a0e6004a016d389000100a68ba8000804b17d45c9402395062a142768a80804313b40c94017807e0154576400d80023f2c37e86eb0d7e1af42998709001a008c00b8031220a1a8c01083411c41005e00086fd0d7a008c00b800d003a391c35f8533004a2f7c0d881850041009600086fd0dce00246f4400d80021bf435e8533001a26f2011c5331379008600685310e12005c723802117be5abc3514021802e00341d58709058a14c47238d6b002e12e4858828d04c100367238083004a008400682408043000400480170a62008c9048bdf0041008e00087090a6200242959147058a4cbc010d1751bd1005e25d8709257a362c25f93b91c8e008443e8025002e4cbc09a92290589005e000802510fa020c38480090006008c8ba8ccb03625b6c34b86fd27161aec8068029005a005c137402d8bea0962014c00122ea0fa4812862d1aca000ca7c8bcb13da555c4fd40278e060002012d0170001008600084bf01ce1c0a00fc7af2859001e60d80068033191c00c801106660232000c00102b5006636080891b05005e0c985431aa90046202808c801b00a4191904d042a3ddcb1e4009812e41b40ae400781361632002c1e3013500060ae800506de003c00b800711fe005c83b800d000206ac0048599008600440094007802e41dc0068007000a0dcca1c8013000a0dc47f9853320ee0dcc004860f2872033400f80ed011a532c78283e6802f0014006837306e2000400480430006005c009808515820062006c00d0009001e0028007001b0dc44a94007800a002402180030002003400b8013010a001c016808b022a06fc02040178356060c1f9835f029e05440c58487073a21443f388370ffa51a419484b0801b00040d58009008641dc006812e8023032405983f306be1234093906102a10036006835f031e14ec027400d8b320d7c0938143009e0c541f986e323b1002600280030002035447b8ae8800b001400480b901a90026004800506b2004c0bd8171001600040d5860f001a0de439c964705c64dcc04a8011002e05ac0ab802107e601a432892b9214a0c6200bc5990536023c00b80218bfe038a00bc65107e60cfcaf18fbb1f623e9c2a385450316018417d9272802300140058011029d0036307800906ae0014009817b00160dac010816b0dee0034012806d090e005a006c52f0c92027c00680491a490096002802102d600040d585990012004c0b8808f0ca2060c1f995e3032d008602180c90012004c0b8835f2af203fa00bc00103561664004801302f605c4002800b0086065c1af807d094e578c0a183ef08ea091a004c0050042001400b802703c6002401286c506ba4acc1468053013500960028017004e078c012802b025a409a013c1e30a5e02640df8959004e080c97992b2804b001400580010a5e005c4e181e31b8214e400481ab022a009495983790d7e1b0c04d82e30086128c02d80d4804b035418e80bf06ba068c0b7827f21ce17c407e4017802e0acc0124027863a0d5439c82bc804b001410080050a5e06f404380050a5e06ec08d8959004e005c95990270d7e0c946ae8024804f001429781fb06da077c8d88959004e41bc08a40279c8200ac08d80050a5e256447f802582ae000400481ab02da00949408f230626010c32681b30e2221fc3d887fb10c20cac2da951f032d0096004816d02ae00140058001035603542cc802506262184021887f03320d7c95c80fe804b00040d580d50b3200240b68157000a002c1ae827f0086009430b94ad109603dcb0480ee804b01f406a40178d8a00141ae852f26a20ad40264009800a14bc9a780050a5e026400b80930011005e016800701160452004c0050086003c29789c31ff2005c0d9400580be00140428009009900660ff81bc801300240028085002601a400b82b506aa06f4a4081d50032458c03b401981aa0fbc84681a30dea02a4202401781aa0214009835d0d8a1afc361831d011a001c1f78f05004a236c84682e30bde068a004c019000b00240cc805f00d2001400081ab004e03543288017027e0fccaa8831902aa212c83b88370ffa061c02894692a3e0ca4021401781aa194400081ab0b3214f4ab18033028a41dc0a58487002e09fc87340178a7a1a1c1ae8313063a4d3436e80168067558c343848d0db600cc43f884910c226fcb2c402780d2001431e829122524a0401386c3063a24cc021806705ce236c031838d28960344a0980c8800b001408e80010012001408285ff03550016004817100d200040d58005008600f406a859900be035429e80170dba0c5403795630ca248fc080887f028a205483b931d029501be0a083f323e201e4243815920ee01b201ec00900be010c002806902f60d7c0a180910e72041a002c03d00de01a4004881b110a14f40bd8091033206b40d4956329de03540d1800500e902460cc80bb2ac60352037c03d001205c4034927101220fbc06a863d019500f6034853d001205c401e907700be051401990ef20f1))) (q (q (ReplayFast.packedGroup 6 0xa40024007805a0d7c53e4005801200140038027006e00440168041001e005c00c803f002a403400f8a8515122a0436c8012803f002436e835f0316004c54b40158022001401f8019008234dc11c80a50029006600289a2801f0014020800f00d6268a007c011005a010411e9197004500160048019005a0044007800d201a08f40038027006e001402085f906be10fc0c58c0919161b740094019801e0044006823d000a00dc01680410c9a0004328802300cd003e008800d047a009c002803706be003c3268651105617fc64b400f800e009c002835f001a003c2ff8c88801f00240138011006e0014007835f03161b74006900d047a01040178013803e004c0b8853d12024d52007c02706be00b400680050bfe301a006c0290012001c0138037000a0104007836506be17e40c58b2b191601ac64f836713f200345d58c4f2ac6021400c400f801e009c016835f1811003e2fc8004800f001c297805500a2001421f85f9007d001e00380270022003c954836700f1003e004805500e601445cd8201001e40340e08dab0112010a003c03d002201044de852f040203840038012804f01540288005018e00dc002802701f60154019824d00a200c41b0943f006a191c4d185f9161500d6026803b010227b4060843e8067001401380fb00aa0144018863900760192018ca650bf22e4a013c005004e00fc2fc807c805f17fc12c4027801215c40088037005a009c11e959f134e444c5f88059001a464a013c005005a009c53185f900522dfa015c17100264d5429e881b110a1c52013c009008200140088037004e007c0bf800d186e23542ff8a68803f413400f4027802200ac80685a11b05007e00a804b00b200f4014938a802b00b4017812305a602dc20c9136800b00b400f800501f60054013400d82e200ca002ccfd14b20044020803d0062080496082bb000a003200ac009003e00dc5cb8bb714b200541b192cb006a4b144ef81e5175a2e9200fca59002a01743404015805a007c00a8cfd1dbe004401b802d0082191c69b82390052016c5f98071000235c4189811902460b4c0bf948080b700443238029047234dc01b835f10da314c6508ca70232030404281810031005602f8cfc8023005452c8cfd00b6004402fcbab1dbd004602d801519fa296402f803700d22fac1268ba51f1259bc0088bf280d3016c00a8cfd14b2017c01b95ed06be3e24b378ca718a63284008c6c10b420304042801080b70054340805b00bb0d7c2fa80291941016e00a86810bea00a45f9401580b617fc02d801500da005401b805d06be01a4126865100b600b40378f8917562e6c6a2867f01f6021c04485f9019e558c5d0406f80ba0d7c01480d280d301a402f801480d317fc02d405d80b617fc02e405fa6f600b4020806880bb005402e805f04b22bac4f6405f802a017402d805f001e313202fcf89175617e4627401580b600dc016804120e226f4a3e80ab2bae0e54014865100be0f8433e801480bb016c02e806d84b23e242fc843e80bb016c02e85f900da322c7c4888280db00a45cd85f901b10176230803700b601742fc80638052325202ec00903164f341cc806f0089016e01b803f1346016c031835f153251f45d58b9b153a2a3c02e8a9680c729c4a3e8bab1736093453380fb00bb558c04280130031016e02d80290be22a6a02dc35f0be200a45394037806e010453d8c010bf200a45fb4037808229ec014835f195a17e46524031807633f2006c013010a06f2004c02900b60024044806c801300246f4800d00b600da013c027178d006e014800101b200046b2806300620004326805d0e1a10fc03f807b011600ec8fa808500360d7c1268ba101f6042c5d9401b9726327c6278c8b031608bc29e801a80c700044c8405d8c862642018c001005200c2024c4791f5e49b40438048806330241af8b7e80473cec31e829100c5007e9ce8c0c800300b402e801d003e19642e5864d007a173c2e6800100ee2a2c2fa8c328003007407485cb004617d461986370d3659ec7d7800100623e9461584ed1831008e54586370d3659ec7d780010062008c7d240778c6e00f4b02924700a90176016801f0ca64e7402e4031806201da02ec02d003e194c2e5870d0c9a302c6068637003a015435d96cf0105007e02e801f0ca62e5c00e8b910bea2992041c08b014d01761b0801f0cb2194c326832d0e1a093403280830c7a01941488933016e1b0c4818a5d05b20172041ca59003a18dc03f803b23ea41c4a8980fb160200d401e8b0280c701a494a401f8b9e0d7c1b2808d0b2e0c5432c86d90c9a0cc43dd873710c2221c241801f03161214022c03d009d007e19685cb0e1a0024006801f009e12ec11390e90142018c2c98b270106323200fc5970012003402780450b720e6425d84c30906046c4fa801e808b20cc41e91c70f6e0114061408d86ca1964329864d06be172c386808d003a329c0358b2e811b0cb43868c99192e2ca4045c63712660a4404186c10d861aec0c280c481074dec49982910e721b0c7bb4063801a020c03140279826009a044c161004d021e0b180268107057c013406f89da01ba03cc07913ee26a42fa802913f101f6014843e80f30d7c4d289d9005217d44ed4043804e010c609938a806f00dc25d4077806e0fa2008c013002101d6042807a80df) (ReplayFast.packedGroup 4 0x27e2001c063000300b400b8003001a0004003801900220024644818b09da0112008c00b0009000e00380190022005c000800d180e092c2e580050006190c03a872b007a32740868c89199614f47d540198032003600e800d002100660008258802f0d7c00940118002004c002801d2435001e4d18001002241c2000c009002606442fa8013000e00042fa80168003165c009803d0002121406440018002586c45a401780c2001200ac01d0009004e00a8013000a000c53d802914e6000400b83630e56269200bc009002a00140018a7b007a29ac36d8a6901f613b400c4015802a005c008802917cd005e007801701f6172c00a801117d600b423c812b11b6012200bc0090b96005c00a801117620014001803d17de2f0468d80010033434429f8ead008e04e200bc017001200540028055003a014c5d88bc109da03ec0058258802f005400b8011161100560028029002a004c2fa8b38802b00a40098643002a11e41ca806500ad005601480030146015436786bb0d7e00b400180fb007a006400a824c803300242d8801b0052004c00f801903da17d4a568bb313b609fc015835c803f17d40048021176500662d8801b00521fd403a85f5087d005e1b0801394ca00440094015ad9e2972009cb9114ca00a40124011803a0032007c687000b)) (q (ReplayFast.packedGroup 1 0x14004803d009e000c00380410316000400586430052313c64580391949002e01480011321001e000801300523284003800b2879001e000801306ce) (ReplayFast.packedGroup 0 0xa801306be00a4000843f000a02740014005801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43548 : (runProg 6 (evenMask 217) (s43548,get4 s43548 0) p43548).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h69 h76 h84 h90 h93 h95 h96 h100 h103 h108 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s43548 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3713,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u76 Z797 76),(R Z4990 u96 96),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1914,(R Z5416 u90 90),Z1914,Z1914⟩,⟨(R u52 Z2681 52),Z6262,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3883,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1044 u29 29),(R Z5092 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2080 u103 103),(R Z5628 u96 96),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R Z2875 u103 103),Z6618,(R Z2875 u103 103),(R Z2875 u103 103)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4301 u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1207,(R Z5198 u90 90),Z1207,Z1207⟩,⟨(R (R Z2316 u46 46) u61 61),Z5786,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6927,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z632,Z4651,Z632,Z632⟩,⟨(R u1 Z1666 1),(R Z5323 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5962,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3470,(R Z7512 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3753,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),Z5033,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1953,Z5478,Z1953,Z1953⟩,⟨Z2751,Z6346,Z2751,Z2751⟩⟩,⟨⟨(R Z294 u69 69),(R Z4123 u84 84),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u30 Z1081 30),(R (R Z5125 u84 84) u96 96),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u121 Z2128 121),(R Z5644 u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6715,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4430 u96 96),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1277 121),(R Z5237 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2347 u125 125),Z5806,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3317,Z7054,Z3317,Z3317⟩⟩,⟨⟨(R u30 Z666 30),Z4730,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R Z1734 u36 36),(R Z5368 u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2541 121),Z6034,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3524,(R Z7596 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3795,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5051,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1974,Z5506,Z1974,Z1974⟩,⟨(R u126 Z2812 126),Z6422,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4189 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1126 u94 94),(R Z5159 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2187,Z5732,Z2187,Z2187⟩,⟨(R u121 Z2961 121),Z6807,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4467 u96 96),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1375,Z5268,Z1375,Z1375⟩,⟨Z2411,Z5832,Z2411,Z2411⟩,⟨Z3355,(R Z7223 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R Z704 u94 94),Z4929,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1757,(R Z5384 u90 90),Z1757,Z1757⟩,⟨(R Z2607 u116 116),Z6106,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3613,(R Z7743 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z964 u84 84),(R Z5072 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2044,(R Z5612 u96 96),Z2044,Z2044⟩,⟨Z2848,Z6506,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4262 u90 90) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),(R Z5180 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2236 u108 108),Z5761,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u57 Z3033 57),Z6889,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z586 76),Z4587,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5293,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2440,Z5854,Z2440,Z2440⟩,⟨Z3415,(R Z7401 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z749 71),(R Z4950 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1857 100),(R Z5400 u90 90),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2658,Z6178,Z2658,Z2658⟩,⟨Z3670,(R Z7812 u108 108),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3726,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,Z5015,Z811,Z811⟩,⟨(R Z1922 u69 69),(R Z5438 u96 96),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u52 (R Z2690 u36 36) 52),Z6282,(R u52 (R Z2690 u36 36) 52),(R u52 (R Z2690 u36 36) 52)⟩⟩,⟨⟨Z268,(R Z4050 u84 84),Z268,Z268⟩,⟨(R u93 Z1051 93),(R Z5097 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u57 Z2091 57),(R Z5632 u96 96),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u52 Z2884 52),Z6642,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4307 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5202 u90 90),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2323,Z5791,Z2323,Z2323⟩,⟨(R u126 Z3207 126),Z6932,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u93 Z641 93),Z4666,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u65 Z1694 65),(R (R Z5342 u90 90) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2495,Z5978,Z2495,Z2495⟩,⟨Z3489,(R (R Z7527 u28 28) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z866,Z5038,Z866,Z866⟩,⟨Z1957,Z5486,Z1957,Z1957⟩,⟨Z2761,(R Z6362 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4138 u84 84) u96 96),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u30 Z1090 30),(R Z5143 u84 84),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2145,(R Z5648 u96 96),Z2145,Z2145⟩,⟨(R u57 Z2941 57),Z6733,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4439 u96 96),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u30 Z1305 30),(R Z5241 u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u126 Z2384 126),Z5812,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3322,Z7079,Z3322,Z3322⟩⟩,⟨⟨Z682,(R (R Z4908 u84 84) u96 96),Z682,Z682⟩,⟨(R u100 Z1739 100),(R Z5372 u90 90),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2548 121),Z6050,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3551,Z7626,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3803,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z924,Z5055,Z924,Z924⟩,⟨(R u7 Z1984 7),(R Z5600 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2818 126),Z6446,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4202 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),(R Z5164 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2196,Z5744,Z2196,Z2196⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6829 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z529 76),Z4539,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u95 Z1384 95),Z5274,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2422,Z5838,Z2422,Z2422⟩,⟨Z3373,(R Z7254 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z714 7),Z4935,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1788 u36 36),(R Z5388 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2612 u116 116),Z6122,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3635,(R (R Z7750 u28 28) u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,(R (R Z5078 u84 84) u90 90),Z969,Z969⟩,⟨(R Z2055 u36 36),(R Z5616 u96 96),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2852,Z6522,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z363 71),(R Z4275 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,(R Z5184 u84 84),Z1182,Z1182⟩,⟨(R Z2240 u108 108),Z5770,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u121 Z3047 121),Z6894,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4602,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5297,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2449 u103 103),Z5860,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3424,(R Z7446 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z762,Z4960,Z762,Z762⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z5404 u90 90),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R Z2662 u116 116),(R Z6194 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3675,(R Z7837 u108 108),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3732,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z828 1),Z5020,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1928,Z5456,Z1928,Z1928⟩,⟨Z2732,Z6306,Z2732,Z2732⟩⟩,⟨⟨Z286,(R Z4070 u96 96),Z286,Z286⟩,⟨(R u93 Z1058 93),(R (R Z5117 u84 84) u96 96),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u121 Z2112 121),(R Z5636 u96 96),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6662,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4327,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5206 u90 90),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2332,Z5797,Z2332,Z2332⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z6976,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z653,Z4683,Z653,Z653⟩,⟨(R u65 Z1701 65),(R (R Z5346 u90 90) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2505 u108 108) u128 128),Z5998,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3500,Z7581,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨Z882,Z5042,Z882,Z882⟩,⟨Z1963,Z5494,Z1963,Z1963⟩,⟨(R Z2769 u125 125),Z6382,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4159 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1108,(R Z5150 u84 84),Z1108,Z1108⟩,⟨(R (R Z2161 u46 46) u58 58),Z5708,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6764,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4450 u96 96),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5245 u96 96),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u126 Z2391 126),Z5817,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3326,(R Z7134 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z689,(R Z4915 u84 84),Z689,Z689⟩,⟨Z1744,(R Z5376 u90 90),Z1744,Z1744⟩,⟨Z2560,Z6070,Z2560,Z2560⟩,⟨Z3564,Z7677,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3818,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z938,(R Z5062 u84 84),Z938,Z938⟩,⟨(R u7 Z1992 7),(R Z5604 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2827,Z6466,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z335 7),Z4215,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),(R Z5170 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2212,Z5753,Z2212,Z2212⟩,⟨(R u57 Z3019 57),(R Z6842 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z573 76),Z4562,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u76 Z1430 76),Z5278,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2427,Z5844,Z2427,Z2427⟩,⟨Z3382,Z7306,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z733 71),(R Z4942 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1793 100),(R Z5392 u90 90),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u52 Z2623 52),Z6142,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3644,(R (R Z7755 u28 28) u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3863,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z976,(R (R Z5082 u84 84) u90 90),Z976,Z976⟩,⟨(R u100 Z2069 100),(R Z5620 u96 96),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2858,(R Z6546 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z367 71),(R Z4283 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1191,(R Z5188 u84 84),Z1191,Z1191⟩,⟨Z2248,Z5774,Z2248,Z2248⟩,⟨(R u121 Z3057 121),Z6898,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z599,Z4623,Z599,Z599⟩,⟨(R u95 (R u93 Z1594 93) 95),Z5308,(R u95 (R u93 Z1594 93) 95),(R u95 (R u93 Z1594 93) 95)⟩,⟨Z2454,Z5867,Z2454,Z2454⟩,⟨Z3430,Z7463,Z3430,Z3430⟩⟩,⟨⟨(R Z779 u12 12),(R Z4982 u96 96),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1873,(R Z5408 u90 90),Z1873,Z1873⟩,⟨(R u52 Z2667 52),Z6214,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3738,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),Z5029,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5467,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6326,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z290,Z4086,Z290,Z290⟩,⟨(R Z1072 u69 69),(R (R Z5121 u84 84) u96 96),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u121 Z2121 121),(R Z5640 u96 96),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2920,Z6686,Z2920,Z2920⟩⟩,⟨⟨Z436,Z4343,Z436,Z436⟩,⟨(R u57 Z1251 57),Z5214,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2342 u125 125),Z5801,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u95 Z3255 95),(R Z6996 u28 28),(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨(R u30 Z658 30),Z4706,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1712,(R (R Z5350 u90 90) u96 96),Z1712,Z1712⟩,⟨(R u57 Z2512 57),(R Z6014 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3506,(R Z7591 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3780,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z909,Z5046,Z909,Z909⟩,⟨Z1969,Z5501,Z1969,Z1969⟩,⟨(R u126 Z2803 126),Z6402,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4170 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1118,(R Z5155 u84 84),Z1118,Z1118⟩,⟨Z2180,Z5715,Z2180,Z2180⟩,⟨(R u121 Z2953 121),Z6795,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4459 u96 96),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u95 Z1368 95),Z5261,(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2401,Z5823,Z2401,Z2401⟩,⟨Z3341,Z7187,Z3341,Z3341⟩⟩,⟨⟨(R Z699 u94 94),(R Z4920 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 Z1751 100),(R Z5380 u90 90),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6086 u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3572,Z7715,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3825,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z943,(R Z5066 u84 84),Z943,Z943⟩,⟨(R u7 Z1997 7),(R Z5608 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2836,Z6482,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z339 7),Z4231,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5175 u84 84),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2232,Z5757,Z2232,Z2232⟩,⟨(R u57 Z3029 57),Z6885,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z578 76),Z4579,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u95 (R u93 Z1487 93) 95),Z5286,(R u95 (R u93 Z1487 93) 95),(R u95 (R u93 Z1487 93) 95)⟩,⟨Z2433,Z5848,Z2433,Z2433⟩,⟨Z3388,Z7338,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z742 71),(R Z4946 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1817 u103 103),(R Z5396 u90 90),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2652,Z6158,Z2652,Z2652⟩,⟨Z3651,(R Z7762 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3875,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u52 Z983 52),(R (R Z5086 u84 84) u90 90),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u100 Z2073 100),(R Z5624 u96 96),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2866,(R Z6566 u28 28),Z2866,Z2866⟩⟩,⟨⟨Z386,(R Z4295 u90 90),Z386,Z386⟩,⟨Z1200,(R Z5192 u84 84),Z1200,Z1200⟩,⟨(R (R Z2267 u12 12) u36 36),Z5780,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3071,Z6920,Z3071,Z3071⟩⟩,⟨⟨Z626,Z4642,Z626,Z626⟩,⟨(R (R u95 Z1604 95) u96 96),(R Z5318 u90 90),(R (R u95 Z1604 95) u96 96),(R (R u95 Z1604 95) u96 96)⟩,⟨Z2472,Z5871,Z2472,Z2472⟩,⟨Z3446,(R Z7491 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u76 Z785 76),(R Z4986 u96 96),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1897,(R Z5412 u90 90),Z1897,Z1897⟩,⟨(R u52 Z2673 52),Z6238,(R u52 Z2673 52),(R u52 Z2673 52)⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z799,Z5012,Z799,Z799⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5417 u90 90),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u52 Z2684 52),Z6266,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3884,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,(R Z5093 u84 84),Z1046,Z1046⟩,⟨Z2083,(R Z5629 u96 96),Z2083,Z2083⟩,⟨(R Z2876 u103 103),Z6626,(R Z2876 u103 103),(R Z2876 u103 103)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4302 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1212,(R Z5199 u90 90),Z1212,Z1212⟩,⟨(R (R Z2318 u46 46) u61 61),Z5788,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z6928 u108 108),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u93 Z635 93),Z4654,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u1 Z1672 1),(R Z5324 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2482,Z5966,Z2482,Z2482⟩,⟨Z3471,Z7521,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3754,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),Z5034,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1954,Z5479,Z1954,Z1954⟩,⟨Z2755,Z6350,Z2755,Z2755⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4126 u84 84) u90 90),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1082,(R (R Z5126 u84 84) u96 96),Z1082,Z1082⟩,⟨Z2131,(R Z5645 u96 96),Z2131,Z2131⟩,⟨(R (R Z2930 u116 116) u128 128),Z6716,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4434 u96 96),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5238 u96 96),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u126 Z2377 126),Z5808,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3318,Z7068,Z3318,Z3318⟩⟩,⟨⟨(R u30 Z669 30),(R Z4904 u84 84),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R Z1735 u36 36),(R Z5369 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2542 121),Z6038,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3545,Z7612,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z915 u90 90),Z5052,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1975,Z5508,Z1975,Z1975⟩,⟨(R u126 Z2813 126),Z6430,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4190 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1127 u94 94),(R Z5160 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2188 u108 108),Z5733,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u121 Z2962 121),(R Z6808 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z523 76),Z4523,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u95 Z1378 95),Z5269,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2413,Z5835,Z2413,Z2413⟩,⟨Z3357,Z7241,Z3357,Z3357⟩⟩,⟨⟨Z705,Z4931,Z705,Z705⟩,⟨Z1763,(R Z5385 u90 90),Z1763,Z1763⟩,⟨(R Z2608 u116 116),Z6110,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3620,(R (R Z7744 u28 28) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3837,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z966 u84 84),(R (R Z5073 u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2051 u36 36),(R Z5613 u96 96),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2849,Z6510,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4263 u90 90) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5181 u84 84),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R Z2237 u108 108),Z5766,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u57 Z3034 57),Z6890,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z589 76),Z4590,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5294,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2443,Z5855,Z2443,Z2443⟩,⟨Z3417,Z7412,Z3417,Z3417⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z4951 u90 90),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z5401 u90 90),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨Z2659,Z6182,Z2659,Z2659⟩,⟨Z3671,Z7822,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3727,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z814 1),Z5017,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z5439 u96 96),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u52 (R Z2691 u36 36) 52),Z6294,(R u52 (R Z2691 u36 36) 52),(R u52 (R Z2691 u36 36) 52)⟩⟩,⟨⟨Z269,Z4055,Z269,Z269⟩,⟨Z1053,(R Z5098 u84 84),Z1053,Z1053⟩,⟨(R u57 Z2093 57),(R Z5633 u96 96),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u52 Z2885 52),Z6650,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4310 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1231 u84 84),(R Z5203 u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2325,Z5793,Z2325,Z2325⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6953,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u93 Z644 93),Z4670,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u65 Z1695 65),(R (R Z5343 u90 90) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2501 u108 108) u128 128),Z5982,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3491,(R Z7528 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z5039,Z875,Z875⟩,⟨Z1959,Z5488,Z1959,Z1959⟩,⟨Z2764,Z6370,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z302 7),(R Z4147 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u30 Z1093 30),(R Z5146 u84 84),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2151,(R Z5650 u96 96),Z2151,Z2151⟩,⟨(R u57 Z2945 57),Z6735,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4443 u96 96),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5242 u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2386 126),Z5814,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3323,Z7096,Z3323,Z3323⟩⟩,⟨⟨Z683,(R Z4911 u84 84),Z683,Z683⟩,⟨(R u100 Z1740 100),(R Z5373 u90 90),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2550 121),Z6054,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3559,(R Z7627 u108 108),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3805,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z926,Z5056,Z926,Z926⟩,⟨(R u7 Z1986 7),(R Z5601 u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2821,Z6450,Z2821,Z2821⟩⟩,⟨⟨(R u71 Z330 71),(R Z4203 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),(R Z5165 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2198,Z5745,Z2198,Z2198⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6835 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z532,Z4543,Z532,Z532⟩,⟨(R u95 Z1386 95),Z5275,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2423,Z5840,Z2423,Z2423⟩,⟨Z3375,(R Z7256 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z716 7),(R Z4937 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1789 u36 36),(R Z5389 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2613,Z6126,Z2613,Z2613⟩,⟨Z3637,(R Z7751 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3859,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z971,(R (R Z5079 u84 84) u90 90),Z971,Z971⟩,⟨(R Z2056 u36 36),(R Z5617 u96 96),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2853,Z6530,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z364 71),(R Z4278 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1183,(R Z5185 u84 84),Z1183,Z1183⟩,⟨Z2241,Z5771,Z2241,Z2241⟩,⟨(R u121 Z3048 121),Z6895,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4614,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u95 (R u93 Z1590 93) 95),Z5300,(R u95 (R u93 Z1590 93) 95),(R u95 (R u93 Z1590 93) 95)⟩,⟨(R Z2451 u103 103),Z5863,(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3425,(R (R Z7449 u28 28) u108 108),Z3425,Z3425⟩⟩,⟨⟨Z773,Z4964,Z773,Z773⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z5405 u90 90),(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨(R Z2663 u116 116),Z6202,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3677,(R Z7843 u108 108),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3733,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),Z5021,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1931,Z5457,Z1931,Z1931⟩,⟨Z2735,(R Z6310 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z287,(R Z4071 u96 96),Z287,Z287⟩,⟨(R u93 Z1060 93),(R (R Z5118 u84 84) u96 96),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u121 Z2115 121),(R Z5637 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2907,Z6670,Z2907,Z2907⟩⟩,⟨⟨(R u65 Z428 65),Z4331,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R Z5207 u90 90),Z1235,Z1235⟩,⟨Z2334,Z5798,Z2334,Z2334⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z6987,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z654,Z4691,Z654,Z654⟩,⟨(R u65 Z1703 65),(R (R Z5347 u90 90) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2506 u108 108) u128 128),Z6002,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3501,(R Z7584 u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3775,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z885,Z5043,Z885,Z885⟩,⟨Z1965,Z5495,Z1965,Z1965⟩,⟨(R Z2770 u125 125),(R Z6386 u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4162 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1109,(R Z5151 u84 84),Z1109,Z1109⟩,⟨(R (R Z2162 u46 46) u58 58),Z5710,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2949 121),Z6779,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z493,(R Z4451 u96 96),Z493,Z493⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5246 u96 96),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u126 Z2393 126),Z5818,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3328,(R Z7136 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z691,(R Z4916 u84 84),Z691,Z691⟩,⟨Z1746,(R Z5377 u90 90),Z1746,Z1746⟩,⟨(R u52 Z2563 52),Z6074,(R u52 Z2563 52),(R u52 Z2563 52)⟩,⟨Z3568,(R Z7690 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3821,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z940,(R Z5063 u84 84),Z940,Z940⟩,⟨(R u7 Z1993 7),(R Z5605 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2830,Z6470,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z336 7),Z4221,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),(R Z5171 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2226,Z5754,Z2226,Z2226⟩,⟨(R u57 Z3020 57),(R (R Z6844 u28 28) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z574 76),Z4563,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5281,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2428,Z5845,Z2428,Z2428⟩,⟨Z3384,(R Z7310 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z736 71),(R Z4943 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1794 100),(R Z5393 u90 90),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2632,Z6146,Z2632,Z2632⟩,⟨Z3645,(R Z7756 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3864,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u52 Z977 52),(R (R Z5083 u84 84) u90 90),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z2070,(R Z5621 u96 96),Z2070,Z2070⟩,⟨Z2860,(R Z6550 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R u71 Z368 71),(R Z4290 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1193,(R Z5189 u84 84),Z1193,Z1193⟩,⟨Z2254,Z5776,Z2254,Z2254⟩,⟨(R u121 Z3058 121),Z6900,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z620 u29 29),Z4627,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u95 (R u93 Z1595 93) 95),Z5309,(R u95 (R u93 Z1595 93) 95),(R u95 (R u93 Z1595 93) 95)⟩,⟨Z2459,Z5868,Z2459,Z2459⟩,⟨Z3441,(R Z7464 u108 108),Z3441,Z3441⟩⟩,⟨⟨(R Z780 u12 12),(R Z4983 u96 96),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1879,(R Z5409 u90 90),Z1879,Z1879⟩,⟨(R u52 Z2668 52),(R Z6218 u108 108),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),Z5030,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5468,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6330,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z291,Z4111,Z291,Z291⟩,⟨Z1076,(R (R Z5122 u84 84) u96 96),Z1076,Z1076⟩,⟨(R u121 Z2123 121),(R Z5641 u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z6690 u108 108),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z440,Z4359,Z440,Z440⟩,⟨(R Z1256 u29 29),Z5215,(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨(R Z2344 u125 125),Z5802,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u95 Z3256 95),(R (R Z6997 u28 28) u108 108),(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R u30 Z660 30),Z4711,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1720,(R (R Z5351 u90 90) u96 96),Z1720,Z1720⟩,⟨(R u57 Z2518 57),Z6018,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3517,(R Z7592 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3782,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5048,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1971,Z5502,Z1971,Z1971⟩,⟨(R u126 Z2806 126),Z6406,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4182 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1121,(R Z5156 u84 84),Z1121,Z1121⟩,⟨(R Z2183 u108 108),Z5718,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u121 Z2955 121),(R Z6796 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4462 u96 96),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u95 Z1372 95),Z5264,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2402,Z5825,Z2402,Z2402⟩,⟨Z3351,Z7201,Z3351,Z3351⟩⟩,⟨⟨(R Z701 u94 94),(R Z4921 u90 90),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u100 Z1752 100),(R Z5381 u90 90),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2592,Z6090,Z2592,Z2592⟩,⟨Z3574,Z7722,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z87,Z3827,Z87,Z87⟩,⟨Z954,(R Z5067 u84 84),Z954,Z954⟩,⟨Z2030,(R Z5609 u96 96),Z2030,Z2030⟩,⟨Z2839,Z6490,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z340 7),Z4239,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),(R Z5176 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2233,Z5758,Z2233,Z2233⟩,⟨(R u57 Z3030 57),Z6886,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z580 76),Z4581,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u93 Z1490 93),Z5288,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2434,Z5850,Z2434,Z2434⟩,⟨Z3390,Z7340,Z3390,Z3390⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z4947 u90 90),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u100 Z1845 100),(R Z5397 u90 90),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2655,Z6166,Z2655,Z2655⟩,⟨Z3661,(R (R Z7763 u28 28) u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3880,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u52 Z986 52),(R (R Z5087 u84 84) u90 90),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u100 Z2074 100),(R Z5625 u96 96),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2869,Z6602,Z2869,Z2869⟩⟩,⟨⟨Z387,(R Z4297 u90 90),Z387,Z387⟩,⟨Z1202,(R Z5193 u90 90),Z1202,Z1202⟩,⟨(R (R Z2268 u12 12) u36 36),Z5781,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6921,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u93 Z628 93),Z4646,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u30 Z1620 30),(R Z5320 u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5872,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3447,Z7498,Z3447,Z3447⟩⟩,⟨⟨Z788,(R Z4987 u96 96),Z788,Z788⟩,⟨Z1902,(R Z5413 u90 90),Z1902,Z1902⟩,⟨(R u52 Z2675 52),Z6242,(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z802 76),Z5013,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z5434 u96 96),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u52 (R Z2687 u36 36) 52),Z6274,(R u52 (R Z2687 u36 36) 52),(R u52 (R Z2687 u36 36) 52)⟩⟩,⟨⟨Z247,Z3885,Z247,Z247⟩,⟨(R Z1047 u29 29),(R Z5095 u84 84),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u57 Z2086 57),(R Z5630 u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2877 u103 103),Z6634,(R Z2877 u103 103),(R Z2877 u103 103)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4303 u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1224,(R Z5200 u90 90),Z1224,Z1224⟩,⟨(R (R Z2319 u46 46) u61 61),Z5789,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u126 Z3204 126),Z6929,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u93 Z637 93),Z4662,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u65 Z1689 65),(R Z5325 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2484,Z5970,Z2484,Z2484⟩,⟨Z3472,(R Z7525 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z859,Z5036,Z859,Z859⟩,⟨Z1955,Z5480,Z1955,Z1955⟩,⟨Z2757,Z6354,Z2757,Z2757⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4127 u84 84) u90 90),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u30 Z1084 30),(R Z5139 u84 84),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2136,(R Z5646 u96 96),Z2136,Z2136⟩,⟨(R u57 Z2939 57),Z6726,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4435 u96 96),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5239 u96 96),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u126 Z2380 126),Z5809,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3319,(R Z7072 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z679,(R (R Z4905 u84 84) u90 90),Z679,Z679⟩,⟨(R Z1736 u36 36),(R Z5370 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u121 Z2544 121),Z6042,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3547,(R Z7614 u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3800,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5053,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1976,(R Z5598 u96 96),Z1976,Z1976⟩,⟨(R u126 Z2815 126),(R Z6434 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4191 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1128 u94 94),(R Z5162 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2189,Z5736,Z2189,Z2189⟩,⟨(R u121 Z2963 121),Z6815,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z525 76),Z4527,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u95 Z1379 95),Z5270,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2415,Z5836,Z2415,Z2415⟩,⟨Z3359,Z7245,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z707 7),Z4933,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1765,(R Z5386 u90 90),Z1765,Z1765⟩,⟨(R Z2610 u116 116),Z6114,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3632,(R Z7745 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3840,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z967 u84 84),(R (R (R Z5075 u84 84) u90 90) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2052 u36 36),(R Z5614 u96 96),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2850,Z6514,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z361 71),(R Z4271 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),(R Z5182 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2238 u108 108),Z5768,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u121 Z3045 121),(R Z6891 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u76 Z593 76),Z4594,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5295,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2446,Z5856,Z2446,Z2446⟩,⟨Z3420,(R Z7413 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z758,(R Z4953 u96 96),Z758,Z758⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z5402 u90 90),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R Z2660 u116 116),Z6186,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3672,Z7826,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3729,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),Z5018,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1924,(R Z5440 u96 96),Z1924,Z1924⟩,⟨(R u52 (R Z2692 u36 36) 52),Z6298,(R u52 (R Z2692 u36 36) 52),(R u52 (R Z2692 u36 36) 52)⟩⟩,⟨⟨Z270,(R Z4058 u90 90),Z270,Z270⟩,⟨(R u93 Z1054 93),(R Z5100 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u57 Z2095 57),(R Z5634 u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2888,Z6654,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z422 65),(R Z4311 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1232 u96 96),(R Z5204 u90 90),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2326,Z5794,Z2326,Z2326⟩,⟨Z3211,(R Z6961 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R Z647 u69 69),Z4671,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u65 Z1698 65),(R (R Z5344 u90 90) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2503 u108 108) u128 128),Z5986,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3495,(R Z7568 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z877,Z5040,Z877,Z877⟩,⟨Z1960,Z5489,Z1960,Z1960⟩,⟨(R Z2766 u125 125),Z6374,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4150 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1103,(R Z5147 u84 84),Z1103,Z1103⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5651 u96 96),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z2946 57),Z6737,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4446 u96 96),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1341,(R Z5243 u96 96),Z1341,Z1341⟩,⟨(R u126 Z2388 126),Z5815,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3324,(R Z7097 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z685,(R Z4912 u84 84),Z685,Z685⟩,⟨(R u100 Z1741 100),(R Z5374 u90 90),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2551 121),Z6058,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3560,(R Z7629 u108 108),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3806,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z932,(R (R Z5057 u84 84) u90 90),Z932,Z932⟩,⟨(R u7 Z1987 7),(R Z5602 u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2825,(R Z6454 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),Z4211,(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,⟨(R u7 Z1139 7),(R Z5166 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2207,Z5750,Z2207,Z2207⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6838,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z535,Z4551,Z535,Z535⟩,⟨Z1387,Z5276,Z1387,Z1387⟩,⟨Z2425,Z5841,Z2425,Z2425⟩,⟨Z3376,Z7293,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4939 u90 90) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1790 u36 36),(R Z5390 u90 90),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u52 Z2619 52),(R Z6130 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3641,(R Z7753 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,⟨Z973,(R (R Z5080 u84 84) u90 90),Z973,Z973⟩,⟨(R u100 Z2067 100),(R Z5618 u96 96),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2855,(R Z6538 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z365 71),(R Z4279 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1187,(R Z5186 u84 84),Z1187,Z1187⟩,⟨Z2243,Z5772,Z2243,Z2243⟩,⟨(R u121 Z3055 121),Z6896,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4618,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R u95 (R u93 Z1591 93) 95),Z5301,(R u95 (R u93 Z1591 93) 95),(R u95 (R u93 Z1591 93) 95)⟩,⟨(R Z2452 u103 103),Z5864,(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3427,(R Z7450 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z774,(R Z4980 u96 96),Z774,Z774⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z5406 u90 90),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨(R Z2664 u116 116),Z6206,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3689,(R Z7850 u108 108),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3735,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),Z5022,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1937,Z5459,Z1937,Z1937⟩,⟨(R (R Z2740 u54 54) u61 61),Z6318,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z288,Z4079,Z288,Z288⟩,⟨(R u93 Z1064 93),(R (R Z5119 u84 84) u96 96),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u121 Z2117 121),(R Z5638 u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2908,(R Z6674 u108 108),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z430 65),Z4334,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R Z5209 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2336,Z5799,Z2336,Z2336⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),(R Z6993 u28 28),(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u30 Z655 30),Z4694,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u65 Z1704 65),(R (R Z5348 u90 90) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,Z6006,Z2507,Z2507⟩,⟨Z3503,(R Z7589 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3776,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z887,Z5044,Z887,Z887⟩,⟨Z1966,Z5496,Z1966,Z1966⟩,⟨(R Z2771 u125 125),Z6390,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4163 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1112,(R Z5152 u84 84),Z1112,Z1112⟩,⟨Z2167,Z5712,Z2167,Z2167⟩,⟨(R u121 Z2951 121),Z6780,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4455 u96 96),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1365 u28 28),Z5258,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2394 126),Z5820,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3337,Z7164,Z3337,Z3337⟩⟩,⟨⟨Z693,(R Z4918 u84 84),Z693,Z693⟩,⟨(R u100 Z1749 100),(R Z5378 u90 90),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2570,Z6078,Z2570,Z2570⟩,⟨Z3569,(R Z7691 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z941,(R Z5064 u84 84),Z941,Z941⟩,⟨(R u7 Z1995 7),(R Z5606 u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2832,Z6474,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z337 7),Z4222,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),(R Z5172 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2228,Z5755,Z2228,Z2228⟩,⟨(R u57 Z3021 57),(R Z6878 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z575 76),Z4566,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u95 (R u93 Z1484 93) 95),Z5282,(R u95 (R u93 Z1484 93) 95),(R u95 (R u93 Z1484 93) 95)⟩,⟨Z2430,Z5846,Z2430,Z2430⟩,⟨Z3385,(R Z7322 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z4944 u90 90),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u100 Z1799 100),(R Z5394 u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2639,Z6150,Z2639,Z2639⟩,⟨Z3647,(R Z7758 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3866,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u52 Z980 52),(R (R Z5084 u84 84) u90 90),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z2071,(R Z5622 u96 96),Z2071,Z2071⟩,⟨Z2862,(R (R Z6554 u28 28) u108 108),Z2862,Z2862⟩⟩,⟨⟨(R u71 Z369 71),(R Z4291 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1195,(R Z5190 u84 84),Z1195,Z1195⟩,⟨(R (R Z2264 u12 12) u36 36),Z5777,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u121 Z3059 121),(R Z6907 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z621,Z4635,Z621,Z621⟩,⟨(R u95 Z1597 95),Z5310,(R u95 Z1597 95),(R u95 Z1597 95)⟩,⟨Z2461,Z5869,Z2461,Z2461⟩,⟨Z3443,Z7465,Z3443,Z3443⟩⟩,⟨⟨Z782,(R Z4984 u96 96),Z782,Z782⟩,⟨Z1893,(R Z5410 u90 90),Z1893,Z1893⟩,⟨(R u52 Z2670 52),Z6222,(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3750,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),Z5031,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1951,Z5471,Z1951,Z1951⟩,⟨(R Z2745 u61 61),(R Z6334 u108 108),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z292,Z4114,Z292,Z292⟩,⟨Z1077,(R (R Z5123 u84 84) u96 96),Z1077,Z1077⟩,⟨(R u121 Z2125 121),(R Z5642 u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6698 u108 108),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z459,Z4362,Z459,Z459⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5220,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2345 u125 125),Z5804,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u95 Z3257 95),Z7021,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨Z663,Z4722,Z663,Z663⟩,⟨Z1729,(R Z5365 u90 90),Z1729,Z1729⟩,⟨(R u121 Z2535 121),Z6026,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3519,(R (R Z7593 u28 28) u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3783,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5049,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1972,Z5504,Z1972,Z1972⟩,⟨(R u126 Z2807 126),(R Z6410 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4186 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1123 u94 94),(R Z5157 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2185 u108 108),Z5720,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u121 Z2956 121),Z6803,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z519,(R Z4463 u96 96),Z519,Z519⟩,⟨(R u95 Z1373 95),Z5266,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2404,Z5826,Z2404,Z2404⟩,⟨Z3352,Z7216,Z3352,Z3352⟩⟩,⟨⟨(R Z702 u94 94),(R Z4924 u96 96),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u100 Z1753 100),(R Z5382 u90 90),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2596,Z6098,Z2596,Z2596⟩,⟨Z3575,(R Z7727 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3830,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,(R Z5068 u84 84),Z958,Z958⟩,⟨Z2032,(R Z5610 u96 96),Z2032,Z2032⟩,⟨Z2840,(R Z6494 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u7 Z341 7),Z4243,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),(R Z5177 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2234,Z5759,Z2234,Z2234⟩,⟨(R u57 Z3031 57),Z6887,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z583 76),Z4582,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5289,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2437,Z5851,Z2437,Z2437⟩,⟨Z3412,(R Z7354 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z746 71),(R Z4948 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1848 100),(R Z5398 u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2656,Z6170,Z2656,Z2656⟩,⟨Z3663,(R (R Z7765 u28 28) u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3881,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u52 Z989 52),(R (R Z5089 u84 84) u96 96),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u100 Z2075 100),(R Z5626 u96 96),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R Z2872 u103 103),Z6610,(R Z2872 u103 103),(R Z2872 u103 103)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4298 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1203,(R (R Z5195 u90 90) u96 96),Z1203,Z1203⟩,⟨Z2295,Z5783,Z2295,Z2295⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),Z6925,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z629,Z4647,Z629,Z629⟩,⟨Z1659,(R Z5321 u90 90),Z1659,Z1659⟩,⟨(R (R Z2477 u46 46) u64 64),Z5954,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3449,Z7500,Z3449,Z3449⟩⟩,⟨⟨(R u76 Z791 76),(R Z4988 u96 96),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1903,(R Z5414 u90 90),Z1903,Z1903⟩,⟨(R u52 Z2677 52),Z6250,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3725,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z808 u96 96),Z5014,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z5437 u96 96),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u52 (R Z2689 u36 36) 52),(R Z6278 u108 108),(R u52 (R Z2689 u36 36) 52),(R u52 (R Z2689 u36 36) 52)⟩⟩,⟨⟨Z267,Z3886,Z267,Z267⟩,⟨(R Z1049 u29 29),(R Z5096 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u57 Z2089 57),(R Z5631 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2878,(R Z6638 u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z415 65),(R Z4306 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5201 u90 90),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5790,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u126 Z3205 126),Z6931,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z638,Z4663,Z638,Z638⟩,⟨(R u65 Z1692 65),(R (R Z5341 u90 90) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2489,Z5974,Z2489,Z2489⟩,⟨Z3475,(R Z7526 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3757,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z864,Z5037,Z864,Z864⟩,⟨Z1956,Z5482,Z1956,Z1956⟩,⟨Z2758,Z6358,Z2758,Z2758⟩⟩,⟨⟨(R Z297 u69 69),(R Z4131 u84 84),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1088,(R Z5141 u84 84),Z1088,Z1088⟩,⟨Z2140,(R Z5647 u96 96),Z2140,Z2140⟩,⟨(R u57 Z2940 57),Z6732,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z473,(R Z4438 u96 96),Z473,Z473⟩,⟨Z1296,(R Z5240 u96 96),Z1296,Z1296⟩,⟨(R u126 Z2382 126),Z5810,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3321,Z7077,Z3321,Z3321⟩⟩,⟨⟨Z680,(R Z4906 u84 84),Z680,Z680⟩,⟨(R Z1738 u36 36),(R Z5371 u90 90),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u121 Z2547 121),Z6046,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3550,Z7622,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3801,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z922,Z5054,Z922,Z922⟩,⟨(R u7 Z1981 7),(R Z5599 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2816 126),Z6438,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4194,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1129,(R Z5163 u84 84),Z1129,Z1129⟩,⟨Z2194,Z5741,Z2194,Z2194⟩,⟨(R (R u121 Z2964 121) u125 125),Z6817,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z526 76),Z4531,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1381,Z5273,Z1381,Z1381⟩,⟨Z2417,Z5837,Z2417,Z2417⟩,⟨Z3372,(R (R Z7253 u28 28) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z710 7),Z4934,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1787 u36 36),(R Z5387 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2611,Z6118,Z2611,Z2611⟩,⟨Z3633,(R Z7747 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z968 u84 84),(R (R Z5077 u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z2053 u36 36),(R Z5615 u96 96),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2851,(R Z6518 u108 108),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z362 71),(R Z4274 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5183 u84 84),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R Z2239 u108 108),Z5769,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u121 Z3046 121),Z6893,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z4598,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5296,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2448 u103 103),Z5858,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3422,Z7418,Z3422,Z3422⟩⟩,⟨⟨Z761,Z4959,Z761,Z761⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5403 u90 90),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R Z2661 u116 116),Z6190,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3674,(R Z7829 u108 108),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3730,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),Z5019,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1925,(R Z5441 u96 96),Z1925,Z1925⟩,⟨Z2719,Z6302,Z2719,Z2719⟩⟩,⟨⟨Z271,(R Z4059 u90 90),Z271,Z271⟩,⟨Z1056,(R (R Z5116 u84 84) u96 96),Z1056,Z1056⟩,⟨(R u57 Z2099 57),(R Z5635 u96 96),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u52 Z2897 52),(R Z6658 u108 108),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4318 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5205 u90 90),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2330,Z5796,Z2330,Z2330⟩,⟨(R (R Z3232 u61 61) u64 64),Z6970,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z652,Z4679,Z652,Z652⟩,⟨(R u65 Z1700 65),(R (R Z5345 u90 90) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2504 u128 128),(R Z5990 u28 28),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3498,(R Z7578 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3762,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z879,Z5041,Z879,Z879⟩,⟨Z1962,Z5492,Z1962,Z1962⟩,⟨(R Z2767 u125 125),Z6378,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4154 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1105,(R Z5148 u84 84),Z1105,Z1105⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5652 u96 96),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z2947 57),(R Z6754 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z484,(R Z4447 u96 96),Z484,Z484⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5244 u96 96),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u126 Z2390 126),Z5816,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3325,(R Z7132 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z687,(R Z4914 u84 84),Z687,Z687⟩,⟨Z1743,(R Z5375 u90 90),Z1743,Z1743⟩,⟨Z2556,(R Z6062 u28 28),Z2556,Z2556⟩,⟨Z3563,(R Z7649 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3808,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z935,(R (R Z5060 u84 84) u96 96),Z935,Z935⟩,⟨(R u7 Z1990 7),(R Z5603 u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2826,Z6462,Z2826,Z2826⟩⟩,⟨⟨Z334,Z4214,Z334,Z334⟩,⟨(R u7 Z1141 7),(R Z5167 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2210,Z5752,Z2210,Z2210⟩,⟨Z3018,(R Z6841 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z545,Z4554,Z545,Z545⟩,⟨Z1391,Z5277,Z1391,Z1391⟩,⟨Z2426,Z5842,Z2426,Z2426⟩,⟨Z3380,Z7295,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z723 7),(R Z4941 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1791,(R Z5391 u90 90),Z1791,Z1791⟩,⟨(R u52 Z2620 52),Z6138,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3642,(R Z7754 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3861,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u52 Z974 52),(R (R Z5081 u84 84) u90 90),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u100 Z2068 100),(R Z5619 u96 96),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2856,(R Z6542 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u71 Z366 71),(R Z4282 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1189,(R Z5187 u84 84),Z1189,Z1189⟩,⟨Z2245,Z5773,Z2245,Z2245⟩,⟨(R u121 Z3056 121),(R Z6897 u108 108),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z4619,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R u95 (R u93 Z1592 93) 95),Z5305,(R u95 (R u93 Z1592 93) 95),(R u95 (R u93 Z1592 93) 95)⟩,⟨(R Z2453 u103 103),Z5866,(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3428,(R Z7452 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z778,(R Z4981 u96 96),Z778,Z778⟩,⟨Z1871,(R Z5407 u90 90),Z1871,Z1871⟩,⟨Z2665,Z6210,Z2665,Z2665⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3737,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),Z5027,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5462,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6322,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z289,Z4083,Z289,Z289⟩,⟨(R u93 Z1067 93),(R (R Z5120 u84 84) u96 96),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u121 Z2119 121),(R Z5639 u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2914,Z6678,Z2914,Z2914⟩⟩,⟨⟨(R u65 Z431 65),Z4335,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1250 57),Z5212,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2339,Z5800,Z2339,Z2339⟩,⟨Z3254,(R Z6995 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z657,Z4702,Z657,Z657⟩,⟨Z1706,(R (R Z5349 u90 90) u96 96),Z1706,Z1706⟩,⟨(R u57 Z2509 57),Z6010,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3505,(R Z7590 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3778,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z897,Z5045,Z897,Z897⟩,⟨Z1968,Z5500,Z1968,Z1968⟩,⟨(R u126 Z2800 126),Z6398,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4167 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1114,(R Z5154 u84 84),Z1114,Z1114⟩,⟨Z2171,Z5714,Z2171,Z2171⟩,⟨(R u121 Z2952 121),Z6793,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4458 u96 96),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5260,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2396,Z5821,Z2396,Z2396⟩,⟨Z3339,(R Z7178 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z696,(R Z4919 u84 84),Z696,Z696⟩,⟨(R u100 Z1750 100),(R Z5379 u90 90),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u52 Z2576 52),Z6082,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3570,(R (R Z7693 u28 28) u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3824,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z942,(R Z5065 u84 84),Z942,Z942⟩,⟨(R u7 Z1996 7),(R Z5607 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2834,(R Z6478 u108 108),Z2834,Z2834⟩⟩,⟨⟨(R u7 Z338 7),Z4223,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),(R Z5173 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2230,Z5756,Z2230,Z2230⟩,⟨(R u57 Z3022 57),Z6884,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z577 76),Z4575,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u95 (R u93 Z1485 93) 95),Z5285,(R u95 (R u93 Z1485 93) 95),(R u95 (R u93 Z1485 93) 95)⟩,⟨Z2431,Z5847,Z2431,Z2431⟩,⟨Z3386,Z7337,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z740 71),(R Z4945 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1805,(R Z5395 u90 90),Z1805,Z1805⟩,⟨Z2651,(R Z6154 u108 108),Z2651,Z2651⟩,⟨Z3649,(R (R Z7759 u28 28) u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3868,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z982,(R (R Z5085 u84 84) u90 90),Z982,Z982⟩,⟨Z2072,(R Z5623 u96 96),Z2072,Z2072⟩,⟨Z2864,(R Z6558 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z370 71),(R Z4294 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1197,(R Z5191 u84 84),Z1197,Z1197⟩,⟨(R (R Z2266 u12 12) u36 36),Z5778,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u121 Z3060 121),Z6918,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z625 u29 29),Z4639,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u95 Z1598 95),(R (R Z5314 u90 90) u96 96),(R u95 Z1598 95),(R u95 Z1598 95)⟩,⟨Z2463,Z5870,Z2463,Z2463⟩,⟨Z3445,Z7490,Z3445,Z3445⟩⟩,⟨⟨(R Z783 u12 12),(R Z4985 u96 96),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1894,(R Z5411 u90 90),Z1894,Z1894⟩,⟨(R u52 Z2671 52),Z6234,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3752,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),Z5032,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1952,Z5475,Z1952,Z1952⟩,⟨Z2748,Z6338,Z2748,Z2748⟩⟩,⟨⟨Z293,Z4118,Z293,Z293⟩,⟨Z1079,(R (R Z5124 u84 84) u96 96),Z1079,Z1079⟩,⟨(R u121 Z2126 121),(R Z5643 u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2928 u128 128),Z6713,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R Z461 u12 12),Z4366,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1276 121),(R Z5236 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2346 u125 125),Z5805,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7031 u108 108),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u30 Z664 30),Z4727,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1732,(R Z5366 u90 90),Z1732,Z1732⟩,⟨(R u121 Z2538 121),Z6030,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3521,(R Z7594 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3787,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z913 u84 84),Z5050,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1973,Z5505,Z1973,Z1973⟩,⟨(R u126 Z2809 126),Z6418,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4187 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1124 u94 94),(R Z5158 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2186 u108 108),Z5723,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u121 Z2957 121),Z6805,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4466 u96 96),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u95 Z1374 95),Z5267,(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨Z2407,Z5829,Z2407,Z2407⟩,⟨Z3353,(R Z7217 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z703 u94 94),Z4927,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1754 100),(R Z5383 u90 90),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2605,Z6102,Z2605,Z2605⟩,⟨Z3579,(R Z7742 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3833,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z961,(R Z5071 u84 84),Z961,Z961⟩,⟨Z2038,(R Z5611 u96 96),Z2038,Z2038⟩,⟨Z2847,Z6502,Z2847,Z2847⟩⟩,⟨⟨(R u7 Z342 7),(R Z4254 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5178 u84 84),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2235,Z5760,Z2235,Z2235⟩,⟨(R u57 Z3032 57),Z6888,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z584 76),Z4586,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5291,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2439,Z5852,Z2439,Z2439⟩,⟨Z3413,(R (R Z7358 u28 28) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4949 u90 90),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u100 Z1851 100),(R Z5399 u90 90),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2657,Z6174,Z2657,Z2657⟩,⟨Z3665,Z7809,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3882,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,(R Z5091 u84 84),Z1023,Z1023⟩,⟨Z2076,(R Z5627 u96 96),Z2076,Z2076⟩,⟨(R Z2874 u103 103),(R Z6614 u108 108),(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4299 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1205,(R Z5197 u90 90),Z1205,Z1205⟩,⟨Z2310,Z5784,Z2310,Z2310⟩,⟨(R (R Z3120 u108 108) u128 128),Z6926,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u93 Z631 93),Z4650,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u1 Z1663 1),(R Z5322 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5958,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3469,Z7506,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z795 76),(R Z4989 u96 96),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1905,(R Z5415 u90 90),Z1905,Z1905⟩,⟨(R u52 Z2679 52),(R Z6254 u28 28),(R u52 Z2679 52),(R u52 Z2679 52)⟩,Z3712⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43548 ok43548)
