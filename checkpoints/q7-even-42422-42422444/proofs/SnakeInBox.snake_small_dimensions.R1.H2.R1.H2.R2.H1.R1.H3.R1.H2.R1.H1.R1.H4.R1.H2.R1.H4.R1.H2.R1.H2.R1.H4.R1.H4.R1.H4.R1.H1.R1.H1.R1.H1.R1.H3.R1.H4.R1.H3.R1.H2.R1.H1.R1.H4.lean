import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s22434 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981879282807177260) (lf 90117) (lf 90117)) (node (lf 62126769446959) (lf 972865489569316872) (lf 62126769446959) (lf 62126769446959)) (node (lf 123710025212121) (lf 1071965575314260038) (lf 123710025212121) (lf 123710025212121)) (lf 3473755)) (node (node (lf 1140957193) (lf 1053959967663112244) (lf 1140957193) (lf 1140957193)) (node (lf 69823350956079) (lf 7305604284502109274124) (lf 69823350956079) (lf 69823350956079)) (lf 1062978719843958954) (lf 116553870114827)) (node (node (lf 972865490509791368) (lf 128649974612032) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1827025) (lf 7305631313796454940698) (lf 1827025) (lf 1827025)) (lf 7986667575) (lf 1080949679992504348)) (node (node (lf 11476983971) (lf 9150566961834990714964) (lf 11476983971) (lf 11476983971)) (node (lf 9076798002144061571222) (lf 855785095410728998) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326231) (lf 119852807749672))) (node (node (node (lf 1089541) (lf 9371927868729675431980) (lf 1089541) (lf 1089541)) (node (lf 1499315) (lf 882806691161735176) (lf 1499315) (lf 1499315)) (node (lf 1925347) (lf 999917877283504190) (lf 1925347) (lf 1925347)) (lf 3359083)) (node (node (lf 10403094675) (lf 1080990361923141684) (lf 10403094675) (lf 10403094675)) (node (lf 13624713411) (lf 909828289194442764) (lf 13624713411) (lf 13624713411)) (lf 13503521126143666995246) (lf 119852807749639)) (node (node (lf 18143888236557) (lf 1080981565829988416) (lf 18143888236557) (lf 18143888236557)) (node (lf 16107962577) (lf 828753601639006240) (lf 16107962577) (lf 16107962577)) (lf 16712130745) (lf 1144000075715313692)) (node (node (lf 88858040197222780681601030) (lf 9150639020528540401750) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 50033349713947) (lf 8781541983078813581350) (lf 50033349713947) (lf 50033349713947)) (lf 3424553) (lf 1053958868151468072))) (node (node (node (lf 11074183301) (lf 1116992771199516724) (lf 11074183301) (lf 11074183301)) (node (lf 101717107957911) (lf 7674737322161552801800) (lf 101717107957911) (lf 101717107957911)) (node (lf 61029808136231) (lf 8191291226307494019142) (lf 61029808136231) (lf 61029808136231)) (lf 3424627)) (node (node (lf 117108525670547) (lf 1080963973643763766) (lf 117108525670547) (lf 117108525670547)) (node (lf 6912794691) (lf 6051225691885624573972) (lf 6912794691) (lf 6912794691)) (lf 202317723713584) (lf 1144030862041055243)) (node (node (lf 720662262378037388) (lf 1144040757645852736) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8043744303020015894674) (lf 972881983854592032) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1148553160883421374) (lf 9371954881531346681884)) (node (node (lf 10994466657705893576714) (lf 9150639026026098540640) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14832853149) (lf 936849889374634032) (lf 14832853149) (lf 14832853149)) (lf 3211591) (lf 1117021358502264872))) (node (node (node (lf 1155085) (lf 126450682921012) (lf 1155085) (lf 1155085)) (node (lf 12819259547) (lf 6493920523659648335884) (lf 12819259547) (lf 12819259547)) (lf 1974503) (lf 3441023)) (node (node (lf 10805764233) (lf 8486484158687564480566) (lf 10805764233) (lf 10805764233)) (node (lf 12175328511995280900106) (lf 972891878654083092) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 2023635) (lf 981870486713860124)) (node (node (lf 53330676293661) (lf 1144034160575987788) (lf 53330676293661) (lf 53330676293661)) (node (lf 990910679573102740) (lf 855785095276511268) (lf 990910679573102740) (lf 990910679573102740)) (lf 3244301) (lf 4295393320)) (node (node (lf 1062946280693907620) (lf 7453115184498247565320) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12913288357382577635358) (lf 8781650074967428808752) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 3178833) (lf 819749694476828716)))) (node (node (node (node (lf 286731) (lf 1116987273641558060) (lf 286731) (lf 286731)) (node (lf 62125695672337) (lf 828753600028393480) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709890896033) (lf 118761215950928) (lf 123709890896033) (lf 123709890896033)) (lf 3318163)) (node (node (lf 2214731785) (lf 1008926169741606964) (lf 2214731785) (lf 2214731785)) (node (lf 11732696719070564040734) (lf 6125039685380314759180) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 15906726061) (lf 128649974415371)) (node (node (lf 972878685320413320) (lf 963886874261880896) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1958091) (lf 7453232287984164061210) (lf 1958091) (lf 1958091)) (lf 16712130743) (lf 819740899189112860)) (node (node (lf 15235113123) (lf 9150621005030519259220) (lf 15235113123) (lf 15235113123)) (node (lf 136903762043093) (lf 936849888703545382) (lf 136903762043093) (lf 136903762043093)) (lf 3277083) (lf 131948912050216))) (node (node (node (lf 4630585349) (lf 9150638997438796218412) (lf 4630585349) (lf 4630585349)) (node (lf 1466515) (lf 999900281473581064) (lf 1466515) (lf 1466515)) (node (lf 15504007363) (lf 8781541999571487998020) (lf 15504007363) (lf 15504007363)) (lf 3506539)) (node (node (lf 14161207443) (lf 1117021358502264884) (lf 14161207443) (lf 14161207443)) (node (lf 14161600707) (lf 1071957875780075532) (lf 14161600707) (lf 14161600707)) (lf 132507192090855) (lf 128649974513671)) (node (node (lf 1946378253) (lf 1035947767908483136) (lf 1946378253) (lf 1946378253)) (node (lf 5704933395) (lf 7453250305681208459296) (lf 5704933395) (lf 5704933395)) (lf 1933532) (lf 1116978477548535836)) (node (node (lf 127005875298467) (lf 8634085152666482901082) (lf 127005875298467) (lf 127005875298467)) (node (lf 1558295504352788506) (lf 8781650069469870669862) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244337) (lf 1080981565829988392))) (node (node (node (lf 73735) (lf 117653516058676) (lf 73735) (lf 73735)) (node (lf 101717107859607) (lf 7674755336560062316552) (lf 101717107859607) (lf 101717107859607)) (node (lf 13208400242012120989734) (lf 999917878088810570) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3408249)) (node (node (lf 954848892909928580) (lf 1080963973643862070) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 127008023044291) (lf 6125039689778361270292) (lf 127008023044291) (lf 127008023044291)) (lf 16175194349) (lf 1080983764853276683)) (node (node (lf 990879889489035404) (lf 1117024657037197376) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1531270608053633044) (lf 7674737335355692335136) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3326211) (lf 9372026939125384740892)) (node (node (lf 15772000427) (lf 9372063005305799114848) (lf 15772000427) (lf 15772000427)) (node (lf 1008927827197329564) (lf 7305793455477668479024) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3342663) (lf 819749693805723692))) (node (node (node (lf 81000834017446539126980612) (lf 139646433067060) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12752142490) (lf 7305577262904345001996) (lf 12752142490) (lf 12752142490)) (lf 16644964582) (lf 85766202163211)) (node (node (lf 14563860617) (lf 8855446061760190873654) (lf 14563860617) (lf 14563860617)) (node (lf 15772377291) (lf 936849887629803542) (lf 15772377291) (lf 15772377291)) (lf 1728691) (lf 774704902110019612)) (node (node (lf 10625756967207516225552) (lf 1080990361923141708) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12618104422856248672278) (lf 118759605174308) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3211535) (lf 123151745187880)) (node (node (lf 3288719403) (lf 7305577260705321746440) (lf 3288719403) (lf 3288719403)) (node (lf 140202833862871) (lf 118760007991358) (lf 140202833862871) (lf 140202833862871)) (lf 3342673) (lf 8855256905078282829868)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8265105209906579554348) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 91882494649641645491159056) (lf 972868788104249352) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1013431976714698912) (lf 130856380727406) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3440993)) (node (node (lf 5436088337) (lf 1117012562409111604) (lf 5436088337) (lf 5436088337)) (node (lf 4362592289) (lf 828752500785184780) (lf 4362592289) (lf 4362592289)) (lf 1957999) (lf 100059853537287)) (node (node (lf 10404368998033136959498) (lf 1053958868151468096) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1071978771065159878) (lf 7453277323980437848090) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 16577781975) (lf 954848888547180572)) (node (node (lf 29139809902597) (lf 8855419057754612645974) (lf 29139809902597) (lf 29139809902597)) (node (lf 16711885015) (lf 7305766428382346068006) (lf 16711885015) (lf 16711885015)) (lf 3244321) (lf 119852807847976))) (node (node (node (lf 4630683653) (lf 100060658843700) (lf 4630683653) (lf 4630683653)) (node (lf 34638307680279) (lf 7674701293364533772296) (lf 34638307680279) (lf 34638307680279)) (node (lf 1859781) (lf 8781587035567761784900) (lf 1859781) (lf 1859781)) (lf 3375473)) (node (node (lf 1220629) (lf 1144050653250650164) (lf 1220629) (lf 1220629)) (node (lf 8338874188302428700867) (lf 7453376395475658784780) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 17114734831) (lf 139646432968711)) (node (node (lf 1946329101) (lf 1144034160575987776) (lf 1946329101) (lf 1946329101)) (node (lf 14698586323) (lf 972874287273082912) (lf 14698586323) (lf 14698586323)) (lf 1720444884563640382) (lf 9150539909450900865052)) (node (node (lf 15436529831) (lf 9150621008329054142554) (lf 15436529831) (lf 15436529831)) (node (lf 120410684874907) (lf 7453340383171314171946) (lf 120410684874907) (lf 120410684874907)) (lf 3522871) (lf 1080983764853276712))) (node (node (node (lf 1122313) (lf 128649974513716) (lf 1122313) (lf 1122313)) (node (lf 135802505322647) (lf 1071975467697684488) (lf 135802505322647) (lf 135802505322647)) (lf 16577847527) (lf 3506553)) (node (node (lf 84023517546408279781031942) (lf 8486457137089800208438) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4765294601) (lf 7674593213570546450452) (lf 4765294601) (lf 4765294601)) (lf 16174948529) (lf 1144037459110920203)) (node (node (lf 6375612447) (lf 1144030862041055308) (lf 6375612447) (lf 6375612447)) (node (lf 121510330785989) (lf 8781650066171335786528) (lf 121510330785989) (lf 121510330785989)) (lf 3547567) (lf 954857684640038952)) (node (node (lf 26941055082509) (lf 9150666053121420951658) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332690034719) (lf 7674737344151785357360) (lf 53332690034719) (lf 53332690034719)) (lf 3162443) (lf 963864884029063212))) (node (node (node (lf 10470137988) (lf 1035944469373550644) (lf 10470137988) (lf 10470137988)) (node (lf 532525) (lf 8191020978444014092300) (lf 532525) (lf 532525)) (lf 61030076604459) (lf 3489988619)) (node (node (lf 12416360585) (lf 9371981917422762115126) (lf 12416360585) (lf 12416360585)) (node (lf 42336231399437) (lf 7674737329858134196246) (lf 42336231399437) (lf 42336231399437)) (lf 8121147495) (lf 85766202359836)) (node (node (lf 2617548835) (lf 1144042956669141068) (lf 2617548835) (lf 2617548835)) (node (lf 122610110881943) (lf 8191246171619522560036) (lf 122610110881943) (lf 122610110881943)) (lf 3326223) (lf 136347495333928)) (node (node (lf 3154468903) (lf 972859992011096072) (lf 3154468903) (lf 3154468903)) (node (lf 17114587351) (lf 909834889216999492) (lf 17114587351) (lf 17114587351)) (lf 3473749) (lf 981879282807078956)))) (node (node (node (node (lf 1335443) (lf 8486484153190006341676) (lf 1335443) (lf 1335443)) (node (lf 1966257) (lf 7305703361494888349704) (lf 1966257) (lf 1966257)) (node (lf 7181492323) (lf 7674737351848366751806) (lf 7181492323) (lf 7181492323)) (lf 3359079)) (node (node (lf 1812111379) (lf 1080987063388209204) (lf 1812111379) (lf 1812111379)) (node (lf 1597507) (lf 7453250294686092181516) (lf 1597507) (lf 1597507)) (lf 69826572574823) (lf 5100797959)) (node (node (lf 14698111123) (lf 981902372551442496) (lf 14698111123) (lf 14698111123)) (node (lf 62128917192781) (lf 7453376403172240179226) (lf 62128917192781) (lf 62128917192781)) (lf 25233924214) (lf 1035913683047809052)) (node (node (lf 94569074278532) (lf 8855446079352376918102) (lf 94569074278532) (lf 94569074278532)) (node (lf 16711950553) (lf 7453376409769309945894) (lf 16711950553) (lf 16711950553)) (lf 3162407) (lf 136347495530536))) (node (node (node (lf 13221568645) (lf 1008906378532012084) (lf 13221568645) (lf 13221568645)) (node (lf 11437512784544503578646) (lf 7674728314962298044424) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1613989) (lf 7674755370644922777670) (lf 1613989) (lf 1613989)) (lf 3482023)) (node (node (lf 46732801122309) (lf 981884780365217846) (lf 46732801122309) (lf 46732801122309)) (node (lf 14295802051) (lf 8191264172823892541452) (lf 14295802051) (lf 14295802051)) (lf 1144046262788374758) (lf 131948912148491)) (node (node (lf 121506572230805) (lf 1117015860944044096) (lf 121506572230805) (lf 121506572230805)) (node (lf 14430134467) (lf 936849888300892192) (lf 14430134467) (lf 14430134467)) (lf 140204243271902) (lf 9371909845535072895004)) (node (node (lf 26940786663433) (lf 9372063002007264231514) (lf 26940786663433) (lf 26940786663433)) (node (lf 990912328639266970) (lf 972888581595545642) (lf 990912328639266970) (lf 990912328639266970)) (lf 3375425) (lf 1080987063388209192))) (node (node (node (lf 106507) (lf 116553870311476) (lf 106507) (lf 106507)) (node (lf 9076653868811560468630) (lf 5903624713299868942348) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16577781927) (lf 3416479)) (node (node (lf 118209782145171) (lf 8265105215404137693238) (lf 118209782145171) (lf 118209782145171)) (node (lf 180325276221448) (lf 936849887495585812) (lf 180325276221448) (lf 180325276221448)) (lf 811091) (lf 85765396955164)) (node (node (lf 4228112407) (lf 1144031961552699468) (lf 4228112407) (lf 4228112407)) (node (lf 990910679573217476) (lf 972868789983297572) (lf 990910679573217476) (lf 990910679573217476)) (lf 3227913) (lf 1035922479140667432)) (node (node (lf 130303739125901) (lf 5682227753418909384712) (lf 130303739125901) (lf 130303739125901)) (node (lf 69825364451415) (lf 972888581998198832) (lf 69825364451415) (lf 69825364451415)) (lf 3391821) (lf 1053936877918650412))) (node (node (node (lf 253963) (lf 1144030862041055284) (lf 253963) (lf 253963)) (node (lf 368669) (lf 6125012663782550487052) (lf 368669) (lf 368669)) (lf 1630361895557480490) (lf 139646432772103)) (node (node (lf 14563942537) (lf 117653516156992) (lf 14563942537) (lf 14563942537)) (node (lf 1495237412451287052) (lf 8781650060673777647638) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 8523800663) (lf 981870486713958428)) (node (node (lf 11208532131) (lf 8043744303011894837332) (lf 11208532131) (lf 11208532131)) (node (lf 118211661586583) (lf 7305676356389798494246) (lf 118211661586583) (lf 118211661586583)) (lf 3211543) (lf 1008906378532012072)) (node (node (lf 7449468967) (lf 828750301493461000) (lf 7449468967) (lf 7449468967)) (node (lf 193520556818512) (lf 909835988728627270) (lf 193520556818512) (lf 193520556818512)) (lf 3490135) (lf 1080958476085624876))))) (node (node (node (node (node (lf 155653) (lf 1008900880974053420) (lf 155653) (lf 155653)) (node (lf 35737416605737) (lf 828752500516749320) (lf 35737416605737) (lf 35737416605737)) (node (lf 123710025212065) (lf 936859785516154954) (lf 123710025212065) (lf 123710025212065)) (lf 3490139)) (node (node (lf 2214731789) (lf 1080981565829988404) (lf 2214731789) (lf 2214731789)) (node (lf 69823350956063) (lf 7453178237092054122508) (lf 69823350956063) (lf 69823350956063)) (lf 1071985919098699946) (lf 119852807651339)) (node (node (lf 972878685320429716) (lf 131948912148544) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1958097) (lf 7453205266386399789082) (lf 1958097) (lf 1958097)) (lf 17114800375) (lf 1116978477548339228)) (node (node (lf 12013854883) (lf 9371927890719907987540) (lf 12013854883) (lf 12013854883)) (node (lf 9076770979996205891734) (lf 882806693175001126) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162395) (lf 123151745286184))) (node (node (node (lf 872488965) (lf 8855446056262632734764) (lf 872488965) (lf 872488965)) (node (lf 12282388643) (lf 891813890416492552) (lf 12282388643) (lf 12282388643)) (node (lf 1859779) (lf 7453376426261984362564) (lf 1859779) (lf 1859779)) (lf 3391851)) (node (node (lf 12013707411) (lf 1117019159478976564) (lf 12013707411) (lf 12013707411)) (node (lf 14161584323) (lf 936849886958714892) (lf 14161584323) (lf 14161584323)) (lf 13503584177088541573166) (lf 119852807749643)) (node (node (lf 2214830107) (lf 1117010363385823296) (lf 2214830107) (lf 2214830107)) (node (lf 1728595) (lf 7305658338692754096160) (lf 1728595) (lf 1728595)) (lf 16711884985) (lf 954848888547278876)) (node (node (lf 88859811084653856798556166) (lf 9371999949413457674326) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1558297154224275530) (lf 972891879862042662) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3195179) (lf 1117009263874179112))) (node (node (node (lf 13221666949) (lf 1144014369366392884) (lf 13221666949) (lf 13221666949)) (node (lf 105015777091751) (lf 972886380290555912) (lf 105015777091751) (lf 105015777091751)) (node (lf 13208400242012121219142) (lf 8781587036667273412678) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3506547)) (node (node (lf 10537312389) (lf 1116992771199598646) (lf 10537312389) (lf 10537312389)) (node (lf 6912925767) (lf 6125012668180596998164) (lf 6912925767) (lf 6912925767)) (lf 1657386792661942320) (lf 1053959967663112203)) (node (node (lf 990879889489084564) (lf 1080992560946430016) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1744981) (lf 7305793446681575456800) (lf 1744981) (lf 1744981)) (lf 3227907) (lf 9371981903129110954012)) (node (node (lf 90068884478223274941366282) (lf 9371999954911015813216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101305045) (lf 118759605272624) (lf 15101305045) (lf 15101305045)) (lf 3227975) (lf 1144042956669141032))) (node (node (node (lf 42334217805837) (lf 128649974612020) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819194011) (lf 828743704692031500) (lf 12819194011) (lf 12819194011)) (lf 2040039) (lf 3473791)) (node (node (lf 12416458903) (lf 8634058111277509328950) (lf 12416458903) (lf 12416458903)) (node (lf 12175328519691929477130) (lf 7305631311597431685142) (lf 12175328519691929477130) (lf 12175328519691929477130)) (lf 2023603) (lf 1008892084880736284)) (node (node (lf 53330676293649) (lf 1035951066443415628) (lf 53330676293649) (lf 53330676293649)) (node (lf 1761367) (lf 891813892295540772) (lf 1761367) (lf 1761367)) (lf 3260685) (lf 5100699688)) (node (node (lf 1062946280693907596) (lf 7674476113383164837896) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123710025195735) (lf 891817192172601406) (lf 123710025195735) (lf 123710025195735)) (lf 3244369) (lf 8043600165833586163756)))) (node (node (node (node (lf 548875) (lf 1144008871808434220) (lf 548875) (lf 548875)) (node (lf 62126769446953) (lf 7231871349203642138632) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709622460577) (lf 999913478834339920) (lf 123709622460577) (lf 123709622460577)) (lf 3342687)) (node (node (lf 3288473609) (lf 1035947767908483124) (lf 3288473609) (lf 3288473609)) (node (lf 17114325175) (lf 828750301761896460) (lf 17114325175) (lf 17114325175)) (lf 1974509) (lf 131948911951883)) (node (node (lf 1269787) (lf 981901273039798336) (lf 1269787) (lf 1269787)) (node (lf 1827015) (lf 7674593216869081333786) (lf 1827015) (lf 1827015)) (lf 17114783975) (lf 8043600157037493141532)) (node (node (lf 8338730055520019054755) (lf 9150639019429028773972) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564384981) (lf 118759605190694) (lf 14564384981) (lf 14564384981)) (lf 3326235) (lf 136347495432232))) (node (node (node (lf 1409392645) (lf 9371999926323713490988) (lf 1409392645) (lf 1409392645)) (node (lf 3557072917) (lf 1071957875511640072) (lf 3557072917) (lf 3557072917)) (node (lf 15504007331) (lf 7674755369545411149892) (lf 15504007331) (lf 15504007331)) (lf 3285391)) (node (node (lf 12013756563) (lf 1144042956669141044) (lf 12013756563) (lf 12013756563)) (node (lf 15235342531) (lf 7453340366678639755276) (lf 15235342531) (lf 15235342531)) (lf 140203907735787) (lf 128649974513675)) (node (node (lf 18143888187405) (lf 1053962166686400576) (lf 18143888187405) (lf 18143888187405)) (node (lf 6107619411) (lf 828759099197227040) (lf 6107619411) (lf 6107619411)) (lf 2089087) (lf 1144000075715411996)) (node (node (lf 12215181474) (lf 8855446081551400173658) (lf 12215181474) (lf 12215181474)) (node (lf 122610379350219) (lf 7305703380186586021930) (lf 122610379350219) (lf 122610379350219)) (lf 3391797) (lf 1117010363385823272))) (node (node (node (lf 188423) (lf 119852807749684) (lf 188423) (lf 188423)) (node (lf 135802102669479) (lf 972891877848776712) (lf 135802102669479) (lf 135802102669479)) (node (lf 16040911075) (lf 999917878491463760) (lf 16040911075) (lf 16040911075)) (lf 3424633)) (node (node (lf 1237015) (lf 1116992771199696950) (lf 1237015) (lf 1237015)) (node (lf 15503909063) (lf 828750302298767380) (lf 15503909063) (lf 15503909063)) (lf 16175194321) (lf 1144034160575987723)) (node (node (lf 2214846491) (lf 1144046255204073536) (lf 2214846491) (lf 2214846491)) (node (lf 1531270608053633044) (lf 8191246169420499304480) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3350935) (lf 9372062967922403770396)) (node (node (lf 15771984035) (lf 9150639029324633423974) (lf 15771984035) (lf 15771984035)) (node (lf 1826911) (lf 7674728336952530599984) (lf 1826911) (lf 1826911)) (lf 3408201) (lf 94562295382060))) (node (node (node (lf 81000834017453136196747268) (lf 963886874261880884) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12752076954) (lf 7453151215494289850380) (lf 12752076954) (lf 12752076954)) (lf 1925227) (lf 963856087935844363)) (node (node (lf 14564139159) (lf 9150593966940080570422) (lf 14564139159) (lf 14564139159)) (node (lf 128657491845314) (lf 7305793441184017317910) (lf 128657491845314) (lf 128657491845314)) (lf 135255098540210) (lf 8855211860285916020764)) (node (node (lf 15100813469) (lf 1117019159478976588) (lf 15100813469) (lf 15100813469)) (node (lf 12618104419007622332438) (lf 999900283352629284) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3244303) (lf 126450682724392)) (node (node (lf 3288719399) (lf 7231799291609604079624) (lf 3288719399) (lf 3288719399)) (node (lf 17114603743) (lf 999903583229689918) (lf 17114603743) (lf 17114603743)) (lf 3375445) (lf 94563100786732)))) (node (node (node (node (lf 1204357) (lf 8855401020266358947884) (lf 1204357) (lf 1204357)) (node (lf 1450156) (lf 7305676339897124077576) (lf 1450156) (lf 1450156)) (node (lf 1013431976446263456) (lf 7305793463174249873470) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3473761)) (node (node (lf 5436219409) (lf 1144034160575987764) (lf 5436219409) (lf 5436219409)) (node (lf 35738356162593) (lf 828753600296828940) (lf 35738356162593) (lf 35738356162593)) (lf 62129856929895) (lf 100059853537291)) (node (node (lf 10537361555) (lf 1080980466318344256) (lf 10537361555) (lf 10537361555)) (node (lf 1712209) (lf 118759605092378) (lf 1712209) (lf 1712209)) (lf 16577781943) (lf 963856087936139292)) (node (node (lf 10773096719422698307588) (lf 9150566962934502342742) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 136904298930389) (lf 7305793449980110340134) (lf 136904298930389) (lf 136904298930389)) (lf 3277089) (lf 123151745384488))) (node (node (node (lf 9463472261) (lf 954863182198259764) (lf 9463472261) (lf 9463472261)) (node (lf 30239992635415) (lf 972881982243979272) (lf 30239992635415) (lf 30239992635415)) (node (lf 1859749) (lf 999917877686157380) (lf 1859749) (lf 1859749)) (lf 3408241)) (node (node (lf 46732801122323) (lf 100060658925622) (lf 46732801122323) (lf 46732801122323)) (node (lf 1613893) (lf 7674737324360576057356) (lf 1613893) (lf 1613893)) (lf 140203773485287) (lf 139646432968715)) (node (node (lf 88521223397517) (lf 1035951066443415616) (lf 88521223397517) (lf 88521223397517)) (node (lf 14295916739) (lf 882806692772347936) (lf 14295916739) (lf 14295916739)) (lf 1720444884563509310) (lf 9371900838335818137628)) (node (node (lf 126456052375714) (lf 9150639022727563657306) (lf 126456052375714) (lf 126456052375714)) (node (lf 999920078253867210) (lf 7453376411968333201450) (lf 999920078253867210) (lf 999920078253867210)) (lf 3244351) (lf 1117012562409111592))) (node (node (node (lf 2751602697) (lf 131948912050228) (lf 2751602697) (lf 2751602697)) (node (lf 9076653869361651925158) (lf 8781650052977196253192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16040911047) (lf 3539321)) (node (node (lf 12282159251) (lf 8634031089679745056822) (lf 12282159251) (lf 12282159251)) (node (lf 5436399625) (lf 7305703368091958116372) (lf 5436399625) (lf 5436399625)) (lf 1085498367919390896) (lf 1080992560946429963)) (node (node (lf 2080595991) (lf 981902372551442508) (lf 2080595991) (lf 2080595991)) (node (lf 121510599237781) (lf 828753601907441700) (lf 121510599237781) (lf 121510599237781)) (lf 3383707) (lf 963864884028997672)) (node (node (lf 97318390292645) (lf 9372063010803357253738) (lf 97318390292645) (lf 97318390292645)) (node (lf 69825498701911) (lf 972886382974910512) (lf 69825498701911) (lf 69825498701911)) (lf 3195211) (lf 981879282806980652))) (node (node (node (lf 11543879812) (lf 1053958868151468084) (lf 11543879812) (lf 11543879812)) (node (lf 532509) (lf 8781316788803793485836) (lf 532509) (lf 532509)) (lf 1630363545429098570) (lf 5100601351)) (node (node (lf 14563844233) (lf 9150639002936354357302) (lf 14563844233) (lf 14563844233)) (node (lf 44535388872717) (lf 8191246163922941165590) (lf 44535388872717) (lf 44535388872717)) (lf 8121147479) (lf 85767007666204)) (node (node (lf 2886000675) (lf 1117024657037197388) (lf 2886000675) (lf 2886000675)) (node (lf 135804250415303) (lf 8781541981979301953572) (lf 135804250415303) (lf 135804250415303)) (lf 3195157) (lf 139646432870440)) (node (node (lf 4228243499) (lf 5903651732698609958920) (lf 4228243499) (lf 4228243499)) (node (lf 1144037465621479638) (lf 936856486981271620) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3490133) (lf 1008900880973955116)))) (node (node (node (node (lf 1597587) (lf 8634058105779951190060) (lf 1597587) (lf 1597587)) (node (lf 16107577516) (lf 7674638242969750470664) (lf 16107577516) (lf 16107577516)) (node (lf 7181459523) (lf 972886383914434622) (lf 7181459523) (lf 7181459523)) (lf 3408231)) (node (node (lf 5570207763) (lf 1117015860944044084) (lf 5570207763) (lf 5570207763)) (node (lf 5033730115) (lf 7674638245168773726220) (lf 5033730115) (lf 5033730115)) (lf 69826438324327) (lf 5100797963)) (node (node (lf 119857237680274) (lf 1008923970718318656) (lf 119857237680274) (lf 119857237680274)) (node (lf 7584096337) (lf 7674737332057157451802) (lf 7584096337) (lf 7584096337)) (lf 25233924214) (lf 1053928081825726492)) (node (node (lf 1368103) (lf 9150593984532266614870) (lf 1368103) (lf 1368103)) (node (lf 1117015867454570708) (lf 7674737338654227218470) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3227943) (lf 139646433067048))) (node (node (node (lf 10000375941) (lf 1035927976698888244) (lf 10000375941) (lf 10000375941)) (node (lf 11437512780695877238806) (lf 972885280778911752) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 129757540286628) (lf 8191264204709729747014) (lf 129757540286628) (lf 129757540286628)) (lf 3506545)) (node (node (lf 10182836931262867980292) (lf 1008906378532094006) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 14295801989) (lf 8781559983183671934988) (lf 14295801989) (lf 14295801989)) (lf 1974385) (lf 139646433067019)) (node (node (lf 121506572230797) (lf 1144037459110920256) (lf 121506572230797) (lf 121506572230797)) (node (lf 14430134419) (lf 118759605141536) (lf 14430134419) (lf 14430134419)) (lf 140204243271870) (lf 8486484144393913319452)) (node (node (lf 26940786647049) (lf 8855473106447699329120) (lf 26940786647049) (lf 26940786647049)) (node (lf 999919527894007962) (lf 855785096081817648) (lf 999919527894007962) (lf 999919527894007962)) (lf 3440961) (lf 1117015860944044072))) (node (node (node (lf 221195) (lf 117653516156980) (lf 221195) (lf 221195)) (node (lf 16711622839) (lf 6051198665889813790732) (lf 16711622839) (lf 16711622839)) (lf 15503777959) (lf 3359103)) (node (node (lf 117659959222418) (lf 9150548930943806783542) (lf 117659959222418) (lf 117659959222418)) (node (lf 1663051) (lf 999900282278887444) (lf 1663051) (lf 1663051)) (lf 811059) (lf 85766202261532)) (node (node (lf 6375596055) (lf 1008926169741606988) (lf 6375596055) (lf 6375596055)) (node (lf 990910679573217428) (lf 828759099465662500) (lf 990910679573217428) (lf 990910679573217428)) (lf 3293449) (lf 1116987273641295912)) (node (node (lf 97318390243469) (lf 5903588682303826657288) (lf 97318390243469) (lf 97318390243469)) (node (lf 12913153249393756520478) (lf 972891880533131312) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3440973) (lf 1080958476085526572))) (node (node (node (lf 385035) (lf 981902372551442484) (lf 385035) (lf 385035)) (node (lf 1564735) (lf 6272586616372495335436) (lf 1564735) (lf 1564735)) (lf 13355938164155175485482) (lf 94561490010123)) (node (node (lf 14564139169) (lf 119852807848000) (lf 14564139169) (lf 14564139169)) (node (lf 1495239061920055308) (lf 6051252716781923729434) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 8523800631) (lf 1008892084880834588)) (node (node (lf 11476967587) (lf 8265105231896812109908) (lf 11476967587) (lf 11476967587)) (node (lf 122609976533143) (lf 828759099599880230) (lf 122609976533143) (lf 122609976533143)) (lf 3227927) (lf 5100797992)) (node (node (lf 7449600047) (lf 7231844327605877866504) (lf 7449600047) (lf 7449600047)) (node (lf 193520556818464) (lf 936857586492899398) (lf 193520556818464) (lf 193520556818464)) (lf 3359067) (lf 1116987273641459756))))) (node (node (node (node (node (lf 286725) (lf 1053936877918847020) (lf 286725) (lf 286725)) (node (lf 62125695672361) (lf 7305649318299359805448) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709890961617) (lf 118760813297738) (lf 123709890961617) (lf 123709890961617)) (lf 3244383)) (node (node (lf 3288473613) (lf 1117010363385823284) (lf 3288473613) (lf 3288473613)) (node (lf 69823216672799) (lf 7674539165976971395084) (lf 69823216672799) (lf 69823216672799)) (lf 16175177963) (lf 126450682724363)) (node (node (lf 972878684649324680) (lf 136347495530560) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1663175) (lf 7453223280784909303834) (lf 1663175) (lf 1663175)) (lf 16712130791) (lf 1144000075715215388)) (node (node (lf 15235080355) (lf 9150593983432754987092) (lf 15235080355) (lf 15235080355)) (node (lf 9076798002144061472918) (lf 891813892429758502) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195163) (lf 126450682822696))) (node (node (node (lf 1409359877) (lf 9150593961442522431532) (lf 1409359877) (lf 1409359877)) (node (lf 12282388627) (lf 936849886690279432) (lf 12282388627) (lf 12282388627)) (node (lf 1859747) (lf 972886384317087812) (lf 1859747) (lf 1859747)) (lf 3441003)) (node (node (lf 14161191059) (lf 1144040757645852724) (lf 14161191059) (lf 14161191059)) (node (lf 15235326147) (lf 118759604977676) (lf 15235326147) (lf 15235326147)) (lf 13503584177088541540398) (lf 123151745286155)) (node (node (lf 15944730714125) (lf 1144031961552699456) (lf 15944730714125) (lf 15944730714125)) (node (lf 5839167571) (lf 7674593220167616217120) (lf 5839167571) (lf 5839167571)) (lf 136905708208312) (lf 963856087936237596)) (node (node (lf 88859811120685952419553286) (lf 9372026971011221946454) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1558297154224275482) (lf 999917875672891430) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3309867) (lf 1144030862041055272))) (node (node (node (lf 13221798021) (lf 5100798004) (lf 13221798021) (lf 13221798021)) (node (lf 105015777091735) (lf 8191246156226359771144) (lf 105015777091735) (lf 105015777091735)) (node (lf 13208400242012121219110) (lf 999917877820375110) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3252619)) (node (node (lf 14295474325) (lf 981884780365316150) (lf 14295474325) (lf 14295474325)) (node (lf 12027736550504384708614) (lf 828747003763834900) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1657386792661942320) (lf 1144031961552699403)) (node (node (lf 990879889489084556) (lf 1117021358502264896) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 186922681647172) (lf 7674728328156437577760) (lf 186922681647172) (lf 186922681647172)) (lf 3285391) (lf 9150638988642703196188)) (node (node (lf 10994736874783047434250) (lf 9150666047623862812768) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15101304989) (lf 999900284157935664) (lf 15101304989) (lf 15101304989)) (lf 3260743) (lf 1144046255204073512))) (node (node (node (lf 80999653353768227677749252) (lf 131948912148532) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12013887643) (lf 7010429357724455305228) (lf 12013887643) (lf 12013887643)) (lf 16712081639) (lf 3506559)) (node (node (lf 14563942551) (lf 9150566945342316298294) (lf 14563942551) (lf 14563942551)) (node (lf 12175328519691862294538) (lf 828753600967917590) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 1859795) (lf 1116978477548240924)) (node (node (lf 10625612834976808796176) (lf 1117015860944044108) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 52232641372183) (lf 909828290805055524) (lf 52232641372183) (lf 52232641372183)) (lf 3326221) (lf 117653515960360)) (node (node (lf 1062944631225090188) (lf 5682263782215928414216) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101321435) (lf 909831590682116158) (lf 15101321435) (lf 15101321435)) (lf 3260753) (lf 8264961094718503436332)))) (node (node (node (node (lf 286739) (lf 8265096202707324796972) (lf 286739) (lf 286739)) (node (lf 91880723694654925561987088) (lf 7305658325498614562824) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1013431976714764496) (lf 1071971072872398928) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3375457)) (node (node (lf 5435957257) (lf 1053962166686400564) (lf 5435957257) (lf 5435957257)) (node (lf 17047216310) (lf 7305631306099873546252) (lf 17047216310) (lf 17047216310)) (lf 16175177901) (lf 136347495333899)) (node (node (lf 10404098780955983101962) (lf 1008922871206674496) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1958087) (lf 7453250302382673575962) (lf 1958087) (lf 1958087)) (lf 17114783959) (lf 9150404801462079504412)) (node (node (lf 1351717) (lf 9372062998708729348180) (lf 1351717) (lf 1351717)) (node (lf 136904298930391) (lf 999900283486847014) (lf 136904298930391) (lf 136904298930391)) (lf 3178785) (lf 139646432968744))) (node (node (node (lf 4630618117) (lf 9372026947921477763116) (lf 4630618117) (lf 4630618117)) (node (lf 1387137825643986964) (lf 7231979435594699227144) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15772442819) (lf 972891881875308612) (lf 15772442819) (lf 15772442819)) (lf 3309935)) (node (node (lf 14161240211) (lf 1117024657037197364) (lf 14161240211) (lf 14161240211)) (node (lf 14161633475) (lf 7305793435686459179020) (lf 14161633475) (lf 14161633475)) (lf 16175194347) (lf 131948912050187)) (node (node (lf 2214830101) (lf 1080983764853276736) (lf 2214830101) (lf 2214830101)) (node (lf 5839151123) (lf 7305703374689027883040) (lf 5839151123) (lf 5839151123)) (lf 69826438225983) (lf 8043735265026314502172)) (node (node (lf 15436406946) (lf 9150593986731289870426) (lf 15436406946) (lf 15436406946)) (node (lf 122610379350171) (lf 7453277332776530870314) (lf 122610379350171) (lf 122610379350171)) (lf 3359031) (lf 1008926169741606952))) (node (node (node (lf 319495) (lf 123151745286196) (lf 319495) (lf 319495)) (node (lf 135802102669463) (lf 8191291192222633558024) (lf 135802102669463) (lf 135802102669463)) (node (lf 15504007367) (lf 1071975472529522768) (lf 15504007367) (lf 15504007367)) (lf 3449251)) (node (node (lf 10256632915856606773254) (lf 1144014369366573110) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 126458200121538) (lf 7674566191972782178324) (lf 126458200121538) (lf 126458200121538)) (lf 16175194289) (lf 1053965465221333003)) (node (node (lf 2214846487) (lf 1144050653250650176) (lf 2214846487) (lf 2214846487)) (node (lf 186922681532436) (lf 972891879459389472) (lf 186922681532436) (lf 186922681532436)) (lf 3482023) (lf 94561490010152)) (node (node (lf 128654404575394) (lf 9150666050922397696102) (lf 128654404575394) (lf 128654404575394)) (node (lf 53332690034775) (lf 972885283463266352) (lf 53332690034775) (lf 53332690034775)) (lf 3457353) (lf 94563100688428))) (node (node (node (lf 95118293049477) (lf 981901273039798324) (lf 95118293049477) (lf 95118293049477)) (node (lf 11946770586) (lf 7674512144379207122956) (lf 11946770586) (lf 11946770586)) (lf 61030076801099) (lf 981870486713761803)) (node (node (lf 12416458901) (lf 9371954895824997842998) (lf 12416458901) (lf 12416458901)) (node (lf 44535388921925) (lf 7674728322658879438870) (lf 44535388921925) (lf 44535388921925)) (lf 2023543) (lf 9371720694350722990108)) (node (node (lf 15033704604) (lf 1144040757645852748) (lf 15033704604) (lf 15033704604)) (node (lf 119311441748167) (lf 1071957877390688292) (lf 119311441748167) (lf 119311441748167)) (lf 3260687) (lf 128649974415400)) (node (node (lf 4228259887) (lf 7305586267904576503816) (lf 4228259887) (lf 4228259887)) (node (lf 140202699612375) (lf 1071961177267748926) (lf 140202699612375) (lf 140202699612375)) (lf 3391829) (lf 954857684640202796)))) (node (node (node (node (lf 1335429) (lf 9371909854331165917228) (lf 1335429) (lf 1335429)) (node (lf 16107577516) (lf 828759097586614280) (lf 16107577516) (lf 16107577516)) (node (lf 1013430876934635680) (lf 7674728344649111994430) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3490145)) (node (node (lf 1204243) (lf 1035951066443415604) (lf 1204243) (lf 1204243)) (node (lf 4362477601) (lf 7305658327697637818380) (lf 4362477601) (lf 4362477601)) (lf 69826572574827) (lf 1008906378532012043)) (node (node (lf 120407060603027) (lf 1117009263874179136) (lf 120407060603027) (lf 120407060603027)) (node (lf 6510223437) (lf 7305793443383040573466) (lf 6510223437) (lf 6510223437)) (lf 16577650871) (lf 981870486714056732)) (node (node (lf 11611185315) (lf 9371927891819419615318) (lf 11611185315) (lf 11611185315)) (node (lf 15101272277) (lf 7674728331454972461094) (lf 15101272277) (lf 15101272277)) (lf 3326241) (lf 128649974612008))) (node (node (node (lf 10000343173) (lf 963870381587218484) (lf 10000343173) (lf 10000343173)) (node (lf 34638307581975) (lf 7305793433487435923464) (lf 34638307581975) (lf 34638307581975)) (node (lf 1941701) (lf 1071975471724216388) (lf 1941701) (lf 1941701)) (lf 3441009)) (node (node (lf 46731190509573) (lf 954863182198341686) (lf 46731190509573) (lf 46731190509573)) (node (lf 5704884293) (lf 7674755338759085572108) (lf 5704884293) (lf 5704884293)) (lf 17114718443) (lf 119852807847947)) (node (node (lf 121506840682651) (lf 1053965465221333056) (lf 121506840682651) (lf 121506840682651)) (node (lf 14295916691) (lf 891813892027105312) (lf 14295916691) (lf 14295916691)) (lf 1720444884026638398) (lf 8043744272225569259548)) (node (node (lf 26940786663461) (lf 9371999951612480929882) (lf 26940786663461) (lf 26940786663461)) (node (lf 999920078253867162) (lf 7674737340853250474026) (lf 999920078253867162) (lf 999920078253867162)) (lf 3309887) (lf 1144034160575987752))) (node (node (node (lf 9740061023700435124228) (lf 136347495432244) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 9076653869361651925142) (lf 5534689831825006821388) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16040911015) (lf 3187075)) (node (node (lf 14429642899) (lf 9150539923744552026166) (lf 14429642899) (lf 14429642899)) (node (lf 5436383241) (lf 972874286467776532) (lf 5436383241) (lf 5436383241)) (lf 974947) (lf 1144046255204073483)) (node (node (lf 4228112411) (lf 1053959967663112268) (lf 4228112411) (lf 4228112411)) (node (lf 119311307415701) (lf 7305658340891777351716) (lf 119311307415701) (lf 119311307415701)) (lf 3178761) (lf 981879282806915112)) (node (node (lf 97318390292621) (lf 9372063014101892137072) (lf 97318390292621) (lf 97318390292621)) (node (lf 53332690001951) (lf 8191246178216592326704) (lf 53332690001951) (lf 53332690001951)) (lf 3342667) (lf 1008900880973856812))) (node (node (node (lf 94568470126724) (lf 1080980466318344244) (lf 94568470126724) (lf 94568470126724)) (node (lf 434221) (lf 7453160222693544607756) (lf 434221) (lf 434221)) (lf 1630363545429098538) (lf 128649974317063)) (node (node (lf 14564139157) (lf 9150666024534118629430) (lf 14564139157) (lf 14564139157)) (node (lf 1495239061920104516) (lf 972891878788300822) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 8121147447) (lf 954848888547082268)) (node (node (lf 3422871587) (lf 1144046255204073548) (lf 3422871587) (lf 3422871587)) (node (lf 119311441649815) (lf 972891879727824932) (lf 119311441649815) (lf 119311441649815)) (lf 3227925) (lf 100059853537320)) (node (node (lf 7449468971) (lf 7305604282303086018568) (lf 7449468971) (lf 7449468971)) (node (lf 1843297) (lf 118760410644548) (lf 1843297) (lf 1843297)) (lf 3359063) (lf 1035922479140831276)))) (node (node (node (node (lf 1597603) (lf 8855419034664868462636) (lf 1597603) (lf 1597603)) (node (lf 1466419) (lf 972874285662470152) (lf 1466419) (lf 1466419)) (node (lf 7181459491) (lf 8191246185913173721150) (lf 7181459491) (lf 7181459491)) (lf 3424615)) (node (node (lf 1812127763) (lf 1144037459110920244) (lf 1812127763) (lf 1812127763)) (node (lf 5033746499) (lf 972874285930905612) (lf 5033746499) (lf 5033746499)) (lf 13503584177088541573222) (lf 116553870213127)) (node (node (lf 1286173) (lf 1035945568885194816) (lf 1286173) (lf 1286173)) (node (lf 62128917192721) (lf 999917874867585050) (lf 62128917192721) (lf 62128917192721)) (lf 25233924214) (lf 1080949679992602652)) (node (node (lf 30239321546787) (lf 9371954913417183887446) (lf 30239321546787) (lf 30239321546787)) (node (lf 1794139) (lf 972886382303821862) (lf 1794139) (lf 1794139)) (lf 3260711) (lf 1008922871206674472))) (node (node (node (lf 11074117765) (lf 1053942375476805684) (lf 11074117765) (lf 11074117765)) (node (lf 105015777091763) (lf 8191237149027105013768) (lf 105015777091763) (lf 105015777091763)) (node (lf 1892455) (lf 8781560015069509140550) (lf 1892455) (lf 1892455)) (lf 3359091)) (node (node (lf 10537312403) (lf 1035927976698970166) (lf 10537312403) (lf 10537312403)) (node (lf 116561454579844) (lf 972891878117212172) (lf 116561454579844) (lf 116561454579844)) (lf 62129856716849) (lf 1053958868151468043)) (node (node (lf 121506840682637) (lf 1080990361923141696) (lf 121506840682637) (lf 121506840682637)) (node (lf 14698569923) (lf 999900283084193824) (lf 14698569923) (lf 14698569923)) (lf 140204243140798) (lf 9150566931048665137180)) (node (node (lf 1333091880732508196) (lf 9150621011627589025888) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 15101305051) (lf 891813893100847152) (lf 15101305051) (lf 15101305051)) (lf 3522881) (lf 1117019159478976552))) (node (node (node (lf 352267) (lf 119852807847988) (lf 352267) (lf 352267)) (node (lf 16644513974) (lf 6124985642184786214924) (lf 16644513974) (lf 16644513974)) (lf 131407143297191) (lf 3383707)) (node (node (lf 10805764245) (lf 9371909859828724056118) (lf 10805764245) (lf 10805764245)) (node (lf 58829979623499) (lf 1071957876316946452) (lf 58829979623499) (lf 58829979623499)) (lf 1666396739890462770) (lf 85767007567900)) (node (node (lf 6375858207) (lf 1080983764853276748) (lf 6375858207) (lf 6375858207)) (node (lf 972894631594852500) (lf 7305703376888051138596) (lf 972894631594852500) (lf 972894631594852500)) (lf 3178765) (lf 1144008871808172072)) (node (node (lf 130303739076749) (lf 7231754255613330292744) (lf 130303739076749) (lf 130303739076749)) (node (lf 12913288357932669026334) (lf 999917876343980080) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3457357) (lf 1116987273641361452))) (node (node (node (lf 385031) (lf 1008923970718318644) (lf 385031) (lf 385031)) (node (lf 35738356211759) (lf 828747003226963980) (lf 35738356211759) (lf 35738356211759)) (lf 1071986469458690250) (lf 94562295316491)) (node (node (lf 14564139145) (lf 123151745384512) (lf 14564139145) (lf 14564139145)) (node (lf 1712331) (lf 6125039693076896153626) (lf 1712331) (lf 1712331)) (lf 7986798679) (lf 1035913683047710748)) (node (node (lf 12013838499) (lf 9371909876321398472788) (lf 12013838499) (lf 12013838499)) (node (lf 9076798002144061571270) (lf 7305703377987562766374) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3277079) (lf 116553870213160)) (node (node (lf 1450033) (lf 7305631303900850290696) (lf 1450033) (lf 1450033)) (node (lf 1585320401457250336) (lf 118760544862278) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3391835) (lf 1144008871808335916))))) (node (node (node (node (node (lf 155659) (lf 1080958476085723180) (lf 155659) (lf 155659)) (node (lf 62126769446957) (lf 972867688592605192) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709890961569) (lf 1071967774337515594) (lf 123709890961569) (lf 123709890961569)) (lf 3277151)) (node (node (lf 5435957261) (lf 1144031961552699444) (lf 5435957261) (lf 5435957261)) (node (lf 11732417495893667069982) (lf 6051252709085342334988) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 1941739) (lf 128649974415367)) (node (node (lf 972878685320429704) (lf 139646433067072) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1827019) (lf 828753601236353050) (lf 1827019) (lf 1827019)) (lf 16712130775) (lf 819740898383806492)) (node (node (lf 12013887651) (lf 9371954912317672259668) (lf 12013887651) (lf 12013887651)) (node (lf 9076798001593970114710) (lf 909828290939273254) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244315) (lf 128649974513704))) (node (node (node (lf 2483101701) (lf 8855473077860397006892) (lf 2483101701) (lf 2483101701)) (node (lf 1466531) (lf 118759604944904) (lf 1466531) (lf 1466531)) (node (lf 15772475619) (lf 8191246189211708604484) (lf 15772475619) (lf 15772475619)) (lf 3457387)) (node (node (lf 10403111059) (lf 1080992560946430004) (lf 10403111059) (lf 10403111059)) (node (lf 13624729795) (lf 999900281742016524) (lf 13624729795) (lf 13624729795)) (lf 13503584176538450182190) (lf 126450682822667)) (node (node (lf 1946378261) (lf 1008926169741606976) (lf 1946378261) (lf 1946378261)) (node (lf 6107603027) (lf 972868789714862112) (lf 6107603027) (lf 6107603027)) (lf 1941725) (lf 1035913683047907356)) (node (node (lf 88859811120685952352403462) (lf 9372062999808240975958) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1558297154224209946) (lf 1071975469710950438) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3178801) (lf 1008923970718318632))) (node (node (node (lf 7231862348606289805445) (lf 116553870213172) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 135802505339063) (lf 8781541966586139164680) (lf 135802505339063) (lf 135802505339063)) (node (lf 13208400238163494748198) (lf 8191291228506517274698) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3375481)) (node (node (lf 14295408773) (lf 1008906378532192310) (lf 14295408773) (lf 14295408773)) (node (lf 14430036163) (lf 6051252713483388846100) (lf 14430036163) (lf 14430036163)) (lf 202317723467824) (lf 1053962166686400523)) (node (node (lf 990878240020267148) (lf 1144042956669141056) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 186922681647124) (lf 7453376406470775062560) (lf 186922681647124) (lf 186922681647124)) (lf 3318163) (lf 9371999917527620468764)) (node (node (lf 11611234467) (lf 9372026976508780085344) (lf 11611234467) (lf 11611234467)) (node (lf 14832803997) (lf 1071957878195994672) (lf 14832803997) (lf 14832803997)) (lf 3293511) (lf 1144050653250650152))) (node (node (node (lf 81000833945388945089052676) (lf 136347495530548) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12752142506) (lf 7231790286609372577804) (lf 12752142506) (lf 12752142506)) (lf 2040049) (lf 85765396856843)) (node (node (lf 12416376969) (lf 9371927874227233570870) (lf 12416376969) (lf 12416376969)) (node (lf 14698504387) (lf 7305703369191469744150) (lf 14698504387) (lf 14698504387)) (lf 1859763) (lf 774704901304713244)) (node (node (lf 10625756950164884652048) (lf 1144037459110920268) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12618104422856248672326) (lf 936849888569327652) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3162383) (lf 119852807651368)) (node (node (lf 1062946280693858444) (lf 5903624711100845686792) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 140202833862875) (lf 936853188446388286) (lf 140202833862875) (lf 140202833862875)) (lf 3293521) (lf 8633895976193365557292)))) (node (node (node (node (lf 548899) (lf 8855392013067104190508) (lf 548899) (lf 548899)) (node (lf 91882494582086001678942224) (lf 7674593206973476683784) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1013431976714764448) (lf 122060287705182) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3408225)) (node (node (lf 3288604689) (lf 1080983764853276724) (lf 3288604689) (lf 3288604689)) (node (lf 4362592305) (lf 7453205258689818394636) (lf 4362592305) (lf 4362592305)) (lf 1941677) (lf 139646432870411)) (node (node (lf 85232590831888008332066826) (lf 1035944469373550656) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1958111) (lf 828759098794573850) (lf 1958111) (lf 1958111)) (lf 17114783927) (lf 85767007764508)) (node (node (lf 29140078370853) (lf 8634058128869695373398) (lf 29140078370853) (lf 29140078370853)) (node (lf 15101272279) (lf 1071957877524906022) (lf 15101272279) (lf 15101272279)) (lf 3211553) (lf 116553870311464))) (node (node (node (lf 2483200005) (lf 100059853537332) (lf 2483200005) (lf 2483200005)) (node (lf 1499191) (lf 7305766411889671651336) (lf 1499191) (lf 1499191)) (node (lf 15772442787) (lf 8191291225207982391364) (lf 15772442787) (lf 15772442787)) (lf 3342703)) (node (node (lf 7748434236364146507923) (lf 1144046255204073524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15235375299) (lf 972885281047347212) (lf 15235375299) (lf 15235375299)) (lf 140203907735783) (lf 136347495432203)) (node (node (lf 2214830093) (lf 1117012562409111616) (lf 2214830093) (lf 2214830093)) (node (lf 14430150867) (lf 7674638256163890004000) (lf 14430150867) (lf 14430150867)) (lf 1720444884563640414) (lf 8486457122796149047324)) (node (node (lf 126456052375714) (lf 9371954915616207143002) (lf 126456052375714) (lf 126456052375714)) (node (lf 121510733373595) (lf 999900283755282474) (lf 121510733373595) (lf 121510733373595)) (lf 3424567) (lf 1035947767908483112))) (node (node (node (lf 581639) (lf 126450682822708) (lf 581639) (lf 581639)) (node (lf 105015642841255) (lf 999917873659625480) (lf 105015642841255) (lf 105015642841255)) (lf 15504007335) (lf 3473785)) (node (node (lf 10256777031044682629126) (lf 8265096208204882935862) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 5436399685) (lf 828753600833699860) (lf 5436399685) (lf 5436399685)) (lf 16175177937) (lf 1080987063388209163)) (node (node (lf 4228128799) (lf 1117009263874179148) (lf 4228128799) (lf 4228128799)) (node (lf 119311307530437) (lf 999917875270238240) (lf 119311307530437) (lf 119311307530437)) (lf 3514795) (lf 94562295316520)) (node (node (lf 1417261) (lf 9372063008604333998182) (lf 1417261) (lf 1417261)) (node (lf 69825498701915) (lf 7453376415266868084784) (lf 69825498701915) (lf 69825498701915)) (lf 3490121) (lf 954857684640104492))) (node (node (node (lf 94568470126724) (lf 1008922871206674484) (lf 94568470126724) (lf 94568470126724)) (node (lf 532533) (lf 972858892767887372) (lf 532533) (lf 532533)) (lf 61030076801067) (lf 1080949679992307723)) (node (node (lf 14563942549) (lf 9150620988537844842550) (lf 14563942549) (lf 14563942549)) (node (lf 44535388921869) (lf 972885281718435862) (lf 44535388921869) (lf 44535388921869)) (lf 8523817079) (lf 819740897712701468)) (node (node (lf 1335331) (lf 1117021358502264908) (lf 1335331) (lf 1335331)) (node (lf 119311441748119) (lf 7453376408669798318116) (lf 119311441748119) (lf 119311441748119)) (lf 3293455) (lf 131948911951912)) (node (node (lf 7449485359) (lf 7674521149379438624776) (lf 7449485359) (lf 7449485359)) (node (lf 17114587355) (lf 891820490707484740) (lf 17114587355) (lf 17114587355)) (lf 3424597) (lf 963864884029161516)))) (node (node (node (node (lf 1597573) (lf 8265123224305089069100) (lf 1597573) (lf 1597573)) (node (lf 16107577516) (lf 7231916385199915925512) (lf 16107577516) (lf 16107577516)) (node (lf 1859683) (lf 972885284402790462) (lf 1859683) (lf 1859683)) (lf 3514795)) (node (node (lf 1543675923) (lf 1053965465221333044) (lf 1543675923) (lf 1543675923)) (node (lf 1441187619047604256) (lf 7305676342096147333132) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 62129856929839) (lf 1080963973643681803)) (node (node (lf 14698127515) (lf 1144030862041055296) (lf 14698127515) (lf 14698127515)) (node (lf 7583965261) (lf 972885281986871322) (lf 7583965261) (lf 7583965261)) (lf 2039929) (lf 1008892084880932892)) (node (node (lf 11611185285) (lf 8634085150467459645526) (lf 11611185285) (lf 11611185285)) (node (lf 16711885013) (lf 972885282792177702) (lf 16711885013) (lf 16711885013)) (lf 3227941) (lf 131948912148520))) (node (node (node (lf 11074084997) (lf 981884780365135924) (lf 11074084997) (lf 11074084997)) (node (lf 11437512784544503578662) (lf 7453367386077380771848) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1941669) (lf 8781650085962545086532) (lf 1941669) (lf 1941669)) (lf 3457393)) (node (node (lf 46732801187861) (lf 963870381587300406) (lf 46732801187861) (lf 46732801187861)) (node (lf 5167947781) (lf 972888579582279692) (lf 5167947781) (lf 5167947781)) (lf 17114718439) (lf 128649974611979)) (node (node (lf 86322065875085) (lf 1080987063388209216) (lf 86322065875085) (lf 86322065875085)) (node (lf 14698602707) (lf 909828290536620064) (lf 14698602707) (lf 14698602707)) (lf 140203773386943) (lf 9150548916650155622428)) (node (node (lf 22542605918217) (lf 9372026973210245202010) (lf 22542605918217) (lf 22542605918217)) (node (lf 999920078253801626) (lf 8781541985277836836906) (lf 999920078253801626) (lf 999920078253801626)) (lf 3350935) (lf 1035951066443415592))) (node (node (node (lf 1122436) (lf 139646432968756) (lf 1122436) (lf 1122436)) (node (lf 9076626847213796245654) (lf 5682263784414951669772) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16577781959) (lf 3219847)) (node (node (lf 14429905047) (lf 8043744286519220420662) (lf 14429905047) (lf 14429905047)) (node (lf 180325276237892) (lf 855785094202769428) (lf 180325276237892) (lf 180325276237892)) (lf 974931) (lf 774704900767809564)) (node (node (lf 6375596059) (lf 1117010363385823308) (lf 6375596059) (lf 6375596059)) (node (lf 121510330671253) (lf 7674593222366639472676) (lf 121510330671253) (lf 121510330671253)) (lf 3211529) (lf 1008900880973791272)) (node (node (lf 95119232770189) (lf 5460866824533992112136) (lf 95119232770189) (lf 95119232770189)) (node (lf 69825498701855) (lf 8781541988576371720240) (lf 69825498701855) (lf 69825498701855)) (lf 3375437) (lf 1035922479140732972))) (node (node (node (lf 139275) (lf 1117009263874179124) (lf 139275) (lf 139275)) (node (lf 434205) (lf 6051225687487578062860) (lf 434205) (lf 434205)) (lf 1630363545428901930) (lf 136347495235595)) (node (node (lf 12416458889) (lf 116553870311488) (lf 12416458889) (lf 12416458889)) (node (lf 1495239061920104460) (lf 1071975468637208598) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 8523800679) (lf 963856087936040988)) (node (node (lf 6644097059) (lf 1144050653250650188) (lf 6644097059) (lf 6644097059)) (node (lf 135804250415255) (lf 828755801064947750) (lf 135804250415255) (lf 135804250415255)) (lf 3162391) (lf 981884780365135912)) (node (node (lf 4228243495) (lf 7674539163777948139528) (lf 4228243495) (lf 4228243495)) (node (lf 53332689952801) (lf 1071964475802632260) (lf 53332689952801) (lf 53332689952801)) (lf 3424599) (lf 1053936877918748716)))) (node (node (node (node (lf 106663500726404) (lf 9150566939844758159404) (lf 106663500726404) (lf 106663500726404)) (node (lf 3691421747) (lf 855785093397463048) (lf 3691421747) (lf 3691421747)) (node (lf 1892579) (lf 972891881472655422) (lf 1892579) (lf 1892579)) (lf 3457383)) (node (node (lf 10134659219) (lf 1053968763756265524) (lf 10134659219) (lf 10134659219)) (node (lf 13356277955) (lf 882806691430170636) (lf 13356277955) (lf 13356277955)) (lf 110621361578709332567834670) (lf 116553870213131)) (node (node (lf 18143888236565) (lf 1053959967663112256) (lf 18143888236565) (lf 18143888236565)) (node (lf 12396716473473078755344) (lf 7305649331493499338784) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 3080313) (lf 1116978477548437532)) (node (node (lf 56628540153895) (lf 9371981935014948159574) (lf 56628540153895) (lf 56628540153895)) (node (lf 52232909840411) (lf 8191246172719034187814) (lf 52232909840411) (lf 52232909840411)) (lf 3309863) (lf 1035944469373550632))) (node (node (node (lf 13221601413) (lf 1080963973643681844) (lf 13221601413) (lf 13221601413)) (node (lf 101717107957927) (lf 7453376393276635529224) (lf 101717107957927) (lf 101717107957927)) (node (lf 61029808365639) (lf 972891882009526342) (lf 61029808365639) (lf 61029808365639)) (lf 3391859)) (node (node (lf 14295408787) (lf 1053942375476887606) (lf 14295408787) (lf 14295408787)) (node (lf 1630279) (lf 999917873928060940) (lf 1630279) (lf 1630279)) (lf 202317723713616) (lf 1080980466318344203)) (node (node (lf 121506572181645) (lf 1117019159478976576) (lf 121506572181645) (lf 121506572181645)) (node (lf 14698569875) (lf 1071957877122252832) (lf 14698569875) (lf 14698569875)) (lf 140203706269886) (lf 9371927859933582409756)) (node (node (lf 1400875) (lf 9371981940512506298464) (lf 1400875) (lf 1400875)) (node (lf 14832853205) (lf 909828291610361904) (lf 14832853205) (lf 14832853205)) (lf 3547567) (lf 1144040757645852712))) (node (node (node (lf 614411) (lf 123151745384500) (lf 614411) (lf 614411)) (node (lf 12819259563) (lf 6272559594774731063308) (lf 12819259563) (lf 12819259563)) (lf 9076870067985174806694) (lf 3408255)) (node (node (lf 12416376981) (lf 8265123229802647207990) (lf 12416376981) (lf 12416376981)) (node (lf 12175256454401242972170) (lf 972885281584218132) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 2023651) (lf 963856087935942684)) (node (node (lf 1318945) (lf 1117012562409111628) (lf 1318945) (lf 1318945)) (node (lf 990909030104334484) (lf 972874287541518372) (lf 990909030104334484) (lf 990909030104334484)) (lf 3195149) (lf 100059182432296)) (node (node (lf 792728653582860428) (lf 7305541231908302716936) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12913288357932668993566) (lf 1071975470382039088) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 3490125) (lf 1144008871808237612))) (node (node (node (lf 9961448981879765155846) (lf 1035945568885194804) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 69823350956087) (lf 7231817308207136849932) (lf 69823350956087) (lf 69823350956087)) (lf 1071986469458690218) (lf 4295393291)) (node (node (lf 828750302433935496) (lf 126450682921024) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1712327) (lf 828750302701420570) (lf 1712327) (lf 1712327)) (lf 7986798647) (lf 1053928081825628188)) (node (node (lf 15235063971) (lf 8265123246295321624660) (lf 15235063971) (lf 15235063971)) (node (lf 8191327264458147414166) (lf 972874287675736102) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293463) (lf 117653516058664)) (node (node (lf 35737416622121) (lf 7674566185375712411656) (lf 35737416622121) (lf 35737416622121)) (node (lf 193520556703776) (lf 999907981276201030) (lf 193520556703776) (lf 193520556703776)) (lf 3440987) (lf 954857684640301100))))))
set_option maxRecDepth 524288 in
private def p22434 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34fe2f683d31a7b183c1fc4d3b879e0e9a69cc6510a3934de1e08d35822e0ed2699c4250846007a698c331076534be27083b29a5b137c21d4d2b839211fa694c0f502851a9e0e482668d0b1a1413786a69a4f17743004d2580be016468e4d2388f2348628c8d1f8c96189268ec31905ed346e2ff8d198c96147268bc3270751171e02685c70b86151c2b580090345345602f85668c7f18fc2224cef82ca33bc0324a9b807e01c22e2c08d0102022c54d40d180960d9465d85c501a1344e09580649a2307b414982869a1f109c23e4d0d83da0a4c2b78d0b8b6a0a1a684c08505e200b431c4d07878a0522682cbd305a22f32681c03300e134060328cef02cd3336149814f199933fe19b83bd07c60eca1b8c0db06e20422676c48719d910be2028528885b10bc2164cfd878e14a2120c241049a0aae15582a909d50f7e30383de99f70a9415e4cf9896214e267bc327074533d60fa856a99e70a34110826c813f027c06d4cf182ce019c677c55f0b1d33b6210848099d702ec2ba8560997f32fc0b34ce985e6019a2cec0cf0b3a069a267c4cf0a51339e14f82bc99af00cc02b4cbd86ca0342659c567196532b60be819883bb0774294465d8a1a14e229bc5370519196609f85288caf17e426e464580ca19142b04655827a14a2152c2a5054613aa326c50d07d214e2322c55900a9190e30a83f88c830c9c31ec2b5068918e602c8cbc8c5f0134656462d809a195a108c1ed042115de0a685768c57016466b405580920152086c05b0219068602681a080d30164034406b80b201aa0e1c05d0385043e02d810e8223016c088406580b20192170c05f05c10b1602782c4834f01340d341a3809a068a0d2c04d0349034602580d0819f012c06740cd8096033216fc05f05bd0b8e02f82e280cf0164033461d86320bd20e2c05d03890b9602f82e48c2f193432045f78c9a18722ecc64d0bed16be32685ae8b4319342d045d18cb217622a1c6450a85165e32285968aeb19142ba45678caa159a2dfc6550ba116f62df85bc8c2b185c30a46038c2e180a2fcc6170bf117ce30b85f28bbf185c2ef45cf8c2e173a313c6390c4d187e31c861e8bbb18e42ee45cd8c7217322a4c65d0a91188632e86208c33197430c45b78b6e18ba305c5b70c1517a62db85e88c13182431646078c56181a2c9c62b0b25137632184dc8a9318f426e40118a9200422a1c543002133360448049199933860a58ce0993f141c64f4ce58b220592671c42305613336666805499c3016c04c811f021910b6216801e8b6715ec2d94cdf895614fa2dac6090b69000e0ac80028bab16dc2ea45838caa160a66ec1791969336e06980ae8adb0c2c22f407f8ada01fa66cc01500ad32f665e8068996b11540d645c18b0a170231fc63f0c35263e4da89a907a6263a32bccb500fd174e32b85d2996f01fc65b80ce99af008c03445718ae201fa2b3c56700fd32b665681a28c7f196431f84dc99ab134410c459f809206dc01380548aef02240dc81eb0005084614982108ab712ec10c40038092000c304859f034200340028576800701242ad857f000532d665a81a48b4b18242d245c98b6e1722669c4cd043132f665e807e99a300f40eb8ccf82f606622b4c56900fd333665f81648b1305e42c44ccb86560f341d24cc9864e0d120e0c05d0381331e2f485b70ac916ee32585ba8a97152c2f4454f8a9e17ca2fec6590bf933161fd8c770a39192e326864a8adf15bc03f4cc38bf2185c33245ed8cb217b2660c4f907a614ca32dc65d0cb632522cdc6450b3532fe2c885598c8a1562654c04b00fe32dc068455f8cae157a107cca9041d168e32b85a2996b32d42cd4cbd8ace19542ae454b80fe152c2b8456b8ad601fa2e1c6450b8532ee14e83650589027604e85448007015400180cc997300dc02b45458a8a01fa2bdc6450af532de2bd8cb58c8a15aa2a2c5450ad9329e02a807f194e15522c4c243035515f631585888a8b15142be80cc8b3319542cc45858cae1612659c58d02cd32c6047816500fe329c2c6459d8afa18ac2ce4577819a01542bb86550aa915ce32b85728a8f151c2cf4caf8cbe188e32c8622995b167c03f85470add32ae1068ca980fe169c653c6550acd32960bc81ac8c6f198c260854d8a9a18da651c03900ad31862778c60994312bc29d45b1863631ea2a8c5510b61327e1c48524993b060c0c284ea993717cc28e854f8a9e19422a9c5530cb5326606b8256992f13c428c4c9589de14ca2d5c6590b55154e2a986470a39324e27e82c306cd3246277851c991f13ec29945ad8cba16b2646c3f90bda19643074c8b865e0e2c644c3c7018a0d6a643c327068d190632084dc8bdf19342f74c858a0614ea641c5eb0bf719742fd45f58cba17d2640c26904d6089c0e644c9899214a263fc52f097e31f632d865d0c6131ee28c8c7987f231de325864d0c2131d627d827f046d31ce192834498e3004c00d82bc82fb05f40bd826c98df09b4636c17b039917162e28c6b8c5615f2634c44d08ae13aa0bfc17d02fe13aa633c4df09ca0e021c2c5030a490dfe1c284e106fd319616e847698c70b741d44c618a3614c43238c5f8cba196a62ec0ad0235316e27a851c98b30ccc19a801e98af06040d94c55879a314e19583a2989f0c5462741bd833e06f2628c31706362592627c2c305ad) (ReplayFast.packedGroup 6 0x9dc137871c9d6b09bc38a4eb384ee09bc3904eb197822cac1fb8bc49d5f067c11d4ead84562b5a755c495093626ea4bcc3cf07a625e2754c49509362282753c3271b85346e1938dc309de346a752c34506ce0b3c1fc4ea3803e08a4750c33b09d53a7e2818cf899070c9c68b8c8306893a7613d865a9d3727041e789b29d3309dc3834e9784e61bea6c6cd8d144d18362fd860c9d2b097407f4e938bf6345a748c30909a53a3e64d834c813f027c0834c7787fe31dc28f4e7b9cf611ea746c2c3088511ee20c849b08f53a2e24a85529d130f4c1fd4e878bb20d9a0bdc17b08753a16648851909e6221a741c5f30ca23242740c49518c139a6380827310a535b67348c5a9ad3213437888491ad204b46b64e7f8e0a09cc42b4add832e10ea56bcad715ba14b456d4e7d8c96324273dc6170c4939e624c8d909cef09dc13787169ceb09dc39b4e7389de126c20c8d2108f5347e68f8c969ce339bc13b826f0e2139be37a8273108d39b637f827310a139ae281853c8e3709bc13b871a9cd3347c23c4d0181063402678c08319e103460ad80d086d713cc1b54e29891238a226ac49509a937660ab8dd89acf05ac6b34ce9810e33a2689c02b1a25084604782109977013c65d4e5d87823972726c3bf1c9908fe0c1823e9ccf09fc6474d35878234d2315c0810c5535062438d409c4f113c7134e6580e6398e00a81cc9cc3149c29c853f09c2098c1da4e5f883211e272ec117076d396e2938e59822e395e1da84e904d939561988e53818a0d7a727c31907f139167278e448cfb09bc13a867c9ca3017c3618c550d8d393e1378275091e19f2726c1171c61392e11082529c93346c62a4e478bbe18ea722c67f091e09c433d4e4388c61a1211fc23f035d39060bc81ae9c7f131c6c3851e9c7b13a412b4ccd804a333204fc09f021135861f68d609c770104064436b864a0daa71cc3c306b538de27e84f309f2273a71ac5150a260b32719c26d03a631ba322c0230c8938c619883b49c5f021c31c4e2d8856007a2a9c4ef0aa538ae14d82ed05bd2d760c081cc8c8b02043224b5596aa06e45ae4e2983920782713c4df09ca389664e81ac80df075401f806e834711040d14e23859e29322a9c5530a5d33c60158cf09bd305c46f44e21870e0e6a688c199087515fe2bf85b51a21387e0e085a51b2933be0418cee9c3b0c9c7054e1b8c2a0ffa70cc43916cd385e0ad8365019d16ee14b85bb0a3d38560ad80cc9c272d0c16a8b48976b098c5da4d3986ce17e469c4bb783f207c45db4b5d836e2d72708c51504b133c60958cf0880b101426749fb93f627fc16789fc93df0b3c4f74e0f9b0e12fa706c32309d5152e2a5831e8a9f153c28f45cf8b9e0b5a705c54f068938262aa80549c0f05cc317465b8cb63242702c48d0a5137a60da8de89c07292417889e2997f045c6f24b4596860b4c5a2459f997e167a0bbc1b716cd05d60bb81750a91380628c85490c8d37fe27284df0705173e2e7865093e7008c65349e7886a14a24f2c4ef0a5d276e1df852893b327644f389d7024227924ecc9d913b604944f949d98256047c4ec4dfd944637ee16982d517dd37e652782d318892d565aa81bb16f937de0da81b7143937d629986438c8619926f9c3c1022e050a6f8c3c10a5137be0cf8b9a9bdb06e40db8b5a9bd70b445f9465789fa195c6494d11829e34426f4c1eb0c5d379e27284e90315379611082689bc705c40d1c1f9034537861e383589bbf005c00e8c5906b93776287853a9bb732740d54dd9873e04426ebc04b02b615ba1bcc2af09d502a6054837901b537562db84a09ba72304137883e9ba3189c2394dcf8c4e1802257c4af1b9b142c29c4dcb865e372628a84ea9b8f0f1420844d5879e135426c84d708e632bc29744d5879e13546e14dc58a4e05140a1803b00e5370e1e783a29b83124c20c84729b7f28245c18dbd85a22e126ddcb77170e11c45c74ca18a1632826dcc2ef17e536de18b84be9b6b0e346ce4db398be14c226ec4dd0be60d12565c2dd18a92b165658ac50242298a6d8c52703c536be25286090add36b6563812114b536ae16e84729b530b741d143fd8cca18541fe444b889613aa6d3c54d097d154619b83ed077508e611c85510ca536963288c5a9b470fa42074da1879e0e926cfc3c502d605126cec5070a49366e28383910a4936660c081ac9b2f00fc0394189830e06242754d9580ba07a42b74d9383aa01ca6c8c4f70a61363e268821a9b1b2fd416a8c088cb7196c3234d35866e34d26c5cd1f08e936262608d878a9a193a6c2c5ef0c49360e01182ef00cd36061cf82de95df0b545774d7f811a32da0e2c471038935f623884a2996f012c65b4d7b885235e628984ea99b333640d64d77814e036a6bac47504f606fc13344d58c0619943008627092a11cc26a852e9ae708841334d71893231fa6b7c325068d35a61928d689adb0f4c66083fb1ad718543324d6999820d1c2f786609acf0e641e2840e9acb0f0c2944d6387860d626b0c3370769357e24a85309abb0f142944d5b891e14a26acc54d098d355e01f82a1057935561e783fa9aa70cc41af4d51822e051a6a7c5d10c1d353606b8515070d352e28a82548c43188423b4d49865e0d726a3c32f06b5351628a80d704a9350e0e4826c88ef125423b4d41884211f2310c6210bad)) (q (ReplayFast.packedGroup 6 0x36426b9c2210a1213aa0bdc17b03991976436887910de3c4443843af986219746b98f0b122a30c478a88b5043e12bc4878419075e13d44858cf90a1a24241958e009ae730c41d78d731e16242c48b890d079e0b6c2308ef7121d3c461e78ef69e1709bc32e4c7998f2324232ec3af0cba3c4432e83af1ae7122c6b9465d986221dc1d7886d05b621bc78584af10e2106464b86490bfa188c62a847310d6124432e4f0b986221bc1d7886d10f20f3c16d8ef710e20ebc618886d10f20f3c17582ad1af621e44238833051a09fc12e8bea9def177c6578eae98630ebc618848b175e14a41758cf91d22006c15782a109c610ec0e98f0b1ded3c46245852905d60f1467c8e9100360abc15084e3023638cc21d4f0b878a3c2a5d7c48b175d3bde233848b18623c541d782eb175e33e4748801b002e0abc150850d0876036c12e8cb90736074c77b81049df71ba40c346e7855a3c420c3c1870dcd1ba613782770dd13be613a88109def3c5467c850d01b6138c06481070a5204d41364c31891630c277ac84f04e21f5a732c1ab08bd30c62338c309c1739943ec4c3198623bd417e8e0b0e3505ee212817a9037206c13a888c905709d44154ef5875e30c416d8ef51df23bc477d8ef51df2346c77b4ef9911a22a468d88969deb3be44554c3188ce0ebc6188d739ae614a41e282eb1d22006c15782a119e6398e0e9843a8ff709bc3fd4e0b82d6371a086c10d0b0e15d405d4d738e0a0baa61bc27b1ae51f563ea884c9863382c61b8e631e5a0ebc16d82eb05fa0c24150846118623a9c1e786030cca3abc137893e9d5f126c27b852e986326c44af849b056a0c546184e639cc60b6c2308c9104de192475789329cc70ebc16d8d1b08c23244324862304de177c4944c379c160ebc16d82eb06120a842308ef51122226c4338e63079e0ad461b4ef59dea225468fcd1f0bbd3bd668d8c9111163abc3244e0b9c163bd479582db08c23cec137894109e20ad418a8d190bb60bd279dc26f120d382e1d7889311620c9c4348461114a0ad47058c969e73087c7004f3784ea205a3fdc2750ff53cd613782750fe11f7613887dc8fab09c43ea4f33909609c43e94f318fbe3cbe13782750ff91f7e3ef827110ad3cb613789389e5709bc49d4f29823a1c6a793c4e31d953c961108f0a9cc3141c2754cf3823633cc13543af89160eba72dce5b06123982791c27110893c861e9852e9e3f09e437e4f0f833e0b0c5be4eaf8c46177a73ec6150bf217cc27c832507a63a92739c2210a26095a732c27110a1398e458849b1145396679088569adb126c44a4c818a0614e2374c2750dd11b9e37382710de101d601e80748e3f0f0472c4379855a0de2382c01d002e1c122efc419093611ca0c3c2730e3d03762ef8e631cca2d7408b814505ce007c1da81471902061c27080dd01da095c1464d6984de348e13a87ec9a2309d43fb4baf84263a4238fc2790f95177e00c81cc85f3177c17c4705855e0a84688446f857a10ea1d8c03d00e10ebe23383af1be239c21d7c3b11a4614a41d7826d09c633e21d8c3b11be211bc7668f1e88df3b341398ecf076337c438d8d231be20fd41d883051ad21c14390871f0de21b6c277851d0c8e317c2d68d6d0e0e097410f846f0e260a3413384e3070e11840658eaf0e3111be62f84ef064a0f4c2a489e508de2eba1d8c4e9076209b26b6c71f09de08841368267076209ec66085310e26126c6b687188e0b1c1413787028e0b09bc38284ef0a3a191c62f8e730dde3bbc24d84610df939ce110826d04ce0ec413d8cc10a621bdc24d8d6d0df935a669183051be209cc739827705b6215c4228d69105e316c32482b51e1d35a673e84ef044209b413383b104f635a42988f218936213a78fc7171e3b09bc37d4ecf84ee2132739c27710a935a6110826704f635a46b6c51301ae0e1a691cdf11ce63c5c38d8f03095e3c540df82db1d9e348c3778d6d0df93b3e13b8f15095e06fc16d82731dbe20bc6b6c4191ad939ce2338e731be21c6a739cdf11ce609dc76781bf05b609dc2308d239a463c6e13787189a4710642788d229e331bcc13988449d9b0ef42944e73837e37c416d84611cfe3b347398ede9d230bf47484f0f8ba217b47874f178a060c2429c4f1585163c4e287853c9e230e441be4f0f869a04c417c4d7b844235ea76bced7115533ce08d8cf29e1b0c9c7754f0b823609b2784c50d09d53c1e288845e9e0b075c21d4f039da23b32780c49507b2154a69ec5fd1a793bfe137892c9dfb09ec11b422d843e08b277dc26f12693be613789469def09bc4a24ef584de2532779c26f125d3bc6137892a9ddf13ec13f85309dcf0a2c7734eed8a220df2775c41909e23802774c50706f93b9e28785409dcb142c20f845e9cf7106427b8e7a9dc7373c1d44ee18a16117a75cc86d1d7221ca76fc6fd04e6213a76ecebb1cfb39f43304edb89ca137c1be4ed9814e046a76bc27f10793b56159843a9da7032c1bf4ed184ee3b3e137871e9d9b1c0c13988549d6f3adc7344ecb851a09a275cceb910f1348623b84ef1a413b2644884d511613b1e325851e9d673acc73f4ec584f6042c1344ec384de2442760c10b04f6185c10e82689d7f188c31984be9d7b0c6c25f4ebb89ee12642974eb990ea13544374e6d84e6212a38dc71b1cd93ad613b8eb49d6f) (q (ReplayFast.packedGroup 6 0x3cbc1378c9104ea344432386510fea317c73e8eaf0fde1f4e1e58d348bff1f8c40a85ff0fa61f9c43388771122320c45447e78fc620542ff87d3103e3ccc5ae8327056a1f9c66482dd0be6369441e481f8fc6202640a87ce8fa7217c41c889b10de1f4c44447e38bfe04747c2882504ea1f8c40f88291012320e1938c9a8fcf0ad418a8c828fc709bc13a87e710021f8c27a82b5062a147432486510ba217b430a82fb069a0fe41ff8f178056054467747e784de09d43f587d3064e1f9c64dc2b5062a0b74641c34505ea17742f8482584ea209440187e5102e1f4e15a84f50fa5197627783cf0cb91f4e64d8cc88cbb0c5463d45ff990620542ff8f2702163e3478a83cb0cba1f5479983270fa6183c1fc831b1d91197642c886d10e63c5c43745ff990619743ea85ff1d4f219c458889111520b7415a83151d4e349c17a45ff9e663b1c2ff87df1c162d7416e8ea698df3dec6378e49087600542938f949f2f368468b886905ba22aa32ec81510b221b443982dd1d72118432e4c8399061fea7cac073028d384606b8e109f270c9c6314f9186323d927c7c17b039a3e2600a801d0579320e7c48f2702163e1413a826f1a221fac3f882dd056a320a7c6c28b096237727c5c2b511f535e620f8d789f133e14797827504de3d3c68887eb0fe20b7468d4da1864e36827c3c2b512cd3e1640a8d689f070fb469a4d8b9b16146a7c0c7fb0fb93dfe6b487ce9efb08146c4454f844e099a1a4c54f06913c1e1658f069ef7139c2128e489ef313c445247cf8f9e09c44234985935a0c9c4c24f7580320d0473249e79afe099a001c1f7046a022c00148f189de13d427888f0902b0f1c4f388149edf22ac1e7888c902b208440a4f2385ba0c547b44d3d99960f3469e4f1785ba0c547ba4e55860e3c5a40ac3c71caa2052742c5190ca218541fc83191d91205664588148f9309c43e44b5d9e461f3240ac3c71d0a3d4c40a8b5d1ede1f527b9c419092611d27b7cf731152224445688671ede22127b9cf771d923dcc2d84f7789ea13cc41a4f7587f218341d34f739ed60f347994f6b8fa209c44244e85878e3a141988f6a9ee30c1c1dc4e8590423a12743ce870c213cfe79f8893079a221a79fc3d3079e21ea742cc8b1d09383e18b8e0e9d0b03147424f018ec209c43a64ec98fb609c44294e85878e3d541af84e91e7e042c40a8f011d0a22b4454889110ce0b747644e8586461f4c3248e849e03222443e8897113a226c78088988fa717f43e9827110a22114631884a8fa71f643e68c630fa5205640a83c713cd3d9e6bf82689ca70fdc5ed4b419682307c1fb8c209aff089c114801e916f017c6bf4815878e39541e38e53078e20547a9832f16ba3d3c41088b69e7f03141e381471c92005403948b78ff622dc27a826f04ea344479f8f670fe122de13788b9116622dc46088bf1edf0c6c774c2dd1ed12d76110828b0a1e099c0e6818909d213841e3828b04ce2d7412c8e4b01d63ba240ac8151edb0cc41e38f6b822e0ee41838e4c9e9b12544f24815902a322c1f94e65844e1094275482b85ba135240ace65102a3d3a410c3c71e9920564158f5504ea20b4410880b06320b747b48c8b10293da61e68d3d18a90276025809c9ec30b747af4d758832126c6ba8d909ccb3cd47a78e651eaa09bc13a8d111ec213547b3c2dd0fd53d9624a84be9ec70f4c32189e49ec3201c16e8807079e0c847afc315188d3d761e989189eb7346431a4f5987b227926c4cd8919213d5e24c84be9eab0f1c7a9c48b0a5139961838e4d1cc93d461ec852e9e9f09d413787f29d8b1424110826716ba3b127a6c3971dd13d2e058815f02853d260858f2784420a2c1344f1f837e3bde110828b04cd03761e080dd0e3d30be15082ea88f30cbc23c46e986ce17642ff42ad8dd20bac15082ad030e0ebc7a3871a949b30bc62082d1149934461378d109dd303141b04ed1832e065400f418788ce061a762c25b1c951c1613f8cc088f30e247744187875e3b140c386e9075e0b6c1758ed1095e33e4271850d0e0a224444d88a3110a106462a86010c4e11e40df801b091609b429483c702353b46374818705b61c14448889b11620f3c77b846111451c1637482eb05420ab41d78f470e09399617582ad05423d1a3eec7dd10a9398e472892f04fe26e2382c1871da10abe1ec83cf1335061e37483af0e0a399467c84e305d60a841568f4705420abc00d811b030e12341368e631d2139fe78f87d69ccb1c1437482eb05420ab41d78f4705d60abc156801b003a0c2418282db023639fc68f8edf1af63c9c7324f47878e394a7a2c1d309a53c961108f25014209b2724c1cd04d91c1637483af04ee1c147628cf90a1a13b416d8e49078e14a4246826f1e7f147432482750bfa1fcc3f88c550fdd392616d826f0e2e1c5472487128e0b0ebc76286e905d609dc1d78f3f078e38143824f43862a0fe27a0cb890372289279fc2db04de1c5c390871508c20f3c77b87189e7b09d43fa4f3b8442372a762c3c31d893c4627382669e1713bc278896c9d87144427546e99d860ebc72686e91d860ebc72681869d8b0bf41ca840c9d870ebc24689da9c0318942fb8444808b0efc198804500820d7a64ac3cf0bfe198469d8c319d8a3252382c48b0e090ebe61883af1d8621ca1d7c467075d32be24d85df195e) (ReplayFast.packedGroup 6 0x11043de423989de08e46484a2994522f12587cbc717da28ac6668b3e8f8f0a8c14f825d044235346f282a504a204023dac13f027a04222cfc03f0b3e134c6c98529027609b4135822105191e8612e82471c220fcc188479f9922154c32485ed069a1e7c24d87a08b3f00fc15e82a3053e00746388d5d19ae047424884cd0a5206b41e0813f027a04ec18787b50f8609a41528ecb048e2cec60781510b3d1f0e271822106fa097406d81068f6b353412e8ecb051a2c3c3bc821d14521e943bb87b504fe3e945f387bf8f760c543cc47b58f060f3c3c047a58f8e1efc3d287b51e1a1f0a7ebc51316d613aa6f6c26f1bd9029e1cd80d5017a029c0574ded90f2332444947798ef2280c6f68b529fab38441cd4fd38a2a3a825f5ccc9102d2dae1118fd2967b145406b838286ef0ddc1b784ea95b7034c0804a2996d62b6c59e8a2917d61de46664a1581aa03fa3bcc77914293f4e112801e9fa309bc4434f2b9e5622727e7c31507fd25ee1e9899292f325e44bd4fcd926a126c49948bd917e126c45e4e599cb221427d3cc0d0a5a2f9a099c26f1f4d029e09980a701fd3f2e32486510bfa185469d83f9062a23ea3bcc1bb036a28223bbc777079e1de249cc3c718b2007c060835a8f5b1eb449c4fc984de1e2a2cfcbc317162cec6078b69144e302404783f70b3d14d629a8d9113623f1e1e789bc9d63241c15a89169933145464c4db9953e36e45f849518c9219442f686151d6233244a88f43130d3ac64d78f4312c138765138645154935366a6839a96b705ac20948ef89ee23ba3d6cfc70f5925fe4a68941122e24c470e8c9692f725ec1ec897e942b2dec6f68a14961f2dec5878b2b178228545ad8bbb1d620554048859e9f8f24bc1e789389f8b0c544ba4fc3827614a27e0c8e51196235428088ea9f7f16bc3304fb9814602942754fa79f72224a661c8b3116a140445c47ad920a24bc28089148f4f26047d3895e8f3b1e743d687a7064e0f646614fbd909a212c42288471f770f3c2804fb9913a21a443c8f3f0a013ede3dd819f13793ed62a9884b07b221227d9c51b192213cc4cfc4f1133d3de628d8c911ef11e2613787889f6310847d7c48903923eb623f8fab861212027d4c31510c93e9e18a82b518593e9613f8c609f4724c413788929f432ff45fa82d1144d2bb628b846895d7122467e49eb95da27ac1698aea830f0c1c0c34f9f822e0ee20e8c1d10c893e7625e854a9f370b341884f99856235fa7cac29f05993e3e16e89569d9309bc41e4e5b9d92396a7c2c327064a2462746c3e91acd38b62498e8c9b9f0f8c69a4cc389f2330c2974415873210521d3c4731b9e0e9a214c51109d610a47164f7b87b20e92661ccc306d13dde27783a50a391d3e13782750e9d30c619383a58c92191c2fe8c5f18620e92779cef31121235e27984f511ad3c1e4d88f0713253b0e19c84291d853dd613182589ebb16fc2ae4f4f87e214e27a5c275108d3ce61e584910a81387e0f48e1e9e6f13d479c4db39b6618c2408c81104ea21f2755cf3711111f567a787d487fb3aac1fe89c69d9309bc7644e5b9cb6214a4c8c3cf07a6264279ac4f909f620d2797c0c5072e0d6a762c3cf1eb93ae6137893c9d533aa4742c4931149396e13a87f89c17106427f84931ac3067c2224c85990a0c3c7354d239a2e34466e78472901300741a047e385ba0bd23e8cf351e651f3e6888e0a8c7b348c42343b78fd609d4422438387020c2c1c1417b862e0bd2077c01d1ee9037606e817b1011037606e817b0fa903763e7817b076e045c1e080dd01de1f8a1dbc3c11ea6045c6b08529076e0f2c72d82710f9a1f6c31e87d09cb7211442988490c7b0c6419283f90c1e17b431e43b78782045c72d83b6902b0c6c71f47cf902a05ec3ea8e0b0f9e3ccc6418b5c9caf082c71f4dc5840e08143be4d879b0e131a6e0c207040a1e026d2c81d04e224b2637c4c10c6631bc3184d69867213aa69fc2051c7d34a624a8d889a33042c7c94c6f8c46317c6ba47e790b221b443982dd1d71186669f8c728a030ad418a84dd991a33220bdcc6f07821f9c08b8d6102f6205430c846304ea09bc6b48d110fc21fac3f787f5043e0c942808419056a1372637cf4f102a31ba3aac20b0ea9326e7ca803f028d31be13a826f1ad234443f58c830fe125f624a8eee904b332c4ac8f9312f91f9e7a7817b08ce118c13a826f1e5e34443fc87f5092a0c6c27b8c7f07960f3c06e87f08fc73b2c2748f708fbf0b746e047dd840e1302077c17b04b6045c40a817b0442142441284351b8a14940778c6e8eaf03ec694461985163b122ffc6190c610ff624989be86930d243f9820b0ead0d2610382050f0505ee3f187dd102a17fc08b88290fc60f0464d83fd1ac23c9c7bb87cf02f60f2c7428b5c82f7045c7bd83c1076a395c1db83231cb61f9c0bd80b105660d221fecc9b0bfe045c41487e3078203741e585291b8a057c3ef8e0b16ba3b2418c83fd1e99326e3f187d48ff7125427d852e8fc71f8c3fd482987823d4a412cf8f04d91f8e2ff8117078220543f18d611ea63d3c6b4826f04ea1fac3fc87ef063213cc28e8d190c9218442f683ff1e9635ba40fc2b518e51f8e2ff80dd07963e147a787e31e5e13bc13782750b621fe206ec117078203741db47e388c21f8a3f3cf95028e00f401f843a8fc7)))) (q (q (ReplayFast.packedGroup 6 0x10c4142c59f03fa134426682848b3f088464c4377944e0ddc5b4428585660474142837102ea289c1bbce1d036e2e2a0bacc910ca218543238c5f0c9217b40ba8e670f6a0fec0af814101fe09941bb41758ca616f43248623037e0f2c0ba859f09d609940a0815f052e09bc13f852d107a20dc63288308b3f0db4188437194062d4c5488b6516ce2db402481f905de38bc141828d16c10a1663882b3023a3ef409c828507960a6414687a4850b324432886150aa6196c7e688bd050a0fec0af8cef01fe0dc4553429999220f2c0ba829904be3ab214cce0d182105d61b983108273280c5a98a9116ca2d9c5b6864505de22f40cf88fe826709741e283c1044204e449c8175084635a40994175878a04e41e0893904ba16ec5a880a70916011c514813282732d447d8825d044216ec1e283c1039e029c2458c21167a0a64211843b1ad20e6c1f98fb3055a19246b685ed064613841548c4903c605d40588139068e09a44bc8e9c82eb0f041e283f31f6619242f6859f1b32194430a8647055a13bc110811d02ea2b54622813504c625fc11083c5078204d413182590196039c5ec852d05261e7459381b914012f6651982d118352b5654e865b05260fea54ec979079e0f4c15a89528b3f167c619417587e62f345ee8a9d17b22dfc56a897900b200b4178804d02ea01ac2b0854301663cfc42f4c4999aa13341884b3d98422d447d8825d044216ec1e283c1014e122c0238a29167a10cc2758341022631166478268967b0884123826902263532514cb51032a065c12e8b3d09ca28a259ec0d704422cf400f80f5022602ba610cb511f62097411085bb078a0f040e780a7091632443288615199a3534211843b1ad20e6c1f982ad1ada0c8c1548c11026e3b146108553188a312455f865b07f2053c0fd804f05e200b47174d6d844213ac1588247061a0bfc7a282669ad314546b44d4d9da2011a666cc910ca218541108113017a034c1348141015e09ec0af833b18c230847e640478442079421d81c71b32139426f8047003e044c05e8cda808f0884061804701ee039c7ba8140982f19242f68dec8b77305c12e83c507822d44053848b04720af46668197018607940f38d9903fa16ec099499f9c6e267a2ddc2211c2209ec131814102be16ea11cc25d04420f141e08017053e0a9428a824707e609a409c813500ae08e2666cb511f62305c63883c1057a0bac0cb8ccc99d321bc6648888999b029c2458b5103ca36647d8825d04420f141e084310f420d047088c8f84f61dde1378776982f0f0449c8c171921308676283fa982f191c62f83c5078224e4159825d16a208847d88c11182e0a9428a8f85121e25e47578910982f0c8c5a88fb10782029c24582bd05d6065c0f28d9908621e865a880a70916079c12e8221078a0f042758cd5099a38d43d04c118c9217b41a2890d12160f3c1d24bed868e0d341938f8a97d30ad447c4be780ae04025f1c48b1ab92f8615c833306bd2f2e2888ea0930b122c4c24bc7978e305a4c6c48b0876010c245898d08dd04de09b88fc978f30cc2968c34978b0cdc6e44b5196a23d4a5d4c21309591f2613787c896a3084c1e284ad01b92d3e7c5890a9663394c5984b3f899a3502587c02d19d112b624584ad1d22350257cca4f18660b54625436f91362704475821f06dd234e4c98f8f13412346468849b11a52b6e2fd8d3a9307260c15a896095af0a8400f4a5385d6108c4c6c2a108751e9e4c687a7139128567538876930b005400e846e91bf025c06747b5919e332446f47a793a625dc64189b88cb3124424d8fc71e0d0dbe4c28965137a26b416e8e7a85471e8c15187c0838711c40e1421d855e1e9c4d640a79eaa029a0ccc7ad1cc609fc47583cf1f8104de15a890c814f029c2458654814f08740cc806d09163574053830105fe133c17e813b026e0dbc76584e909ce3e621b7c2211a9a09b42728f04826f04ec09f8cd70f6a09740808221048a09a2053c21d033201b42458d5d08c2335c09b843b09ca139c211842506de19646cc8a15014e007a50ac4e709ca097407a80eb1faa098c057801e8cb33f0c136436f80da335c1b7865902110dbe66b825d06de02f400f436f95b6007a09bc21d03323ec4036848b1aba335c0ca8433026e0e6c514825d0cb20dba477c533191e23ba3bbcc610cb60f2c1568e5d04a21dda1b7ca1501fe007c1ba837106de0ab41584a298442286e7e9851509d60ce400f413783ae335c09b8a1b021104de0eb8cd7026e09b4110825d1b19286e12e81010442091413341998916357406e8421087600f40cc8fc302f9094e12980eb04b115de5f08b511752294c2bb8af892ff2d3c610829317b924e6758897e8f8f286c5e582d117a11f0e4d789871f0e33223dec0d5015d04561e081148f4b2fa4607852d1821045619f81151ee20f041da8115003d1dde6b688968b3f0d144bc42a38f66320c3cc42519ede0f3c24d888a843b122c67e821c818324e40608113015e03940a1421d88c2122c6ae821d01ba355c2568d4084730a8c12e82211a9a0a941268100843b00fc15e8c711f62122c6ae8cd7023a10e42cf84cf0996134418083c1027e04f409d81e10f8e0a8c14f821d054a09a4765825101fd08766cc8779043a138c110825f0f861e9456b839b070e032c5878a290eee14b411c8be31702) (q (ReplayFast.packedGroup 6 0x2bec0928ac69513049454445c1997617046ec4aa5892a3df254eca9d038e279a54ec01f02323d9a548c48f05762b72545c1c914fb01c40f24a799b32389c23f4a299be62462067c09702b6033a50fc84904e61bda50ac87d04de246a501c3f119f128062898258874f0e9c16e8c6509b23b8a1d3c2dd074d279627f8d60937b10642498d8a931306240e6424f89d6117c64e824e9307071c136424f849e06aa4bfc317098d25ee16a8bcc92f30c3c1838d0e92c30b5c2dc8cc89273012449c49518116023c04989fe9273012c02789ec91e302340448b2e91df0c0464048e3879e279246fc4f3079a31ea468c3bd078a046a019c03300e522fe01e8072904b010c1ac47a7865636a23d2c8250f4a1e9a45ec3c706bd12a62548d0e904b04ac3d347c38256047c53c47bd829e02442b847b589720c3c29e47ad94ba2b0c0908ac88f4f2a2c08f8a7c8f4b049457f479f804e1e7a125c1b1035a092c64e47a1873a046a3cfc1bb00a91e7602e805b14f506060c081aa801f002c007862e8c6f126473c820b0c6d16fe24385be8eef012c026823a8cb30f341fd4347864a3a0c1a3465389ca3dc41da46398a1a0c1c29c45eb8c3e198a2e7c5cf0a310dde24a84ef0832324463085531efa1924327815d0c46187c2a68443009e0dda239cebf08e5052e64e81ae821f02640a5810e8b97056c65e45bf884211fa2dec4ab08fd16ee1df8e308b7317b42e5459f884e0e82196c097065a0da22aec2db08f9155e19283668a8b0f3c61845359eb6130223dceef1f7e31d2211cb8506ca2e321d7c2210d4d0e961d081c91e210dde24c84f1083211d47ab8d89088a05cc1bb43a1891234aa1bbc0931c3d0dc61e08f9e86df0f1c79740838106344a141c50904b60a0a1a5c04b0a890d060a78d0c85bf053446f42af9aba037210ec3bd04390a8e6c3851a85333b2445f4297871e368a0efccd703bd0a1624884be85070e64292425180860af211cc3951c7108761f38410826f35fc00f80bd02260cec3de413381f20522084c5850aad03060b58141021203fc1c78d76814f0c9c1a540479afe0f1c62c80c1003d00be7aa8461091614a41e283c116a2029c245804703ce065c0f18d99005e073c08e8fb10f4e04dc1cd83f303322f745d28abf0266015c5274199855e25ec4d64137814e122c5a8804703ce0f147d88433005e0f043d381e31b3206fc11c859f06de06641518cb9051a2eec50f81b91701011e7a983c5005e0f045a880471f621e9c65c813709a209441cd83f3043a2be2128c04708662d447d88299032a065c09b82828473097451482211ad1011e1e283c1026e2d4401780a70916079421d81bf1b323ec414c84d1099a108c3d387ad04a2011c2cf823884a31e9c1b7826f142904de21c848b026e14a211cc3f31f3504e6071837e826f2d447d883c10532122c05381e5078a3664638802f039e047426884cd0862328c09b839b06ee08e41a087a0826f07940df83c1078a1e9c3d681910532366415981fd039e04dc0588043057a08e42cf836f033204e41a6419184de21da09cc5eb18be14d4477826f04a104de1e283c10f4e1eb46cc81bf026e09741b7819902720a8c1468b81036e287a09bc3630442384413d82630282057c14b85b918be14d409b81910cb23a6a0c8c53309ee26c44b58501137904de4c4849b131500be0178f52826706e4322406b884a2612017c133078a0f045a881cf014e04747d8802f053204dc1cd83f3154a30145fa8c0f005a0bc4035829b1e16157428e85bf0c920b8416f85fd073e2c4c09a8b3b02a2340454e8824826f2d447d88299005e04dc0cb8195050a06442458b51014e078c0ca81971f620a0a0c8c4230322007a141c2831afe007c0898e3285330c1c1d74285826e122c5a881d3086604cc0ca8197005e36642cf8e91051a0a04141c339058e0ac2140c01f02263d9a0bac339056104de0178b511f6204cc1e283c1014e122c0f281e70876294c0e38d99082e139c21184d1099a064400f80210b3e23c428d86490bda073c09b89390f8605d44c188f10a3619242fe8ecb021609bc7cb887882eb19242f687c317062a7c5f98db917ee254402681f9010e25841e88638826f23c428d81cf026e1ddc13d827f05020a0c14c81751f4e14b46038b8f15520bb414241758c8e317c2a98175074a0c9c468429997062a7c5f98db9050b013471741378c963ef414c8137169e32541e783a50742194430a83f919863f2c17682851e6d0a666dc8c11050b23dc19388fa8323139c2728113017a1ef2017cb5102660f14053848b023a00bc1cd8439039e07946cc8ca306ed00be21c802e82eb238475788e2805f0f1424585bb084604cc5a880a703ca36642cf88f10a3619242f681e705420acc7d883c1039e00bc6f68938805f04746518d9906ee167c478851b0c9217b426684d103fa0acc017817501620d343bb827f04de20ca09cca031522008c1b8402f9b32167c478851b0c92188c2f681bf005e02c45f6890f11ee242c48882dd08f500be08e8ca31b321344266859f02723ef41bb82b3050a0a640c8802f0f3d16ee1598133078a0f045a881cf014e122c08e82bd032e00e40f28d990b7624e41bb839b0b3e23c460b851c8b77122c5a880a7057a065c0f28d9903ce00e406180211f620f041758133078a073c08e83770736) (ReplayFast.packedGroup 6 0xc2c182830d14b629c45358a7300be378c0fc8547158a375c52a41a38baa29b457c89d7033b10e45dd417194d22be44eb8cd517d905be0b78a5d19a629cc2208a6918ca334c539816f14ba1104534830514d6017c0fc8af913ae01245b0817104260c2c0e98a7114b606dc0138a6f194e060e0a8815b14b2039452a417196c2334c539816f14ba1104534843d060a29ac02f81f915f2275c52f817305aa299c14f82cd0616084c53881cf038616945378dd7186505be21e8ca51b3205bc53684d1042a123c0f2416f887a02ac068415984922db2068cafb14d102ae0c18c1680fb108421d400b82a23452002c00b14e202ac0028add14aa01f404a80d114b205341838a6b00be32da068c00b14e20c04536816f16ca29a2002c00b14e202ac0b78a6915ba29540058a71000a053452c8b2713ae0c045f6400582b22b7452a80d114ba068c531822f03e229940b78a6914de002c538800514ae012c03e85710ad216dc2d182c303e606740b88a610a6e29cc131828d14be14ac0e084a5039e2f620b8c1b902e107ce0688a5d000a295c03e8b4f188907c656e8a5501a2297411a81a395ba295403e8095069605660058a7100be0c1c53540d1800a295c056801b002600640d581ad089e3f5a055cb61060229b2005c01902b229745fb815914ba002c56e8a5502b605bc5348365000a295c03e8095015632a402e8c4481570064055400b82b2297400c81a3001602ae068843d0359002e53281f102de29a404a8add14aa068c2e585810b92056452e815b06ca001452b80ab00fa0064654800b058a10f40fb81b314e609546a5850f0a5a1b120f8c16f14d2025456e8a550346172c2c085c90af6056452e815b06ca012c03e81f1195207cc60841f1800a295c056824b087a03420d1c1590b1629720acc16f14d207c4539844115ba29541b2800514ae01f40d1805d00ee297c0ac826314c9068e24f8a6103462d8466a8a6c83e32b7452a815b02de29a41b2807d012a07c40fb8cb6893f2b7452a815b02de29a41b2807d012a308424f89d7164e296465b805d0afe297a007c44115fe003a2bfc00514ae05bc5348add14aa02541318a65046a15fc2e5449f98422b7452a815b02de29a41b2807d0372003c2208a73034607de02f830914d5068e56e8a5500fa056c0b78a6906ca025465b400f8b8e003c162417181fa275a002c00514e605bc5348303186100160b78a69093e29742208add14aa02540028b6114da0c0417e8a710b8229aa002c16f14d2127c52e8add14aa054c02d804b00fa15bc2a3817114c22bfc0fb81a3000a275a0b8cadd14aa127c52e8171046a29940b78a6902a601f402d804b0ade18243178441051a14ac2ad84a48c5f05bc534849f14ba110456e8a5502a6016c03e8095045e0d2c068c16f14d22b7452a809516c229b418082fd14e20344535449f893e2d846108a6d0bab3354530449f8b1605c656e8a5500b6054c04a807d069505be56e8a5502de056c1858a7082df2b7452a85d51892297411a8a6515f2275c5a8843d045e012c03e801b002605bc53082ff14da0a345b0852b0a1635fc0b881b714b6113422984eb14e602b452b805b0ade1824253846b1c6505c656e8a550baa08d4532807d16a210f4117816f14c20bfc5368b61051a012c5a78a5f04c6295c02d862f0ade05c4304849f14b505be186807d18422d4421e8af913ae06e45a78a5f15ba29542ea823514ca29cc63a816f00b62cf263aca73097a319617f8a6c9893116c5a8cadd14aa01f404a830b060a0bfc5388a6b14da056c02f8b61196e006c1b182cc8bab0c2c5388add14aa056c17f8a6d16c2025403e830514d6017c1a5458b80322fda2c3c30b060a29c41cf8a6a83ef30842208de91972296a0f8cb61060629b203ec07d003206ac03e81f114e607ec5a841f180fa006465a407d94ba07e4539830914d60c34534829d061e29c46248a6d03e2297c0f58a6103ee299403e807b012a006c0098d7f04c6295c1cf8dd90b0e162c2ea82e51c5611ac5338e3314b605c42a180271946275a624c1f915ab0c0c53941839892060c0c28ad514dd312600e82cc981f32946074c4584c6297a0e1c1f5038530ce1ba8a5496c302340488b6098632bec5364c21811e022c5b0cb6114b11e7e045879e96a32d445324c1788b606b2608c00b14be0b1421e8d98981f1e7c52d4bf7845e06aa2cec62f000b159c0028e0885c317a42c041a785360b820acc159009608d42ce856b1952166c00681a68b3b001c004859c97db0b4c5364b6d86c60d945b64bdd88b633625ecc4bb04352eee16a8a6683e701740f9856a8493298c1248a5496db036c52a4b6585a62d8659389d696a3090c531449f84be14ac0e98e33042e11ac25a84bb093e29ca5a7c05d1c0d2cf61318a568c5b05442ccc30114e106960d2862d0b3200047044b2781ee298a57fc1b50372296c65c89d695f70b4c4eb8af994de03f4531416f83d60134317856f041e05bc0b98609039e297c250826308d6097c7244add94c62b160758a6e889711442254a3b958a28ec1698c2c958b0b3c1688a4a8f4b1e945624ad586e60db4275445d88ba06c2554c32b155126160c289849593025c1a54ac780860322561c1f51af9239e46e83cd11cd2b061cc839107e52afe18c83fe95530b7468883a2954f36b45604a87950e))) (q (ReplayFast.packedGroup 6 0x169c44b88510b3a0fe2344c71b0b4e225c1e583cf1c9a22322cec59d0c25120645588510c62317c6c884811dad1a1e2468cfc846f16bc11b45c190a2096c2e0465989f620f2317c461113d17062e088ab0b4e225c1e583d3079e22044468d350e3517063b6883d1156169c44b831b0b81183666581230cb114764398881064a13cc2d388970a3a192432386510bda17d430a8ea4865b0c94279851d198a192432386510bda17d430a8d6f18e60da419683f90062053405d80910aea33922eac31b1811172e45585cb0baa183423388a88c5b08841338d991c21183644f85a7112e325c32886151e86218a2eac4bb0b4e225c3438689087a11944548c910ca2185432d855303f631e41fd8dd50f79172e2d38897114e172c2d888a88b97229c2d388971156118c44f8ebb0932198c2a68ebc831706a40c545a78b4e1c6a2e3c3c51ab51706733820b1ab2198a20ac16b078a10522dbced904d1169e1e28529091e1f3a261c53118fa130a2cec54d0b3a131a2d2ce570ed9168e18b886286ff0e3c1bf459d84161db22cdc395081d06860d08c3e8b331f6413c80dd0dfd162e2c589cd093627422c5c4950932272a2c3c9cf13aa124c4e9458580b2012404089f28b03106424d84448aff098c24145559b6612fa2a4c1cb0315151e712825680fb121c03e45378c6a14162fb89e4890309ec24044ed829a059a22ac4550361127e28583eb096e14e2240c2211a89112e51c82ef146d051e020803d028d0db602481b903d6329a094c12908960db41c589a686db112c1b6838904ee221a225c12908960e5c4bb445985560b32225c44b02520efc1e1844f072e0c5477489b8889f0e5c4e4444b82520e5c4e9412982520efc4da89710786270c1c589a3062a237a094c36d0252112c16e844e82530db4094844b84ee21a2094c44b0252113e1df82771125112e1e18277113904a618a844b05ee04a426b85190ca204bc70d4129825e04a41ff860d18c5112e2ed85d70bba192c2fd86130a320ffc09184d718c50db63a383c30e560efc39f82dd0e820c547b4838b0e71092e18d831512b909260cc89c883cb12240e481e484230c6425f41f791a214a20f9c3171b4d07c61f48f14838b0f344d241c3935626444db41c1858611220d2c5df083238020d1ca4f14a214b451941a194760b54521419d9f0600ba0c1c38b1a8d056624984be8223123c21d40ab89c2138c0558183022206740e780d11d5504460c184e101a202ac088881709c60672088c18309c602ac64881a101561384271811101a232443238c5f02b20f1c4d481a31c0a26aa0d1c4e109c613b426f8d5f04f6099c0e38a9105020ae47a341a186563dea0cec3d906563dda0c1c51110fa14440888ef902e30f1c6ad416f892a36da088c0ab022205bc0b884e101a2060a0b8c5110a160e741f98c910c8e17d422c85110a0a13b41cd817083073aac0558c910c8e17d427184e1089611640b781110a22144c285850509da03442cf83f308c20e6c0b889a913563a0424a827b030635dc134417186560f6432d8369046a2e920b7c5110222144c271817102de09ec13482671aee06040c1c5110a0a138c270844b07362e9c11a8af682e314440558461133212544cb8fb1102105be63080aa82b3167c0e4849104ce09ec63041118222123c67e85130a2202ac64886490bda2364467881f118d044628987e504ea20e2055c4e10156034669b830706e102ae06884e11e8e142c05586490bda1444088899c81a3142c4d78511133a0cac27680ab0c8e144c476889d043e152406886350bb605644e382b312ce0c5c25f82f509220b6c2368d41138505662858505005d04464b3881f130d034632580ab8a16144c62d88ec801f12240e48480801b3eac25c4005800a29a4006830b02e229c2006c0d114da2be44eb8bbb000a29a40b780ab14ba07ac57c89d71842012414f800d0ad6017c1828a6a801b166c0028a69060a29ac02f800d059a10f4007400d95f2275c024816f184202ac52e81eb000a29a41828a6b00be15a42c281b90306297c0ac8a65033a14ac146822f04c6068452b800d0b0e04420cec16f015629740f58c2115f2275c024800514d20c14535805f0ae216dc0dc80d114da0c3453984bd041e073c0c18a5f094629bc235836d06e626220acc16f015629740f58c2115f2275c024800514d20c1453581b91a2a169c0688a6d061a29cc25e821114c6056452c4183800a29a40b780ab14ba07ac57c89d7184201240b98d950b4a0c141868a6b038a29ca068c00505fe29a2007c16f015629740f58af913ae06e461080490b39001657d8a6d000a29bc3168a5901ca29540ad8598800b02ac52e8afb14da060c0b781eb15f2275c0dc8c21000a0344007836301b608bc0d2418388822b52007cafb14da05bc0558a5d03d630840078ad481a32bec53680d115a9056607d8a6e81a305bc0558a5d14aa2bec53681eb1842003c1b285988157034453682fd14d602ac53480d114da16640688a6d02de0c0c5378a73030607bc14e805f18422be44eb8049000a15ac2e1819d19760564162419d83de308457c89d7009234542aa843d181d05c60ce8a6281a302ac068416f94c205c40b78a5d0157116c055419d958a056c52a416f95f2275c0b781b714b617540ce8a6c82df17545368b6114c205c40b78a630346) (q (ReplayFast.packedGroup 6 0x1c02002c0b7000926ae13b86da93530c341858538934b12d42df49a3803e34cc6b4437f81ae0dfa4cdc2b91335267e13a85ba933b08846ba47898f121dba4cdc41f0576209211ccc59017e08e24cbc78304de1da23dec7bd1231265618382ac932732e4082498f84de3bd2083c78504de1daa081c103020e00d402b4989866213aa412cc591fad1ef6137887a8ecb09bc3b247b58ee609bc3c6435b904a0d6a39cc4ef079e31ea196c3d3065916de1de87bc84b316dc12c4429867210a229ec7391a1d1236110848d0d0e099c13489db1b323b6412c43ed8a1a0fb429e453b8f6a14ea4c3cc5906b5259629381e692b7256c4b282ef05da2a7a4b2cbf105e62a82225c44b12bb380c17682f313c1256e5518c0305e22fca4acc28b1909255606283c702d60e540a48d97112d0fbe08b83ee92a708640f0461b8c46186a32ec20b0cb923c608b8f2691cf12443264809803220221b8c4e906e11ef61f387bd11bb0f9c29c409f82da027a38fc71f1a6e071c3ec48d99c1e1462225c44b13b9235e1688b94919f1064716475782161d5a462c02b19dd22f61688b4891570efc6a948a989e2124c29a48a78786103244fc4b31dc11bae0dd8a108b771bac13b87da87df0fbc2dd4897878e0d82449ce651d45223616e8d1e8c570bbc315411f954e2a1c095811f14ed22060f38efa90e714b460f406980d20c7a431c05900be2a0a04ec05b013921464168203129513ce24a897684bf13cc12f4069998e01a241ec05d00b2017c54c4811817e0d723f2c4eb0fb30cfc19e801e8bf317e41c047bd860610323d3ce3b158e10ea3cec4f113791db60e484e70e8f0a34133400f88423bec0078efb061216e22c5cc5d09d50d7e78c826f06bd042608781090b151d0615685a48c97192c6334739860a117a2c5c025011201520f4c05d03d215aa2c3c58b0b0d1bfe02e8059152d1b9e0448081151916e60e485be85af31cc2dc82d68caf0cac1e686568d13089466d453389ee0f3c299465d8632131a32ccb69178606d45c54653883e044206cc01b002e0322057c0d9015d192e1858dfe8bf3038c20745db82b62c722e7cc71158d151e27385468953243c24d8910889f21141afc2770e1d031e1138305061a3504063425f89ea13bc46e40c784be0e541c58397017e031c1af436784de06721afc3050616169417f82bf089e0d9c2e784a90b4a13a42fc812912b20d7c18a82dd0566311c17a85db0c960aec62d8b6b11cd17e627783cf0bf223e4317c65b052233122fcc3cf1ec1173e15f84a9134619744aa44a989e60cac1e68d3886cf12a419583cd06ce25bc4e98f4309f23a1a254c8d3134e255c0cc8f5e86cf0f341b38f2312ed0d9e19584f909520d9c48285f90cca399c11088ca889f0c1418585a5057e173c4e0899b0492113c4b284f90951173e15f85cf1386265c1ec84ef065634e22e7ca15057e13cc19585cf12ce0f6469c45cf89e60afc25483d91e5512a619586e90f4d097e063825f07160c1418585a5059a0c341cb83950952173c4d68d410b4a26a42308e8b1355173e1c58305061616941ca839704be0b3425485cf071616941108c910c8e194462f86151e86254c462870511f5173e2d2899309f2257c18a8df50442398a254c995137226bc27984610b6226da12fc38b017e0c1418585a5059a0c341cb839509c60afc12f85410c3212a430c84e9131e18bc2e784610385173e24185ce8c5f13cc27789948b9f14642e7864f056615341af84bf092a04a2254c4e709d211f4254852703860d7c11082b30906235c2e74619833226e2241c31b062e256a12fc0bf061a0c14273861904be120a30cc27b07160c14166830b0b4a0e5c1ca84e9018e263c6bf82bb06be04a40cc84611d02070a063c38b06160b341868dcc817f02fc063801e8b0313dc2c04129878e04a22e0c4f91e41045600c8114834f0bb40d345bd83aa08522d3c08b11e1043e08f810e890b12142de45998a2e16622d2c3bf1a61168e2868a0289531214254459d80b21e72153c2a70dcd11be245846e8683023c1a04115802604522ccc4ef133d14762708e3c890305742968dae834328ec0d08c24872737f45fd434387860e4c206428589be139c22c419d850a22a42d38897033a147c32886151f9e218a0cec5a7112e21441a1887302c21bfc062819d110212044538461113e166432786470b9a17d428e88bd0566313c431451d8b4e225c191833119260f344464343833a220424088a710a2169c44b81610dfe0a1445483430a3a0f34414888c833b16742f68481114e21442d3889702c21bfc1428c8b10e606744468cc9056a218a2cec481114e19243178599850a325c4544501852a31da240c285115221442d185a4850b169c2cc871b09020a1430c44818b3a227c28088a70b4e225c18d88ab0b8213dc24c8c7f097e12041e98880850b140445385a7050a225a280c71b0b4e166444b848d1be2218c67e888d10e614041e583cf1d3e22aa2cec59d08ca229a2cec71b0b4e16642ce861982e221ca2cec5a7112e1674142c86306320ad430c888d0a0233241e585f11902153414246198b4e1c6c2cc85cb8782356a2cec71b0b4e225c455859d10e60c6c344888d0782045c4318653056a18644408d35066e0f2c2e58d730cb11a262d38897079e1404431459d8b4e225c18d88ab0d12) (ReplayFast.packedGroup 6 0x92c0cd888e8167011c28b85a3005d0186008826f008e322c27a83bf00c21184438406184de322c4dc85a310f100464c284f50a32194430a86490bda174400881cf008e0d7c38b8fcf00c239c415a80b3069901861af8717062a0e2c030815f06be145c12e8c0902060bf476c8c0516260b74091871481673d0c18a8fcf05f604b478b4061891e276a008c0470b9613d428c86490b5617443288615019617b400888fd0c82249a008c4f50a3219242d585d10ca2185406585ed06c6145c03088450d361a6447d821f064e321c6648f371dd602e405982b3082e106c20e88ff022200442888461032a065c2e4832112060974751831b05920b145fd406189ea146432886150c9217b42e8811d039e0182065cc8b023a073c486884711ee032c1fd890b142a3d0c18a8fcf07a20bd417b82b719dd032e64588f7016202f4061822d1a6606340888f43062a0acc12883cb05ea0ce469b8a1480c30c547e78f43056a0bec0a888c50699011e02384f500c2146c32485ed01960a8c0c3835f04e6207c37b418784e61bd2065c04709ea146c32485ed0546032c7b58f7f103e2d72065c5c7130a061c1908517008e0e6c27a80610a36191c2fa86490bda0a8c1df844f18e635bc15980b10466107c088825d1326302406582cf06d508ce27a83bf0a3619242f6844f103e08ca227c87d10b6169444143bf90de21642d28874830f061c27a80610a36193c30f82a308c209cc2364187808e13d428d86490bda145c151882908c2061c119c4f50a36191c2fa864f0c3e216442d823310c1061e1cd83bf05ba09740c38c04877f21b440f887a808f011c1ea83be808f0a8c030844f09ea011c73489d506be169618c819a808f03141e38be10a2e26142478469083e2a440238195038e254a236c6f70dfa293c36c444f89160a8c0308f5504e613d428d86490bfa1bec37b86f313b62b2c37c42a384de01820cdc50105450186030819b089e13d428d86490bda09dc4238849103e0d7a227c4f50a3619242f684478e261c4440f844e8337066c03083bf9df60ede2478d64849f1b6c22387188337018427a85190c9219442f686150336093c1db86f1109a212442388531ade0c6c09683fe849f13d428c864f0a9a187c1db884d1092214c4e8831b0b62107c25f88df136e0f2c248884b10ae1694198850b060a093c2a043b789ea146432385ad043e1ddc28c86510c2a193c2a682771cee1c4c3348a630e39066e1db84f50a32191c2fa864f0c3e066c424884704661184427419b843e11840cd43b789ea14641db884d10921bc432886150c9217f4306884b077e3d4a1dbc4f50a32194430a82771cee1c4c38783151e86237c1e587410e29066e73889b504ee3bac1928712828709dc3884061833613d428d86490baa11b41e2816b028605247a985ed00c237cc7c28345056a0eda030cd7700c2174428b848f00da1f843ab892111f20ad44f947578bda31cc3ab8ed48fc332e474a4757822634ca236c4f50a3619242f680b108d917561ea85c71efd0f561e2816b018a0e540a188971aee0aec5f3419b833613d428c86490bda0f54486891b103e23f21eac4f50336146432485ed0c9e1534328861507aa11b405885170736175447c8fcf1906057c51445d589ea146432385f50c9e187c32485ed0a2e207c11988ff08c20c84481825d0ba911b66b78be91d1d0f5648488f70d3a1a7c08e83151f9e3d0c46f83d512160f047a9891304222984263419b878e031427a85190c8e16b43ab8c89112e3d4c15d898518b211b40ca884d043e066a3abc3c709ea299448d8f5311fa1d5c49b88d9092a24ea3abc5190c9e187c1e38f53126e1f8449980ab018a2f8432485fd11fa0c8418b88d9092222ac49382eb06560b746318757180522ae20f83c7018a2f8419881151156262415d80c7003e32747724a65878e3d4c236c4f50a32194430a864f0a9a19242e8811d08da1a6c47c86991206298e18d85b1097e131c1ff83d514c111b61e380c509ea3f3c18a815f0292018417d82f705660b747a388ab10960c8c4968f3708da2362530c4971961297e42482750fdd27561398f1c8e2f3b3c38b419b98b213a44ea81c703363bf41334a5d84de21ba3e4c27503391bb63e486ec94b70bcc2a546ed8dda20ba52cce99105d295e13786d894ab080c4094721840a1fba223c419033e27942c0844709221c84161864d0e25293e20c819f0586111a521c2730db128ee0cf884e947337442f84a3784e609bc3774a1591ee0b744854a038e3a09dc42949f3862e0bea4f0c31b02b127766ba893c84670c9427a84191dd60b0c223823306d5275e42482770e25275662c81c71bcd2746424884f0fc2214a154c2cd05520d624c2c0dd1df505e60bc8984939f0f046a8411580360452431c05b10c527360248ca686db022c1b641a589360692467c48915150a9e28382a68fc313f446746ed84ea1f8213cc6ed0e4209e43fe44bd985a2f3425e8c349397124446c474f8e9e3c024c7c98f1e7a3bd21fdc3c11be635440af806d07f60f2c38f49c9990e35546708da0937b0fa420949b989363e920edc1db00e526de24a8f62936b3b7c13b8f1a8f8709fc3af47ad8f5a1f0c5448afc935f26b436bc6d704ea1b624d6c27704f21d32376c27304e21bb24cfc3cb06262d6a2ddccc9111d02de2dd899f04f2))))) (q (q (q (ReplayFast.packedGroup 6 0xcc113817101b9089e34980650b5500ce2d582af006613d4349851700fa0fbc15984690baa146428d8275044e0e4c57580ab8842227c05586911002202c16cc31b0e7102ae05588031396117a113c4f50a32146c32785cd0b5601f415785170d261754190846905660fbc16c807d05760ae405582268a33145c34982af0b56175423483ef006613d428c82750ca218540b881db1046201c4168f4307a6322c40945ab80223ec40088693055e175403e82b3090e00cc6f884f50a3209d432485ed0bea18e434885ab0ffd18e64078cc9103917d65f5880c8bab121c6ae42af855e16ee7d88010855f1a4c28b84ab09160aba255c5d5005d11be2dd8874818335fc4c1403380221a4c2438cfd018201f415984f508de1aa428d86490bda01f41598cc91f62145c349803307823cca237c5170d260f147d8803384ba0fbc10d86590ef203cc01940c18a2e0974243869319fa145c2108693005e12ac03e848708fa0a8431c8461131a355c23780390bea03041cd46a990ea2164437851b0d23193c2a686490ba21a4234dc8591992217216cc31b05b238fc0dd81b916ad1a66664873e80d3021c03446938022183603e8efb03cb233c01f81e4844f10846bf87e5044e18322eac4ab0ba9036e06d81048d231874108861985b61862317c0eb1c4118662488d408c1b0fbc2a445d5890e175410984d28beb289c5b481b703762e2c5e184cd14f1175626582fd1a81172626581a08a7b202464e450b87163522031c6e50f32018c3ad44b396aa28340da8a1883b71084243850b096614f201ec03d03b516c620c848589260b74239447f89260b7418c8472830b06bc0c0818509090a5e3e3847f052d16b619b8f088b573324400453193f614365a282d5117907ce0f985f089e713cc4b743b58fb20ed219cc9f90a1a2cca158c3391cc104ce27084df056100ce0198132846f13ec29882370cc10ff61fe89c28b4b307c51982d3183514361688b3482c7058c4fc42498a1a12d47a741998332092430c83cd134d14de245843a85eb0bd450e411f823e2762280c1b71745069627f819f0349130e11687c08837130c20d82d105aa3062261cc15145a0b4c60941a585ba0692214cbcb0852007a23fc2d505a62f22091c2d5024511b6236831506361e5a236c7b9089f0c5c3c9442d86b2149c21d441d95ea2bbc4f8411f823e06dc3d6441b945e0b3c5184417860a0fee1868d4087df060422a85be87a3125426143a387462822128c9eb04a20f421eac95712ee0f644af43d193de27b21dfc07d15ae33b21d1cb8505a62e22006c00d08fd0e4e18284531a810dae51e8e2314890d7e216847e86530ca46fb8a0703722d7a194cb7f0dd62d6217bc43903410bd64bd8bda854728445cb82d51745058e0b18b3885330a6415142b783a631b2155c2ab003d0a8e5078a0b059e283214cc29905aa0b4c5c9429991ae2e6a14bca17059e286212fc08902d1094616a82d115e1093e24a8554830f0e4c0c38deb1449070e19081a08337066c0e1424b861608ce1868c80845b1e6416e87b2838b0c544b941c39332271c1ec81c2833726440e281c2830f37ec1678a2082c70b54599412f825e0bea091c2d11635043615a82d6820714dc108403185860b5a008c011053200c400881030b8e1bb2032cc8b07a900c600880650062040a032c8bb04de20e2018c0110a3e194430a86490bfa17b44c28065023a0434091826f106220cc1fd8031106d048e28f86510c2a22cc45a83fb190622e2086c985016204341378833190e172c41b410d916a321c2e588b880cb00440328103946e2962032c011023a322c1e38f530a3e019432786510d221a4c45d88b31182153430a809880cb09bc0328835107220c441f83ef0632237c41b406584be09bc41a883910860f4c317401180ca00443e740cb99ae079a032c06500221c6a059c3171cad0196032801106cd019600880650b8e24d2032c01100ca250c35586a9023a13d428c864f0ca2153430a890101332afc18c8e4f0422054426381ef19610196008890109ea00440328c8b1222146432485ed1ea60ad41e08cc912550196008891f0022240427a80110a3219242f68687103e2442023ccd7141100460328efb008e004403280b302d60f1414b838f09ea3cc472d80990a3502ce03280b31df502e620c849b13c9019627a80650a36191c62f864f0a9a011c00880b9019609bc1af8e6912fa3acc32684911b6d032e2e380108173123c27a80650a3619242fe85ed008e00446ae80b91aca39c4139826f06be00c437c40b999fe0f8c156406581720194023801109ea39c41af82b50a32192432785ed0a9a33240658a0302de23644738eb2819713d428c864f0c3e11847a9824f077a09dc42540b980220f14032804709ea3d4c28d838f078a05ac6d186490bda373c05c8099120e245c32089308173244c4818641125902663238c5f0c9e153424a87fb133e12fa032c3b70021018654d81e680232614030801118b6194430a86490bda174402384f5039e145c139826f13aa0d7c2d28e6904ba0c547e7850102c602641c58e71056a0d3417d8345005601941948cea813330242688bc280630c9c6438cc91f260b741d180310132055c0864061802213d413780b300c2217c432831b0335018605980610022316c32485ed09ea172c320826f1112) (q (ReplayFast.packedGroup 6 0xb5407c8a0880972e2c5c18b89164213e4182845117062e245c382ed00be02441fa80a3159e012c0a68cf11526340c08e84ed1966163c2ca85d30bd2069c18f830d092e2e3a050c0a11c75028e0518b8a814b048414d40a386e62e2405280f314120d5c16a8b8306aa028a1b9c2ff06ad028e0518ac686af02941ab8b8306aa173a1abc0f31b7a2822052c0a506e61f743f08357170602945c58435085d1f866e3830b07451f760b580a486e70d5c1b98b828f8f2e3c0f78b7a86af2e2c07982b314120b541ab47b985fe36fa052cb8b01e602945c187b906af36fc17f8b88814b2e2c0798357014a0e6c3e383a305a7119c19040a5814a1f1c5c28357171603cc504839105a62e2419085a3005e2b1a3e7c46909a2089a1b9c04300ad02961ab8c7081470294051829f086231a47dc82cd06e62e2a3e3c3570086339a1abcb8b06aa2e0c1ab8b890f7303cc27cc2d514110d5e1ab82ff171603cc6df435786ae135e267832088a303a4572434384c62dda113c4390ef1085e1e28226820b13e424a8f5081c30224659400d882600340708643001a10341a185251972137c1e28527020a10ea006c6430a4a11443dc8005081a15b427184b90a4e137c00687c709ae085a006c4b918ae00323e3c6430a4a137c20683c50a4e1f1c3bc843b1536079c4d747c7861a0bda321c413081a149c1e280f7061a190a3dcc40d08260c341e2838501ee149c321c1a119a62a6c21c888080c72e8c5ed81b9149500160028033087200140198cb900c500160028cb90872018e18685c8800b119c453806b08c206b420683c50a4e13343218a9b0b9e328c0f3800506521dc2002c3290f461b9403180048c87229c2068527078a0ef403584cd00fa10ec273830d0342340c02b81e700261c5a2b1c3d30c861702041c56304ea020a14dc29b05e236047ae80668f63017467a47ad981a28ac1698c00873b0e741f947a985b612446a0819c8f2f119c017479380223c7c3ce4777903a080c3d84753832e2a720f2c1e5197210e4182846704ba0bf40c341e58ea6119c017848b14a601f40f28bae8eb7025c70a475794ae1b6a3a9c995060e337a3a8c48b1972328c21d4747809e017c2b5473f936223940cf87b28b6f34bc2db4721865e0ae415d8892891b192432385fd18be123238ec71d041608143f6471d901e080c48947158e2a1d4c3bf82070f511c5638a872112411c5e08d8e488e2b082c52a456d8a121492187c30f0ad9151e26f85468317071c0c541058b9e0412091c12313ed1c4e10c806086d729341b582d30dfb0b5461346fb891e10940ca843a847313945488c5883130f3c6468c8682ff05fc0c4422587860e5411c8c5905720d620bcc179035902be11280ae8def1084006461b8c3611d237ac3d307f235ac75d46eb9cfa1992354c78b04e61b9234dc20b04061f6a1bcc37905d51a4e6d987dc875b17d41d646399e5a226a316c93f04de228a0c8c191122918364a4826f1159071662881c5138906260c48a7c8beb088414586a686bf255c161896a86773eac1af40af867602ba082cca30209153e0e3854e8bab0c3c23e45cd8ca21854327854d0c92174469280988397072c140459f9db2041228cc82f04e61bba26bc1c90e8d072e0e589e6891b238c2468dc28957006c08d44818922167a229c3d9155110ae1c789bc874b09ec1d243b587820ed20c5c42b03150fa60fd848082a7037405b409d82a60272174c4991b6d09660f78f9c844709d43a840ef85d20ab2019c03304b203bc111841f02220ae454884ab0a31088e12c841f01de044424780330a2611841108cfb007e073610c81e683530cc47eb40ef81de06a477d8955130906a6077803304b2107c03e899b044606a2077c25908c217340198efb0a260fa422988f11dee03bc0e6445388a61f3c7bf8e5b1e621d3c6948e81056a2a9414787ea87d3096423085cd00663bec20f84d70876149c1f4898502d60e3c20783cb0f9e396c7458f3087d30fa44c244d78a3e19242f682b30aba135c4c28f7f1d1e05ac0588d971a0d173603e825900660acc229c51f0c9217b42ae8323044235e21f4c3e90c9a114c1bf45ab928627744a54259806609642ccc28b1e2a0c3c6ee455d868a3dfa12cc2590a77145c0178468891b12442ae42598b3200cc12c848d0a75096601985990a1e096403e842105760ae45b584eb18b2072c4d2448d806609642cc850f1df60a2c24642598b3200cc30682590a77143c1d6c28b0a7509660198efb0b3201ac0d6850f04420a2c7938f151c0a0eb412c45998b9a1664019860d0b56146a2e6c0330c1a1734145862c8b9b147c2d5c6490c8e188c62f871b1d6626744da4541860e1502259cb55096628122a3c4e50a8d15267ca8c2f062114660c5899a89eb3ee43d344ab838e20920c5c22303150e1e214801f09d20b241c3446f86020c3c26941a983521522157c2d3144d089e7a98468806700443498033090e33f2055c1bf0f3900ce0088fb100661a4c28b84ab07de076c2344033806601f415982270a2e1a4c255851909ea00cc03e82b3044e0abc28b869309560fbc28c84ef1922145c234846f072609d40554519907e09d43f444f591da2334348851e806700447d8803288df19242f68ce90d361a4423742af8d26121c6f8403380661d3a113c4871aba1a4a019c5ab0d26) (ReplayFast.packedGroup 6 0x4479282210b3e09b2097c02f1df504ae026854a819f119c067410f8832186c221410994a60c442a480f3850a10ea067c03302d63c0a063c945125e248c2298904817712b459f84211f5e2eba05bc6f304de1c3a051c62d05861eaa04bc3c11c09020e1b8826c80e71bac3824067907e067c3b7405180a206742108faf1cb50146028807308d6147c32485fd0022088444c8067111e21d42a288af10ca3464793407390a6396c2478d5d00e5019e0418899077a019c0418899077a014443a8033022e373c0be8147076a220c1e583e7115e0d1c32d80b104f6273c668826a8107014443a88650a3e19242f68083103e220a041c0970fa6020a04bc05110ea147c32886150c9217444328701056a0c54046c12f1f9d020e28f86510c2a3d0c4324081864e1232028ceb700a20f1c67e8d5b090e054a039c2730e0101a60ca822480cf356c05b40518786356c72d404b833e0092023ca5d121900fe4aa8efa8057256c3cc819f119500960128051171100960128b83008e13e2012cb8b007e012c1b1830d1f2a00ac59080e5007e0c2c5c6804714120bfc5c4808d171e10f40518acf004a02ec5c3805f15ca056c034806716f607bc11389cc80d3056c0238a09011a2e3c02480bb170e017c5bb8dbb03ea375c2b486090ba6129c25083d9062e0b8a033cb8f007e0c2c5c68ae502b6011c504808d087a028c5678025009202ec5c3805f00ce2e040fd83e909760c5c10a85bd039e38bc5494067843212bc739828c8097028c56780471412012401f80bb170e0c345c78051171202340258b8b06160dd45c68ae5019e025c0ad85790af622dc3d8855f03de2ddc5bd8213039e07543158a928097012c01f8f9508ae11345c58463018d012e1fa8047141201445c4808d007e0c2c5c6806709762e2c034804b063e0b84067406980a22e2405d8b87007e2e2c14f839501e5019e028803f061a2e3c025830d1b6a19341658439082e00cc2c3404b807e012c1ca8b8a80a30bfc01fc02b164200fc0728b8a807f00fc6df80478056011c590403f95ca00fc5c48067152600ac5908051171602040518acf012e02ec5c3802b1642017c205832106020a6c5c6815b021232da033c03f171200ac5908a9b027a2e2c20584d680a32824023c0f9171500fe189802b164207445c5402b81462b3c1ab815100a22e24015809107ee2a4c0338b83153604740b385910af600fc5c28083034d00fe0288b8900562a4c0338b83008e2a6c01f807301762e1c14f817101e5011e028802b152601a4024804680d30d5c0288b8907ee024405d8b8702a2017c0518acf00d204b4659406980d22b94041830d171e07bc0958b7a8107014408783a280d301a45bd855b010504ae028802b1526019c5c1803f03ea0a82041c0a3159e025c0338b8300a200ac549835717120fdc04880bb02a20c7c2f185e70bca15ec304859305be033470b816702d20d8c1178b85023a09f47ca806f17020c34146843d171e36ec295849c80d3028c567809706ae01445c483f7012202ec5c3815100be09645c78069063e178c2bd8e17061a2e12034c0a3159e025c1ab805117120fdc0488151040205a41868591170a15ec70b406780a200ac5498b8905aa011a02ac2f119e1014602a805114120d54034835680ab019c3dc808300a9043e0748b8a810701445048083069d014603380510f71042626884cb0f8d019e09580bb170e0d5c0a8805f01462b3c6518a09009200940448109160e0bfc0338b85053a043c4e680e10e8e0fd41e685c3058a10f416987ce80cf328c5048109160e0224024812b01762e1c1ab815100be0bfc5c280670586043c070856f07ea0f4c30483210976132c2528b8e80cf328c0848b07021e02ec5c3829d19462824044804902560d5c0a8805f01c21d1c2b4857107ea170c2e9860b058a0b941f0849b00ce0c82087c303171e07ec0fa834317010426504808901462b3c024812b01762e1c1ab815100be0e7c084810f0afa160c03f858d02ca07fc66a8b7a8257028c567811d02562a6c5494357971a0c2c1ab802b069e0e8a1abc30117190d3e66b8a928543364c5bb402b81462b3c095802a817702ec5c182fd17120c141678b8481772e2c0518acf01762a4c18282fd005604ac59081d181f20e8a05dc03f00e2365c15081710579019e2658b8e805700ac21c80bb03a2019c10c40bb994600ae5c480a3159e00ac5c182d5161e28242b0857517160d3c65c80bb04562d4a1a7c0a3159e025c228406797160d3c25d8b89010e028c567802b06ae2e141828b8705de019c2b285e9063e2e241858b8d07ee03e4590435797120d5c1678b8286af328c1a7cb8914120b545c184bb010e0e8c182830b170e2e346c182ef0ac215942bd85e9063e0fd40678f9508ae113423280c7853e0e6c1a780c709d5033e0518acf06c60dd40678ae483a328245a98b7b0ef207421aac2ff17090a6e17f83010845020e0518acf012e04ac01582df0af231ac2b980830175069e57280971c2d01a61b2805588a22e2a025c04b19462e24025829f060a2e1c0798a09011a028c567802507ea10e414d831f0bc6156402a877900d2069c549406980d2073c109429b809610e45c4829f060a2e1c079830d171e3e5424f83fb0066118c27941a7853e00fc15e40f385de0af401f8a9280972e2c5c18b890096))) (q (ReplayFast.packedGroup 6 0x3e5400d801700e2046c06c802712b61e9405b402788c2002c002813d00461344209838f059a371c24580bb061a042423382b7003609747738cf280470c3424582ff09a5002e2338461004618b407e8013027a001405d800b099a132c0168413004e017c261803d052e01241b581870532055c07580f5037207ac0cf89ed159227a2024c46119ba01ac0d6403d88723e240d684b2804f0014009800b099a00b42458e910996008c2308467027a2f3c51f8c3b1872055c16a80a118462e6421c81b903d62dbc33b80271399002e01180fd08c2119c09e80050176122c02a841109a605e4005804d009200f40ab8c3b188230bc37e404997362e6416a8c2f172500f6024803d087230bc5b78b47036e009c0448677139900f601e8e12809307e45db8c3d056e294a01ec08900920fd402982d51872294c17582b7007a006c55986ff11a232cc0908b1a80a70fd46118a5305d60adc01e801b155a1bfc4688cb302422c52026c00b01fa1184245805509a605e4009813d000a02ec25d83f513fa29145238a3f148228340ab8a53185e024402681f9056e00f451a89df0dfe296a005c0fd08c201540bc8005027a371c00984bb07ea017c00589fd148a291c5208a0d02ae024402681f90a960bbc17689df153628d2005c0bb08ce008c26180fd08c201540bc8013027a002c1b58b9f087206dc5b8400b800a015407e846102f202ec2338023098601bc029813d08260e3c6e3862d00260fd40ab800a80df14345918439036e2c7a029cba1188606dc16a8b73087230a2005c4670986014c0a584610916134c0bc800b03f207ec0fa829917222de421c843118e201bc13187a7023d002e02488d300be12ec005856f00fe1784304860701160e7c1ec8ac309460b744a783d5063e0b5c29f8bb5024501562338461004618b407e8013027a001405d831305fa134401680550092021c5e78bd517ae017c261815700ea36645be8b55033e07e421c8bbd0ad63414075857b01ea2b9c3ad8ad280eb2f5c5d5847100e9021e02a800501760bf4011846108ce021c5a384c3037606e458f8ca51645021e02a80bb05fa008c2308467027a023c61d84c3037606e40438b70811f015402480050026134401680bb05fa0c4c07e84670046118431683f502ae023c61e81ef01422e640dc87a30cee1f043cc82b505ae01fc24d83de814301246cc8bb303d215643cf8ca516dd023e02483f500be130c0dd81b9011e2dcc6528ba0811f07bc68a80a101c1022e4d9849b07b90156002801309a200b405d82fd0626008c07e846108ce04f41fa89fd148a291c51f8a1902ae07bc02f8075045a11c45098d990966283421c804d146a32cc08e805480eb25bc4d9898b056a2582016c08b13fa023c50c4023800a00b403a84d10046022e04580891659008e0198461027a008c0528087994a2e7a011c033010e01d40b3802d07ea001409e8439099613440118029017604ac0ab8b4b029e05345ff8c1d15e60914008416780b2017c02d8ab116320ec445f816582760772095c36d025607e45eb4157800a122c0a8815702b62c045718d5d1db104ae1b68bbd1a0a03d4075801115a62b9c1178ac8814b0fd4002813d006610e4016808700ea132c268802308c23294014804917322c8c5be8ba100be05440f78d1501c227342c6811d04be0ec41018d091529008e0248c23184e2f245a18c2900be023c0a881ef1a2a03842c6811d04be0ec41498aad18262fbc011858906da2e4a03ac087005a01240198439027a001424584bb1b8e04ac05284d30b4e33740b28c2317922e4c5a1805f037207ac0a88585041e2ab40e7807482cb169c014816505aa2f4461c8b49037207ac02f81511399059616a8b9a814b00b4019843908c202ec26682b7194a02945db8b9b05aa2e4a052c005006610e4016850d027a04ac0a880a48257309c16a8c40814b0014016803308721434016804907ea021c019803d01760adc41e80e1000a1b9c2b380a18b1a09cc12f4087827a02ec156402d806610e42308013027a001405d848b13fa291451a8151010e0bf47488a41099a0adc01e8ca5148e284c4ef8a0d042607d401682f3009a073c7174087800a004c4fe813d148a05440198439146a118405d84bb07ea28fc02f80a109a2133415b803d194a29045238a1313be2574506808703ea04aa050c13d002628fc0198439146a291400289fd091612ec1fa8a19011e028452084d305da337418f8a0d0bc201340f5800a814300cc0098a3f000a27f40478405014101560a880548143001400989fd027a29140a88439146a03f41fa840f078a01561d889df005a015405289e9014227d207ec13d000a03f20a9c2771121052e3a2873d05ba1ca207ec3c30b35004e65c8012805700ac316401388ce03f4265813d0ea2137c29c802f0916015c2738013002a134466b80bb03ce1c5a07ecca3027a001420980fd01d2118423380330c5a02ec2458a5319ae10ec27284df0a8e052c015c02b004904f61f5848b08de04f4233802f1e0504f6019830b1972134421c8f5308020682067c19d093622c2002c48b019e3d4c20484070806001426980bb056e0f141de843308ce04f412e8153047a091c2c5826c827b3d4c1e28467027a3c0a0a9c26704d608a4468413d8176033c65c8f53078a0ef420484070916100c00284d3056e) (q (ReplayFast.packedGroup 6 0x98c7358aab026a06940368a8e818300240cd81a702e61a9413f869480ef0024000805b00b20c1406081c9060e0bf461782eb055a0a9c03b8a8114fe0b3c54240778012395403b40c1801200042ce8fb11caa0c1c17582ad054e01de0bc818502ed01b602f80590a5a2aec1818ab507ee0a4435240098002016c02c805d022e273c4318a7b038e045406182e7003d0006036813b039e01dc004800100f6016c02f805d1e4e395458681d903ae075432a8b0508c62c445818c57161206d40c985970b520a54106406d88ce04ec06081d100da069e02d805f0da21b2c35d81a71a4a322c2eb8e930d8101b609d80c103a201b40ee86a504de01520eec1731a8612240e484e704520cea0b9c05f02e61ad426a86b683a3016c02f86cf0d5a1b543648d3b079e180c3328e670d2e379413d85331c8503061e0813b00da0304183871e81830ee419f833d018105ce02d805f00b234740b985d715b61b1a0c2c1a7030a06f6356826f0d15069e02d805f00b21b5436586c51a3a349c66541a582fa1aca0c2c05f00b234740b985d70bf639420bec26f0d1d05e602f805d0d4a1b3436786d108ee189c331897d0d2a045c284822106f105de02f86b90d761adc26a81170d6904ee09d8e450a5105d67228d5c82e7017c02c805d0c4234720b5c4bf1e720fe20b4c2730ccd059e27d824e814309240ab83f10141058e4dd819f11d1055e0ab80d70021055e6458f0282a7279c255826a829f09fc5a0402b84ba00aa060c0c1003d035e1108dcb01ae0e2c325414d82c60bfc19c414b8f161b940b087ba827b153c06e412b86c200e44c3406780ce2282091c33718b904861978382823f0b347ca8dde82370c845d1410f85fe3632084c2770dbd03f661f8c4d08822e8a07cc2cd003a06ca077cfd1124903860bb8a24818f067c46340bb8dba0c543714083822e020a042c5c5012602144f140b9841634a205bc2c3187d029e18d86f4814b09dc3b040a1846611e204dc30701dd023e02888ac811714441c340899f6e23aa035c4191b55015642680550116022444c819d113a01ac44a8769041634a4231889a80ab1da404780891132217c426820b062e0152047c0891132217c426889b0a3e1da4327820b0a9a25fa045cfb10fa902260358461112901ae21e884d00d62274044889b1ef2191c62f808b10723bbc24887d50b720042045c43d011201ac44d8f790c92188c44e808f033a022c63084910b721f52047c419093611d463081bf186d022e3ea827b075d01ae03580898112119c44c406b81122264426889b09e2022c023851b0c9201ac4ea8f530782023c193888880d7226c21e8011030a01aa047c7d51ab60f04444885f011e3ec40ce408f8bfa3d24631408b8112226442687d50d0e2752044c7d5109a217c18b8fb10faa067420c849308e60b7444485cb1d2d021e28183ac80df13fc24c806e80eb086c5e9406f84fe1a4a035c8390ed209740254055909a27543ea885f00d63c5479385f5051623c477b8ddd0796042c0ce8889037e0152035c7d50ed212ec41c84c70c6a16842fb8463112a06f4705818d033a0864714405589220e9a029c8510f89013e10282070f19013656c852315c10126105897e805b12646c440279d521302010c49f00420874013821d07ce0ef427082fd0765009e18188dc80430f9c1de80210b6e0ecc20584e113523b3407d80f9086a061a010c00507ce0c246408468802717fc705400b870a32041818642800b122c76680bb17c61c6c5f18027006610cc23080bb0016001413982770a3e1924323862318be004c1108021032a065c50d8eb31cb23ed2010ce7f1aea09e2009c0bb0022009a005c027027a02ec78a8010800b009c010800501760042002cbe3004e00cc21c800b08c2004c09e80051e26143c6528539099a132c02782bf07ea0a5c298818706d60a644a881eb048a0544215825119660d943354021804e03f42308467005e0084391872f0e5a2234399402188ce00bc0138033086610e40058461027a00842f986511922325c3a1402180420ad415f872b0dba1c9c1618c970e4a193c30f80b906fe1c22010c02d00421a62016ccc90e75008602782bf07ea106424d8cc90cda1b8416182c1192e0d341a28c610aa61cd4324864f0646026c0ae86230c3e0f6c2ef84750172160430282db02e61c2c2a181750a2a0084449402781fa118423380bb0c5a009c295802f005a1d1439487310e7a052c15a85df0c4a17bc664402d8176119c013846101fa18b401680491e5201344c087a3034a2352026c2b502a6126c20c82dd0bbe348c0268629024a0be2024c0bb08ce11840058027027a0122026c2dd014e36142ef40498c5a0afc02482c306fe2682024c62d057e106424d827306fe031a01ec49b017217ac777402d81fa119c4a7895f064e11843168027017625bc24d84190f3213dc433802d1196067c10f863e805b119c005846106be0afc09e837e804f002c2308467004e25dc016835e804f119c230862d001602ec1618027134200b44e94027804e119c017874b04ee22c2013c46708c218b400582c3004e00b410b8736805b001432684cb0855009e23384610c5a106400582c301fa09dc4488877110a0b7419382b50c9a0d142488a38804713dc24d810e8017001409e800b004613442098dc701fa1184182838f059a) (ReplayFast.packedGroup 6 0x1df2082c8f70286243c086891302d6245c17486350bee16bc45a84ff062e35c41e58499020a24540e084450892242426d82bf071a3b4c11d416b820a24540a1890f116a1df40d8804b0a4605ac005c3eb001505ae08689130286243c42388b50efa09d43f68047002605a67d8891082cb37143f6414388c62454082c10500210436233810d116a1df4230890f122a097400883ef009504362cc863d000a245c023810d07960f3c4858165032e211c38f814282cb119c0198914826f188c62f899c821b119c48a891708c2154c32d8491074a12a2082cfb11efd008612e8020819b28ec41740a38f461eac3cc87bf01460432036cba900d902ce31680b317f2301c22080ac816718b446984c305862d8c51181b7015b06c4012409d8666338a022c04504ea107c289822109d602740568095812a08e2056c09d007e261404e848719fa3bea04ec085008a147c32485ed04de1fac3f6881f0fdd02162308084812b06540c54085816600cc289841f0132088467d848f09d6145c042845b19720254034824304d202b40fb40958736070a042c045006633440e98513083e0264110819519f6147c32485ed0a2e32e408280851c96094c50082810482117c18181a0810b144c1108cfb045e098c1878d9f07360c846c682a305ea068412281eb010a0aac20e8095013a176c066410584de09dc22340b38a26107c1108099006606543f2848f09d609b462e821902ca078a034c187085e3e82022c46100a201141388845062e34fc3b04045808a11840598050808b0414022841f00662a440344045820a01141998d7a808b01542308051026e0414019851f0ca218540b5804502d105ae20f851f0ca21854082813708c2014402a81a902d33cfc02a814986360fe209dc033086e14a209bc1490a26127c09d805481671f343e580b30e9904162308051026e041402a85130277147c32886150c9e1534145831b02d504de08280550a3e19242f6813b026e05262308050826f194430a864718be193c2a686490bda052442d81371f2206720a4ccc11d120f4c727829110b20cb40968d6e826f21ac42d82b50d21041624f81371e6204dc0198105086e3b32082c00500a2147c3238c5f0c9217f479981051ed504de0028051093e147c3238c5f0c9217f42f681370276052442d810510b9052628f86490bda127c09b813b000a01443238c5f0bfa0524435864110f50526082881f10d904161ec8f59020a1ea4629413b910e21e440f8868826f0ef46ad41138416215a04cc19700650006000809881f700041b640cd80020d2a061c001068101fe000807e815f00042b740a1800232aa029ce1917e5013e029804f0ffa082c3ae409786363ea203acf551ce90086010862c8027004c4f0405b80ba3e8c1418463049606c404b87bd00b6016403a874f1e1e206413a888a80eb017402d805905060e6423188e1058601d202dc2830b8e02bc141839908c606c4061805b0ece028444540c38f0224a40cf82c317390286161819f04162df204bcfa308c6092c02e821b0b8e025c43d82770e69025e7d18283073202840d8809705862e740618c3f062e1e42061c19f015f28dc45c40a1860623ba04bc88b04ee1cea03dc19f0a46009203cc777125901de778819c80db00144c2405f8c5a1ecc12e804b11c9017677f888e80b7123c6ae8eb480b337043aa87f08043236c02587aa800f044c057400180b23ec4000836700ed000600080071d8e1892003c00700ee008404b817c8043008434284610379008602f805d1cbd001e0038685026e1924311800100ba00843ce80a08043008402f805d1cbe1b4a010c0011f1a0042003c00100220a2c0008011044204dc324800700ee09bc2fe8ca100b6000403b80c30ce2008472b831b00a9016e000801100b6017c35f868b1a2e09dc3648cbf0cdd001e0008011000e034c6bc803306663b4402cc06d00ed001e65080010022143c12a800706121502003c07700be01740038bb9176203ec10c8b2905262eb2003c52b00020044117800700f201ec02f805902762aac53a82890b66033209dc00119a200ca08ac3ab0559030e02d805f022902862fe85d100be016405086c70042030a050c05b00be345c1d4832b0d7a028436140c381861b3209cc4b9026b072437b41158d02345c34140c39a3a1ada03bc67f0cfa01dc08a40978002017c02e8d2080ef030c04b86ad0002017c02e81370c92191c3118c5f026a1acc23b86ab075e09ec6308e7900ed04d609b86490bfa030c04b86ad0002016c02f82210bea3bdc47886ab0f26071c35186851a2e1a7c11c8d78818719fc33e85bb0001025e0028135026e19242fe80c30cd2016c02f80dd1eaa1a7c68b80970d4504de28f8000826b19fc7d8867c81830f3462a832b09fa0b0c37440018002030408ac669018709dc33f40c1800209bc0b4407789021a12000c0010d1a000413786ae800305d4000400997ca2cdc1498bbe80030004004806d84e219f433d4009800219f433f40018002017c02c80770012096c5504009800201dc004806d00b2017c02e8a9910c6098c642805f00b22b0455b406d80ee017c02c80011572017454c81c70392218c1318e6b155609940368e0501820e4408a8137018606940a4852d15760c3409c8aa0822b0ac41638eda80db01dc02f805900022ae402e8a9910c6)))) (q (q (ReplayFast.packedGroup 6 0xbc233892d00e622e405f8013124e359c20a805908c60f2c18984fb1ae224a2009c3f5005e119c190802f00ba119c496831b00e622e403283910f02118c4948013033e24ac1f78ba280cb01740178467125a0c6c03280731172246403b8929014e0b0c7d18503135202646f7878080cb01740178467125a01cc05f8c8b072e0194062891908c6047c1908483016e24a2039c02f04b6366c02e802f0506249c233892d00ee24a448c80a712b23e8a02ec07704de222c02e80731f450176137802f08ce223c02e883704fe18dc3b3407384de01e443d888b058601cc017805d106e140c4d487670362067c5ce407384de01e443d802f00ba20dc1cc839700aa21b40398fa30a061d9c03b888b013201ea03cc26f005e119c447805d106e0e443b384630416222c0d8819f04322dfa02ec02f08ce09bc02e888b00ef118c017405d84de223c02e87670416088424984c10c66188c7b981bf00ee3bdc7d140778416124c637405d84de223c01787670416067412d828300aa0c6c1908bc11f62086a02dc495033901667d1802f017e3a3402d402f812602fc295802f00f201dc049805900b9024e779809d1f45016602c8ef3017e00cc0cb819500f2004428f864718be193c2a686490c4608bc2778d291e9a357c7b2827b012602e41108d75050202ac3d7409383da057435082870b6a024a02ccf331b4a01e40608fa300b23bcc008881b1152205413a8819102e07c402240c180f23694779881b00b234a203ccfb10fa1016602c8078817f02fc13b8e6c817f3ad437c408d862a0ad405f834d0be217b42ee860f011902fe18a812d02623f3c6a782fa8167082c1e84097812e0152055cec30089028e13980a4813b16642dd851704ba00441f7802503b61bb44c7819f0e9d026e13785cc813314f40d940759e822f0202fcccf1f5900ae7d189c3137e01ac4b34021800a123c2308467005610cc7d880090b323814720825d0022009401085cb022a276c051805f073605b459d405f87da16b413085508043119c7d880090b3200ac2308e4104ba00443168025015601d4002808900be02642d180208133106404c821f0cad026646582dd018101d63e0804b11e500260158439086606540cb848f001201d411087e5013602641238a9d04ce04cc0e982ff061a134a04cc02b001201d41108433032e065450d809b19721f9421c809906160c040c340998056065c0ca87d91f62119c21c80050e820eec1cd81191da2043c0994075805632e40158fb108c210e40ca8797035a00140b684670022118412e8025000a028c0a6400980561e5c65c8461032a06b47d88467032e00140b6800904ba0044146802502a6079405181d313f22cac0dc8098801300ac3cb80091f6210cc0ca819708c200141108a1b07e60ab403a81d309a233cc188801b059901d60158fb1000a10cc0cb81950442286c1f982ad0f2e05b421c80b306260bfc26783c9047202747688811005610cc1108195000a1e5c1e48239032e286c1f9822f1972002423081ad08ce3ec4094835301a61a2408580bf0c5a06642bb80cf093601d44d98d3d138102fe030851e8167123c26980098f2e3ec400284c900120f22057c0cd0ec102ae420819f0ee1028e051814a80c3191c62f86490c4626d47598d750e3500ae233802b00c21664017402b88ce097401540a38c5a02240cf88c302c21c32015c461036200ac651802b0066119c2308005004a022405780ab1eaa00bc2d180a281570014019846708c200ac0128089015602be012862d033e1f3c465831501c102ae01984670d5100ae23380331e0600ac66b846108ce00cc29b825d09be139c03e8829005e0de4258853906160fc4059402b891e1bec03e81e709a211840d7803308ce265401540618066119c781400988ce1e5c6698461091e00140b680610022097422a862d004a276c748873f051a02640cf88c3119623cc16e800881331e2c261800880c3123c4ed848f01ae0c34669800508de1e5c0b684cb08ce3a4404c80330332032c030836a81330c343cb8cd3032a32e421c809d1da202fc06980ff032a065c0028467086610e465c80990442286c186839b0b9102662658cb9087210cc1178195000a08e4186822109d60934123816d127214c414b80c30835021e48e826f10fd00b6082802d121e18f40438915010b107c0428033013206541108428810f00b4231890e805b3dfc0868913005a124c0b4402d9efe04141108087122e043448980ab1b22197c33086630c4617dc2a68fb1122231bc0fe848f005a2454043891709ee043421e891308d610647b984b9037e078c3be8581088605640dc82bf0626335c3d6852314a102ae082822104f61a9c48880af03da02aa057c10d12260414110808718de245a055c105045e04344898087122e088413d86a71222106413381bf08ea189c3318ebb02ba0a1c2da86230c661a7425f8093812602ba016c087122e0414117810d12261a74630827b044200b43f686a704ce02ac488402d9dba057401681ed0412050a043c087122a13c404381651229021e21e8105021a3d2c0434165821a244c29a8165020a043448985f50f262442043c0870fd9050e68580ae820b22d40a1890f09fe043448988f7062e05ac48b8d710796041402380a7079e24244858d350e2209dc42341058286243c45a8105033e) (q (ReplayFast.packedGroup 6 0xe24293801305760ae409080d51df605fc00f40138712141c64f832f0a16037c1c1400580261032000c0991f620084002800100c2012c0b880bd000a019402c80a105ba026c15a804500b60f3c028404b80c200040108fb100b2001403280a304de013c18b805b076e0ad40504045856a33dc69387e28003018402f8f15008a0084030805f091e35740028fb100b208640f0804b0156315c000404b896e3732022c1950042018402f848f1aba3ec402c800500d602ac0d68f1500030974000804500960202035cd5d00d612dc773406b8432097400081ab0642026c65c8074808b097401280ab01121064025847f0089017e010848f00be0acc1e58d5d000a3ec402c817100ca0b7405180a119ee180404e85dd0c39017e7d88307091e35740028059004201ac16e830b0602017c05586531972026c5248c2b05a230e2035c00500cb09bc0324061806e356a02fc3cb07e2017c249826f0109017e20c8aa900f5016e3f18e471ec9004e1f2801280930f8c00940378782004a019c3bd002500ae19b80128013121c09a4005891e00ac02e808f00fe3ec402c8319000a055c04880951dd202e2002c00500c23ec402c805b006617b41398009006e3e0c6418012806701740478061006618cc32e402b80aa357405f40098122207c02d4005809201fc004808f000a107c7d88059005601ac02f82210106016c0368013178a02440f9881e80db0b746db8e4700d901ae27d8fb100b2107c047807f091e0c5c6db855518fe18cc318827b0796174462f806b00aa0c8406083d30126004c04880370a22022c3298721011a016a045c511083e065c0ca84390ea61f6400d82c901163bb405d80e90c5e061a035cecd1aca004c02d82b50fc50016055807f091e012425d8499026a0164019800500aa3b346b2801300d6016a002c0ab0832012424c8103000a017c31981370c6101ae20c84f700d60b7419386251a463b0465740c1817e030402c807f06323eec02d8c8b0122158c30c8f68818320ac03f40938b8214bc04883cb079e024a05fc03704e6018205ec26f009d02ee197838b1dd902e67b6801280b30d9c02c400180023f22044c001011102ae000862c8147000430640a18002064204ec0010c71026e00081c4813300047c0409580023c0a048c00111090216000894881030004465407f8002219a032c00112090186000885480bf0004420405b800221da02cc0011289014600089c4809f00044a64049800222c2022c00111e900de0008702806700043b8402b800222c402d808e804f0cc40094007844213aa000c09d000e000429d40079df6000400340118022209c10587f48023080c102893c800300042438011008a009c1c9897906fd009e0008011008a109c01382211789009e0198027006e065c21c8001090e00440228461084e004c1c98f3b0642147c32485ed000201fc04e821b052e1c7402786410102016447e4027806600042438011084e021402f40118a2e0974032400780422bb2002c2111f223a12000c001000a00844c24001813a001403f80070092000400880851d661c6c1bb89b4800305c42e580130022147c327854d000201540ce87e7010a08842a28113004d00062e580110a3e09bc0168013023a021411080010a8a014449a40018a3e194430a864f0a9a1924311802b01221ac400040518c8e317c32486230a8a35d44994049800e0274008851f0c8e317c324862300a209bc04282210b55001e4c28005800a0ef46ad8060800b00440098049000a027403f85170a3e19243118007008a024404a808f033a1f7c45240958026147c324862304de252c4a087df128d02464b8897512da22a41058906800f00cc0308197032a0124003809d1d65001e11089a3017a001a030c061078a04ea030c049013a09e2024c04900220244648809d04420184042c083010902462e3804981223244327854d00fe025402480b902de1faa024cc910c9e153403f880500921fda04acaa50f9102460028e5a80ff1d3c010878900fe026404e87730cf209dc28f809b0f3501fe03f8fb10122026464886510c2a193c2a6807f00421e2404a8675033a028c3ca409589de0264648864718be01fc01087890c9e15340e78f911e9a3d946af8d290ce60f5c18e828f03da0282048c0991922193c2a6807f04ee1d8c7d88021033a3e443c4407f813202ac64886490c8e19442f685fd18be185404a8013079e33244e48da11a361ce44718d550cb615f40aa82ed03f60244339807e812b00cc4d680950dad02ae01989ad01761b6404a80ab002502561e08117012902ee4d680ab0026088c19880d1135d02ae04c8c910ca218541fa83cf05b21ce47a1878901763d543c740a384de000204cc0a30eae265c1e28d5b0e9d02560a38cac812734d4009402b87fa00aa043cdf30025020e11080951af101ee137806880f3015c0d040738eca01a2005c399001501a6034846714be3ec44eb88f9124201cc48d8319123e01a423180870832278424984850c6611cc009862305b611d40df808280e7171c52f40699092248c04e892504ea1fbc3bf892300423ec4490891f00220ddc022808680cb00cc65c80330022019421c8073082e061c034832080ef0c840c34073886e00ca036c2b502f5019604e80090a2e04ba02ec02100d90166101820b100d00be08b801380ba) (ReplayFast.packedGroup 6 0x194006401d86420034012401b80820c84012401980aa09bc499401585862ff2006c00d055e3e545fe400d97ea0b54513400580aa0c6c45040039972000c002807d130a017466b8cb9091e0732002ccb919ae017421a81cd000603dc00a80530072335c65c80f1057a006c1528efb01ba050413283be8007104c2068527000603dc0218ca3197234b2001c003081a00cc1e2803b0002001403d800d034231c43d08eca801b019403d82cd0036036406d40058006103401983c5000a00340d08c710f4209a2006c0530006104c01d800108b201cc07180230701001600080730519000e00084e30086000c11e828c800710341e284130006138c02180f709d2038c1c0803b05ee013c11f8033000201742d28219065200c43da803d07b20422001c40d078a149c27184e709d2104c02180e3070213d401d823f001a000402e8305059a3e5400d843b0432001401880f707620a34001801d05aa25740d180190f35007625e8adf178e2abc58b81250e91006650881a3089600d200ac01d002a35fc0148079003a00ec185830d00d20a34166804b002a015c212801909d602a4011802f019205b40804023881a0f1401140799f12005403c400591a21e84002402f803a00540174029809a00c4021400b8052009407a807f0015020621c8b75036e2e8c01d81b0801700a401280f501e21d3c0e7802b023a002c294813f1496191455e402b8056290c3b0400b8076002c247874e8017009401480f1086e00c40d8800a80ff0094018805d00fd002e0058a4a80ff00a401d802501e206c4031c21900c5002e2808025008e2dd2000c00b00010036006800080f715b40004075882a0002039c283000101c6642800080db3954000406b90420002034cc81000101966ce800080c30e6400040538a420002026c5090001012e2838000808f148c00040438a4a0002018c25b000100ae13789aa80530134000401f872e0002007c001004a096c00f80290062003c309854d0056000413f803d08ce20fc10584c680570004417846710a600041c88af5046a3d945d183ef0339003e00080310a0e003c00f83f907960f3c0158391070100c6000800f005200c479a8043105e01a41e98563064a0fe430885d90aae0da41188617087e118c427404380023cd40078029006209fc41a83d307f218442ec85570586118c41d402f839604f2014c02f000200942918c1e803f0094071801f005e00a4007804700620fd402180870a56009407580e7189613741ce837b05660682023c02501d6307a021c3cf010d007e0178029001e009473780e7003e010c01280eb01c62d340968ae080871bc437784fb04fe37d200fc3d707960fd401280e301d6007c5a08047008614b46698c4c808f14b400083d3079e0f2c50f8c4d0a0e00ac22e837c8087010c0b080630ec1010e5978acd164a27fc05a80fa805f00bc0004029800200a4017c52b004a096c1464029800202c4007802504b603d406f80ed005200c457a8189005e20bc11a8ba30302099c27484e31bb500be5a6827f052605845ed86ef005e00dc135814503aa084a01ec7c30ec100a601280f5183d000e60f8bdb1746292c57a80630005003e000802500aa096c0008415008600a4000851909f609cc00786d9033a02cc75b8465007a26d2021c001082a1464000827f0053118c00083990a56213c021802900d1010e0008415008602bc3788e6f0362211415a8b950b9e31c456887a1024e2c2a018c02d04fe20ca014c0b7061a0c2c6268c4b051a21ca012c02500a62fea012c001008e0094018830b1972302c512843917e600a402580fb00c9012e604815b02a2012a029c031197228940c682d100a5012e57480e51671011e018803b194900c60008467008e0004030803108c6119c5b381b5037601b40128a2500222f740254061800200c42338b6718120e440308883031e204c035806d800200c42318b6703fa06d40dd8025144a36640ef406b80020196233804680c300046048031072201a4233820b008f08645e04031800230241c880730002119c2318065091e30241cc83970722018402387b7058600c45fd82b301e5018600084670f120184083406580021e2460483990722086c5e08715069201843ac82070f09018600082c3014e2fec12587b480bf0e44000405b9e560c84009805f073a016a02fc05f0026312c02d83cd01dd017e18d8fc480b702e47594059800210842438d410baa0c0c0064051802e004c7ca82a88093218418b88a0808700046da838d0a0e00cc01580490bf1010618d844e8077118c000403592da067c466402382463b2a00bc00108ce149c01183c7006a005c21c8712806b149c272833506660d44768843a80470f1c77d40179ac6005c010c2d30001005e6b18de1006a005c00085250a12004c65c809e802f000401a835d06b2149c6f0801701e2068415f8305061a10cc23e802108c6092c10c80711b6206fc759871b004626d201ac03509be10b201ac00106ba004c29280f1034200d46348458806b139c216401780020d6c1e1801700260aec1ae8035008200ec0218965059a119410c404f9bf2312a021c043008200ec0d0896509a20c82025c2c317f500060008094808b0b7402240138026322c04a401f80aa1bc40a786ee80270cbc28383890026060c1c180df1b39004e197836f0a0e))) (q (ReplayFast.packedGroup 5 0x945ef843d001a015400084b906120162012c4bb003a004c105800d00aa10f42488493033a01642df83051b3208645bf844117a5003621e83f500ba00740148491001a0c6c249819d0b7e35046cc8305064203f2006c0290922009402e801d087a004c457801b0362019c01585b9001a086c5bf402b802201742488069079621d41fa8013033a09cc13887010fb6356c4328097008a00da014c01b002610f4014820b0636131431d861502920ffc0af805d07ea0c8402e801d04322cc2014c05d003a0fd403381b1012e046a012c01b0022004c013805d07ea20fc18d8024804f001c0cf827f1dde08dc33084db0a090026004819c804b0c84007402184e2004e02e801d10a6006c3b0803b109e06c4057801316fe12ec00e843d0042000400d81b100aa02bc011c31b0235008625d843d0416008400d882e8043008410582050f9608bc42781b1033e001c00e800909722e9a010c113115d007e010826f003e008c3da802104fe1e2401d876b00de1d34004819d02ce0c4c18d802b00ea265a010c76104ee1d3c36d877b0f1200842e3804080471e2401180250db600043c1877b06321d3c010c03b1f62356c3c280210f0d009605280238002265c015874f0f1209bc3b183191f62067401d8d5b0ed600862d88036803f007c00d875e803f006c1378774802f20ec13f884e8023007400b805d1ab6004200ac01511fa0c5c49b40078036001c24c805d1ba5001e003849b09321244117852b033a007c3b683a0803f017472d400784ea126c24c826f087a14ac02e894300121fe2001c003000d00760238006803700c4003401380ba0862008c03f0faa3bec003801307ea007c644802700220e74062801700620a34017812b00b60c8401d83cf00a2013a008c01f19121394062806b002e037464d84b500e201b42bf400d801a1a6c3a6400d840600a2003c00d00c200ec006805f004200440268033004a00740c3800700ba0864006801f1f12006c236401d801a004402680e90442336412b4007801a0044026802301d2151c00e80068047004402680230067088422c40238872017403b401d8022329428e401b835a1de200ac31b062a240a008c03b002201741908025015a005400e801b0636031c4b1401d8f1225a40cf88c8802b0c5418b81630f110046030800d803a00346c7803b002a2f0c01182c300ba00443ac87850053081c3c44023803a019402e8714802b003417f8bfc801b00ec00e874f004a003465c805d003a086c03d80651786196438a801101f2005200ec01d1972328c02184df0221007602e821900760034012806505fe3e8400e85c7153610e421a81e6801b) (q (ReplayFast.packedGroup 4 0x401d80188007006c01d80050002002c18d80030796052430785ed000e09bc00482770e32356c47f8641006d000e02e803b0362007400f83210006018a005c00500ba00ec0008eb8800700440014009802200b2003c98f00030034000800f001210f402e801d0016006c0d888c1033e001a005c01b001a356c0088009001e0034000801311660c5c01682b500ba007400283c50642002c61684390102328c1158a068027017400e843d045e067c0d880078b8e005408d400180ba002400e800d091e004c0cf822f087a000400b8007036204e45d340179d66000602e8009003a004c0cf822f087a001400081b11d6e008c73b4013800a09dc007801b0e0d003e1378004801b006c006827500090036376805d1cb600240cf800d00020174002826f0fe610f40d88001003a008a006cf310e9e003400d86ec801b001413a801100ba0014003821f033e11ec00684f70ff21fac15a8317097e18cc31a85ed0bee111426c855c801b00447bf4005800a002602e801e800b0044006805d007600240028001114a012400740058012004c02e800d00762284105801d000a08645ed400980ba0c8400d800d00ba00ec00088a50626228441d80170042059c00487d6801b0174012800d00aa000400988af004e006c41f40258ab612ec00e80130416) (ReplayFast.packedGroup 0 0xec0008003001e001413a82770fea171c38c40038006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22434 : (runProg 6 (evenMask 217) (s22434,get4 s22434 0) p22434).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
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
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h64 h76 h84 h90 h93 h96 h100 h102 h103 h114 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u39 := (R u103 Z1977 103)
  have u50 := (R u114 Z2560 114)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s22434 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5260 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1191,(R Z6789 u44 44),Z1191,Z1191⟩,⟨Z2481,(R Z7753 u28 28),Z2481,Z2481⟩,Z3738⟩,⟨⟨(R u7 Z335 7),(R Z5386 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1562,Z6925,Z1562,Z1562⟩,(R Z2770 u125 125),(R Z4275 u90 90)⟩,⟨⟨(R u76 Z594 76),(R (R Z5604 u96 96) u102 102),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u103 (R u71 Z2012 71) 103),Z7300,(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,(R u57 Z3034 57),(R Z4949 u90 90)⟩,⟨⟨(R u65 Z849 65),Z5766,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2238,(R Z7588 u28 28),Z2238,Z2238⟩,Z3430,(R (R Z5119 u84 84) u96 96)⟩⟩,⟨⟨⟨Z35,Z5291,Z35,Z35⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z6840 u28 28),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z7791 u44 44),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3801⟩,⟨⟨(R u65 Z418 65),(R Z5409 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1692 65),(R Z6995 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2848 u39 39),(R Z4437 u96 96)⟩,⟨⟨Z654,(R Z5622 u96 96),Z654,Z654⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),(R Z7413 u28 28),(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,(R u116 Z3106 116),(R Z4990 u96 96)⟩,⟨⟨Z938,Z5812,Z938,Z938⟩,⟨Z2313,Z7617,Z2313,Z2313⟩,Z3510,(R Z5153 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5325 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1370,Z6864,Z1370,Z1370⟩,⟨Z2632,Z7824,Z2632,Z2632⟩,Z3837⟩,⟨⟨Z473,(R Z5440 u96 96),Z473,Z473⟩,⟨(R u36 Z1768 36),Z7054,(R u36 Z1768 36),(R u36 Z1768 36)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4587⟩,⟨⟨(R Z699 u94 94),(R Z5646 u96 96),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z2131,(R Z7457 u44 44),Z2131,Z2131⟩,(R Z3263 u125 125),Z5041⟩,⟨⟨(R Z1044 u29 29),Z5848,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u126 Z2384 126),(R Z7692 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3644,(R Z5188 u84 84)⟩⟩,⟨⟨⟨Z247,(R (R Z5368 u90 90) u102 102),Z247,Z247⟩,⟨(R u93 Z1485 93),Z6890,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u116 (R u114 Z2693 114) 116),Z3883⟩,⟨⟨(R u76 Z577 76),Z5483,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1894 u39 39),(R Z7163 u44 44),(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u121 Z2956 121),(R Z4913 u84 84)⟩,⟨⟨Z774,(R Z5731 u102 102),Z774,Z774⟩,⟨(R Z2188 u122 122),(R Z7522 u28 28),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3375,(R (R (R Z5075 u84 84) u90 90) u96 96)⟩,⟨⟨(R Z1124 u94 94),Z6725,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2427 u39 39),Z7731,(R Z2427 u39 39),(R Z2427 u39 39)⟩,Z3689,(R Z5209 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5266 u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1198,(R Z6808 u28 28),Z1198,Z1198⟩,⟨Z2495,(R (R Z7759 u28 28) u44 44),Z2495,Z2495⟩,Z3756⟩,⟨⟨(R u7 Z339 7),(R Z5390 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1579 u29 29),Z6933,(R Z1579 u29 29),(R Z1579 u29 29)⟩,(R u126 Z2807 126),(R Z4299 u90 90)⟩,⟨⟨(R u76 Z598 76),(R Z5608 u96 96),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u103 (R u71 Z2019 71) 103),Z7326,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,(R u121 Z3048 121),(R Z4955 u102 102)⟩,⟨⟨(R u65 Z856 65),Z5781,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2271,(R Z7592 u28 28),Z2271,Z2271⟩,Z3446,(R (R Z5124 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5308,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z6845 u28 28),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u121 Z2547 121),Z7802,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3808⟩,⟨⟨(R u65 Z428 65),(R Z5413 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1700 65),(R Z7000 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2852,(R Z4453 u96 96)⟩,⟨⟨(R u30 Z660 30),(R Z5627 u96 96),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u57 Z2093 57),Z7428,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z5010 u102 102)⟩,⟨⟨Z958,Z5819,Z958,Z958⟩,⟨(R (R Z2320 u46 46) u61 61),Z7631,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3547,(R Z5162 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5343 u90 90) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1375,Z6869,Z1375,Z1375⟩,⟨(R Z2638 u52 52),(R Z7837 u44 44),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3859⟩,⟨⟨(R Z491 u90 90),(R Z5461 u102 102),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1805,Z7069,Z1805,Z1805⟩,(R u116 Z2905 116),Z4639⟩,⟨⟨(R Z704 u94 94),(R Z5650 u96 96),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z2160 u44 44) u58 58),Z7469,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3327,Z5055⟩,⟨⟨(R u93 Z1058 93),Z5852,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z2396 u102 102),Z7705,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3651,(R Z5193 u90 90)⟩⟩,⟨⟨⟨Z270,(R (R Z5372 u90 90) u102 102),Z270,Z270⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z6894,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R Z4071 u96 96)⟩,⟨⟨(R u76 Z581 76),Z5491,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u103 Z1911 103),(R Z7252 u28 28),(R u103 Z1911 103),(R u103 Z1911 103)⟩,(R u121 Z2963 121),(R Z4924 u96 96)⟩,⟨⟨(R Z783 u12 12),(R Z5744 u102 102),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z2212 u44 44),(R (R Z7527 u28 28) u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3384,(R (R Z5081 u84 84) u90 90)⟩,⟨⟨(R u7 Z1132 7),Z6741,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2433,(R (R Z7737 u28 28) u44 44),Z2433,Z2433⟩,Z3696,Z5219⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5278,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1207,(R Z6814 u44 44),Z1207,Z1207⟩,⟨(R Z2504 u128 128),(R (R Z7765 u28 28) u44 44),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3760⟩,⟨⟨(R u7 Z343 7),(R Z5395 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u30 Z1609 30),(R Z6949 u28 28),(R u30 Z1609 30),(R u30 Z1609 30)⟩,Z2825,(R Z4317 u96 96)⟩,⟨⟨(R Z625 u29 29),(R Z5613 u96 96),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u103 Z2024 103),Z7347,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u121 Z3058 121),(R Z4981 u96 96)⟩,⟨⟨Z878,Z5793,Z878,Z878⟩,⟨(R u76 Z2278 76),Z7598,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3471,(R (R Z5140 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5316 u90 90) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1353,Z6851,Z1353,Z1353⟩,⟨(R u116 (R u114 Z2589 114) 116),Z7811,(R u116 (R u114 Z2589 114) 116),(R u116 (R u114 Z2589 114) 116)⟩,Z3826⟩,⟨⟨Z440,(R Z5417 u90 90),Z440,Z440⟩,⟨Z1706,Z7016,Z1706,Z1706⟩,(R u103 Z2859 103),(R Z4465 u96 96)⟩,⟨⟨(R u30 Z669 30),(R Z5631 u96 96),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u121 Z2115 121),(R Z7440 u44 44),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z3233 u61 61) u64 64),Z5019⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5830,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z2339,Z7654,Z2339,Z2339⟩,Z3579,(R Z5169 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5348 u90 90) u96 96),Z141,Z141⟩,⟨Z1386,(R Z6880 u44 44),Z1386,Z1386⟩,(R u116 Z2644 116),Z3863⟩,⟨⟨Z519,Z5468,Z519,Z519⟩,⟨(R u36 Z1822 36),Z7102,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u116 Z2923 116),Z4671⟩,⟨⟨(R u7 Z714 7),(R Z5716 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z2167,Z7487,Z2167,Z2167⟩,Z3339,(R Z5063 u84 84)⟩,⟨⟨Z1088,Z5869,Z1088,Z1088⟩,⟨Z2405,Z7713,Z2405,Z2405⟩,Z3661,(R Z5199 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z5377 u90 90),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z6898,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,Z2735,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R u76 Z586 76),Z5502,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1931,Z7273,Z1931,Z1931⟩,(R u57 Z3020 57),(R (R Z4939 u90 90) u96 96)⟩,⟨⟨(R u1 Z814 1),(R Z5749 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2222,Z7549,Z2222,Z2222⟩,Z3390,(R (R Z5086 u84 84) u90 90)⟩,⟨⟨(R u7 Z1141 7),(R Z6760 u44 44),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u103 Z2444 103),(R Z7742 u28 28),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3712,(R Z5239 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5287,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),Z6832,(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96)⟩,⟨(R u57 Z2518 57),Z7777,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3784⟩,⟨⟨(R u1 Z392 1),(R Z5400 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1659,Z6976,Z1659,Z1659⟩,Z2830,(R (R Z4425 u96 96) u102 102)⟩,⟨⟨(R u93 Z644 93),(R Z5617 u96 96),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z2044,Z7377,Z2044,Z2044⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z4986 u96 96)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5799,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u76 Z2287 76),Z7612,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3498,(R (R Z5146 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5320 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1364 u28 28),Z6858,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u116 (R u114 Z2602 114) 116),Z7818,(R u116 (R u114 Z2602 114) 116),(R u116 (R u114 Z2602 114) 116)⟩,Z3830⟩,⟨⟨Z460,(R Z5435 u96 96),Z460,Z460⟩,⟨(R u114 Z1746 114),Z7024,(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R Z2873 u87 87),(R Z4543 u102 102)⟩,⟨⟨Z685,(R Z5636 u96 96),Z685,Z685⟩,⟨(R u121 Z2123 121),(R Z7448 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3258 u125 125) u128 128),Z5028⟩,⟨⟨Z976,Z5837,Z976,Z976⟩,⟨(R Z2346 u125 125),(R Z7674 u44 44),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3614,(R Z5175 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5363 u90 90) u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1393,Z6886,Z1393,Z1393⟩,(R u116 Z2648 116),Z3875⟩,⟨⟨Z535,Z5474,Z535,Z535⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z7132 u28 28),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,(R u57 Z2945 57),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R u7 Z722 7),(R Z5724 u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z2183 u122 122),(R Z7497 u44 44),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3353,(R Z5068 u84 84)⟩,⟨⟨Z1112,Z6715,Z1112,Z1112⟩,⟨Z2413,(R Z7719 u44 44),Z2413,Z2413⟩,Z3672,(R Z5204 u90 90)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z5381 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z6919,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R (R Z2744 u54 54) u61 61),(R Z4185 u84 84)⟩,⟨⟨(R u76 Z590 76),(R (R Z5599 u96 96) u102 102),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7291,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z3030 57),(R Z4944 u90 90)⟩,⟨⟨(R u65 Z840 65),Z5753,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2230,Z7571,Z2230,Z2230⟩,Z3424,(R Z5095 u84 84)⟩,⟨⟨(R u7 Z1148 7),(R Z6783 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7748 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3722,(R Z5244 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5261 u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1193,(R Z6796 u28 28),Z1193,Z1193⟩,⟨Z2484,(R Z7754 u28 28),Z2484,Z2484⟩,Z3739⟩,⟨⟨(R u7 Z336 7),(R Z5387 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1563,Z6926,Z1563,Z1563⟩,(R Z2771 u125 125),(R Z4283 u90 90)⟩,⟨⟨(R u76 Z595 76),(R (R Z5605 u96 96) u102 102),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u103 (R u71 Z2013 71) 103),Z7301,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,(R u121 Z3045 121),(R Z4950 u90 90)⟩,⟨⟨(R u65 Z851 65),Z5767,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2239,(R Z7589 u28 28),Z2239,Z2239⟩,Z3441,(R (R Z5120 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5295,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1276 121),(R Z6841 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7797,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3803⟩,⟨⟨(R u65 Z421 65),(R Z5410 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1694 65),(R Z6996 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2849 u39 39),(R Z4439 u96 96)⟩,⟨⟨(R u30 Z655 30),(R Z5623 u96 96),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z2083,Z7416,Z2083,Z2083⟩,(R u116 Z3117 116),(R Z5002 u102 102)⟩,⟨⟨Z940,Z5813,Z940,Z940⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7623 u44 44),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3519,(R Z5155 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5326 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1372,(R Z6865 u44 44),Z1372,Z1372⟩,⟨(R Z2634 u52 52),Z7826,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3840⟩,⟨⟨(R u76 Z477 76),(R Z5441 u96 96),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u36 Z1773 36),Z7055,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R (R Z2902 u54 54) u64 64),Z4607⟩,⟨⟨(R Z701 u94 94),(R Z5647 u96 96),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z2136,Z7461,Z2136,Z2136⟩,Z3321,Z5050⟩,⟨⟨Z1046,Z5849,Z1046,Z1046⟩,⟨(R u126 Z2386 126),(R (R Z7693 u28 28) u44 44),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3645,(R Z5189 u84 84)⟩⟩,⟨⟨⟨Z267,(R (R Z5369 u90 90) u102 102),Z267,Z267⟩,⟨(R u93 Z1487 93),(R Z6891 u28 28),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u116 (R u114 Z2694 114) 116),Z3884⟩,⟨⟨(R u76 Z578 76),Z5484,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1895 u39 39),Z7195,(R Z1895 u39 39),(R Z1895 u39 39)⟩,(R u121 Z2957 121),(R Z4914 u84 84)⟩,⟨⟨Z778,(R Z5733 u102 102),Z778,Z778⟩,⟨Z2189,(R Z7524 u28 28),Z2189,Z2189⟩,Z3376,(R (R (R Z5077 u84 84) u90 90) u102 102)⟩,⟨⟨(R Z1126 u94 94),Z6726,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2428,(R Z7734 u28 28),Z2428,Z2428⟩,Z3691,Z5214⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5267 u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1200,Z6810,Z1200,Z1200⟩,⟨Z2498,(R Z7760 u28 28),Z2498,Z2498⟩,Z3757⟩,⟨⟨(R u7 Z340 7),(R Z5392 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u93 Z1592 93),(R Z6936 u28 28),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u126 (R u114 Z2809 114) 126),(R Z4303 u90 90)⟩,⟨⟨Z599,(R Z5609 u96 96),Z599,Z599⟩,⟨(R u103 (R u71 Z2021 71) 103),Z7327,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,(R u121 Z3055 121),Z4958⟩,⟨⟨Z859,Z5784,Z859,Z859⟩,⟨(R u76 Z2272 76),(R (R Z7593 u28 28) u44 44),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3449,(R (R Z5125 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5309,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u30 Z1305 30),(R Z6847 u28 28),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u121 Z2548 121),Z7803,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3823⟩,⟨⟨(R u65 Z430 65),(R Z5414 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1701 65),Z7003,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2853,(R Z4455 u96 96)⟩,⟨⟨Z663,(R Z5628 u96 96),Z663,Z663⟩,⟨(R u57 Z2095 57),(R Z7434 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3211,(R Z5011 u102 102)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5820,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z2323,Z7636,Z2323,Z2323⟩,Z3564,(R Z5163 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5344 u90 90) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1376,(R Z6874 u44 44),Z1376,Z1376⟩,⟨(R u116 Z2640 116),(R Z7843 u44 44),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3860⟩,⟨⟨Z493,(R Z5462 u102 102),Z493,Z493⟩,⟨(R u103 Z1808 103),(R Z7072 u28 28),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u116 Z2910 116),Z4647⟩,⟨⟨(R u7 Z707 7),(R Z5651 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7471,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3328,Z5056⟩,⟨⟨(R u93 Z1067 93),Z5864,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2401,Z7707,Z2401,Z2401⟩,Z3653,(R (R Z5195 u90 90) u96 96)⟩⟩,⟨⟨⟨Z272,(R Z5373 u90 90),Z272,Z272⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6895,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,Z2719,Z4087⟩,⟨⟨(R u76 Z582 76),Z5492,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1922 u69 69) u102 102),Z7265,(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4934⟩,⟨⟨(R u76 Z797 76),(R Z5745 u102 102),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z2213 u44 44),(R Z7528 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3385,(R (R Z5083 u84 84) u90 90)⟩,⟨⟨(R u7 Z1135 7),Z6756,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u103 Z2435 103),(R Z7738 u28 28),(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3707,(R (R Z5236 u96 96) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5282,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),Z6822,(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96)⟩,⟨(R Z2505 u128 128),Z7769,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3761⟩,⟨⟨(R u7 Z344 7),(R Z5396 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1614,(R Z6961 u28 28),Z1614,Z1614⟩,Z2826,(R Z4319 u96 96)⟩,⟨⟨(R u93 Z631 93),(R Z5614 u96 96),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z2030,(R (R Z7358 u28 28) u44 44),Z2030,Z2030⟩,(R u121 Z3059 121),(R Z4982 u96 96)⟩,⟨⟨(R Z887 u50 50),Z5794,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z2280,Z7605,Z2280,Z2280⟩,Z3472,(R (R Z5141 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5317 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1355,(R Z6852 u44 44),Z1355,Z1355⟩,⟨(R u116 (R u114 Z2590 114) 116),(R Z7812 u44 44),(R u116 (R u114 Z2590 114) 116),(R u116 (R u114 Z2590 114) 116)⟩,Z3827⟩,⟨⟨Z450,(R (R Z5432 u96 96) u102 102),Z450,Z450⟩,⟨Z1712,Z7017,Z1712,Z1712⟩,Z2862,(R Z4467 u96 96)⟩,⟨⟨Z680,(R Z5633 u96 96),Z680,Z680⟩,⟨(R u121 Z2117 121),(R Z7445 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3234 u61 61) u64 64),Z5020⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5833,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R Z2342 u125 125),Z7667,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3609,(R Z5170 u84 84)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z5349 u90 90) u96 96),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1389,Z6882,Z1389,Z1389⟩,(R u116 Z2645 116),Z3864⟩,⟨⟨(R u76 Z522 76),Z5469,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u36 Z1825 36),Z7121,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R Z2928 u128 128),Z4711⟩,⟨⟨(R u7 Z716 7),(R Z5717 u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2175,(R Z7491 u28 28),Z2175,Z2175⟩,Z3341,(R Z5064 u84 84)⟩,⟨⟨Z1103,Z5871,Z1103,Z1103⟩,⟨Z2407,(R Z7714 u44 44),Z2407,Z2407⟩,Z3663,(R Z5200 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z5378 u90 90),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z6900,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4145 u84 84) u102 102)⟩,⟨⟨(R u76 Z587 76),Z5504,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1937,Z7275,Z1937,Z1937⟩,(R u57 Z3021 57),(R (R Z4941 u90 90) u102 102)⟩,⟨⟨(R u1 Z823 1),(R Z5750 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2223,Z7551,Z2223,Z2223⟩,Z3413,(R (R Z5087 u84 84) u90 90)⟩,⟨⟨(R u7 Z1143 7),Z6764,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2450 u79 79),(R Z7743 u28 28),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3713,(R Z5240 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5288,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),Z6834,(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,⟨(R u57 Z2524 57),(R Z7778 u44 44),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3786⟩,⟨⟨(R u1 Z396 1),(R Z5401 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u1 Z1666 1),Z6987,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2836,(R (R Z4427 u96 96) u102 102)⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5618 u96 96),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u36 Z2047 36),Z7378,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4987 u96 96)⟩,⟨⟨Z917,Z5800,Z917,Z917⟩,⟨(R Z2289 u100 100),Z7613,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3501,(R (R Z5147 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5322 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1365 u28 28),(R Z6859 u44 44),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R u114 Z2611 114) u122 122),Z7820,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3831⟩,⟨⟨(R Z461 u12 12),(R Z5436 u96 96),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u114 Z1758 114),Z7026,(R u114 Z1758 114),(R u114 Z1758 114)⟩,Z2878,(R Z4551 u102 102)⟩,⟨⟨Z687,(R Z5637 u96 96),Z687,Z687⟩,⟨(R u121 Z2125 121),(R (R Z7449 u28 28) u44 44),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3259 u125 125) u128 128),Z5031⟩,⟨⟨Z982,Z5844,Z982,Z982⟩,⟨(R Z2347 u125 125),(R Z7688 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3616,(R Z5176 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5364 u90 90) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u76 Z1430 76),Z6887,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u116 Z2649 116),Z3880⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5479,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1871,(R Z7134 u28 28),Z1871,Z1871⟩,(R u57 Z2946 57),(R (R Z4908 u84 84) u96 96)⟩,⟨⟨(R u7 Z723 7),(R Z5725 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z2185 u122 122),(R Z7512 u28 28),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3357,(R Z5071 u84 84)⟩,⟨⟨Z1114,Z6716,Z1114,Z1114⟩,⟨(R Z2423 u39 39),(R Z7723 u44 44),(R Z2423 u39 39),(R Z2423 u39 39)⟩,Z3674,(R Z5205 u90 90)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z5382 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1553,Z6920,Z1553,Z1553⟩,(R Z2745 u61 61),(R Z4191 u90 90)⟩,⟨⟨(R u76 Z591 76),(R (R Z5600 u96 96) u102 102),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7293,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u57 Z3031 57),(R Z4945 u90 90)⟩,⟨⟨(R u65 Z843 65),Z5754,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2233,(R Z7578 u28 28),Z2233,Z2233⟩,Z3425,(R (R (R Z5116 u84 84) u96 96) u102 102)⟩,⟨⟨(R u7 Z1149 7),Z6785,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7749 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3733,(R Z5245 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5264 u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1195,Z6799,Z1195,Z1195⟩,⟨Z2491,(R (R Z7755 u28 28) u44 44),Z2491,Z2491⟩,Z3753⟩,⟨⟨(R u7 Z337 7),(R Z5388 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1572,Z6927,Z1572,Z1572⟩,(R u126 Z2800 126),(R Z4295 u90 90)⟩,⟨⟨(R u76 Z596 76),(R (R Z5606 u96 96) u102 102),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u103 (R u71 Z2016 71) 103),Z7314,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,(R u121 Z3046 121),(R Z4951 u90 90)⟩,⟨⟨(R u65 Z853 65),Z5772,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2240,(R Z7590 u28 28),Z2240,Z2240⟩,Z3443,(R (R Z5122 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5296,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1277 121),(R Z6843 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z7799 u44 44),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3805⟩,⟨⟨(R u65 Z422 65),(R Z5411 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1695 65),(R (R Z6997 u28 28) u44 44),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2850 u39 39),(R Z4443 u96 96)⟩,⟨⟨Z657,(R Z5624 u96 96),Z657,Z657⟩,⟨(R u57 Z2086 57),Z7418,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3120 u122 122) u128 128),(R Z5003 u102 102)⟩,⟨⟨Z942,Z5815,Z942,Z942⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7627 u44 44),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3524,(R Z5156 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5341 u90 90) u96 96) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1373,Z6866,Z1373,Z1373⟩,⟨(R Z2635 u52 52),(R Z7827 u44 44),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3854⟩,⟨⟨(R u76 Z479 76),(R Z5456 u102 102),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1791 u39 39),(R Z7058 u28 28),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R (R Z2903 u52 52) u64 64),Z4619⟩,⟨⟨(R Z702 u94 94),(R Z5648 u96 96),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7463,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3324,Z5052⟩,⟨⟨(R Z1049 u29 29),Z5850,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u126 Z2390 126),(R Z7694 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3647,(R Z5191 u84 84)⟩⟩,⟨⟨⟨Z268,(R (R Z5370 u90 90) u102 102),Z268,Z268⟩,⟨(R u93 Z1490 93),Z6892,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u116 Z2697 116),Z3885⟩,⟨⟨(R u76 Z579 76),Z5486,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1897 u39 39),(R Z7217 u28 28),(R Z1897 u39 39),(R Z1897 u39 39)⟩,(R u121 Z2961 121),(R Z4919 u84 84)⟩,⟨⟨(R Z779 u12 12),(R Z5736 u102 102),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z2207,(R Z7525 u28 28),Z2207,Z2207⟩,Z3380,(R (R Z5079 u84 84) u90 90)⟩,⟨⟨(R Z1127 u94 94),Z6732,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u103 Z2429 103),(R Z7735 u28 28),(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3692,Z5215⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5270,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1203,Z6811,Z1203,Z1203⟩,⟨(R Z2501 u128 128),(R Z7762 u28 28),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3758⟩,⟨⟨(R u7 Z341 7),(R Z5393 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z6939,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,(R u126 Z2813 126),(R Z4307 u90 90)⟩,⟨⟨(R Z620 u29 29),(R Z5610 u96 96),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u103 (R u71 Z2022 71) 103),Z7337,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,(R u121 Z3056 121),Z4964⟩,⟨⟨Z864,Z5788,Z864,Z864⟩,⟨Z2274,(R Z7594 u28 28),Z2274,Z2274⟩,Z3469,(R (R Z5126 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5311,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6848,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2550 121),(R Z7808 u44 44),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3824⟩,⟨⟨(R u65 Z431 65),(R Z5415 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1703 65),Z7009,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u103 Z2854 103),(R Z4459 u96 96)⟩,⟨⟨(R u30 Z664 30),(R Z5629 u96 96),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u57 Z2099 57),Z7437,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3231,Z5013⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5821,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z2325,Z7637,Z2325,Z2325⟩,Z3572,(R Z5165 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5345 u90 90) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1377,Z6875,Z1377,Z1377⟩,⟨(R u116 Z2642 116),(R Z7845 u44 44),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3861⟩,⟨⟨(R Z514 u12 12),(R Z5463 u102 102),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1815 u67 67) u100 100),Z7077,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,(R u116 Z2911 116),Z4659⟩,⟨⟨(R u7 Z710 7),(R Z5652 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7479 u44 44),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3335,(R (R Z5057 u84 84) u90 90)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z5866,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2402,(R Z7708 u44 44),Z2402,Z2402⟩,Z3656,(R (R Z5197 u90 90) u102 102)⟩⟩,⟨⟨⟨Z290,(R Z5374 u90 90),Z290,Z290⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6896,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,Z2731,Z4091⟩,⟨⟨(R u76 Z584 76),Z5493,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1925,Z7267,Z1925,Z1925⟩,Z3018,Z4936⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),(R Z5746 u102 102),(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨Z2217,(R Z7530 u28 28),Z2217,Z2217⟩,Z3386,(R (R Z5084 u84 84) u90 90)⟩,⟨⟨(R u7 Z1137 7),Z6757,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2439,(R Z7740 u28 28),Z2439,Z2439⟩,Z3708,(R Z5237 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5284,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R Z6829 u28 28),(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨(R Z2506 u128 128),Z7771,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3762⟩,⟨⟨Z387,(R Z5398 u90 90),Z387,Z387⟩,⟨(R u30 Z1620 30),Z6964,(R u30 Z1620 30),(R u30 Z1620 30)⟩,Z2827,Z4343⟩,⟨⟨Z632,(R Z5615 u96 96),Z632,Z632⟩,⟨(R u36 Z2041 36),Z7370,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u121 Z3060 121),(R Z4983 u96 96)⟩,⟨⟨(R u114 Z897 114),Z5795,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u76 Z2281 76),Z7607,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3475,(R (R Z5144 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5318 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1358,Z6856,Z1358,Z1358⟩,⟨(R u116 (R u114 Z2598 114) 116),(R Z7814 u44 44),(R u116 (R u114 Z2598 114) 116),(R u116 (R u114 Z2598 114) 116)⟩,Z3828⟩,⟨⟨Z458,(R Z5433 u96 96),Z458,Z458⟩,⟨(R u36 Z1723 36),Z7022,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u103 Z2865 103),(R Z4523 u102 102)⟩,⟨⟨Z682,(R Z5634 u96 96),Z682,Z682⟩,⟨(R u121 Z2119 121),(R Z7446 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3235 u61 61) u64 64),Z5021⟩,⟨⟨Z971,Z5834,Z971,Z971⟩,⟨(R Z2344 u125 125),Z7668,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3611,(R Z5171 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5350 u90 90) u96 96),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1390,Z6884,Z1390,Z1390⟩,(R u116 Z2646 116),Z3866⟩,⟨⟨(R u76 Z523 76),Z5471,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u36 Z1831 36),(R Z7124 u44 44),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u57 Z2939 57),Z4727⟩,⟨⟨(R u7 Z719 7),(R Z5721 u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z2177,Z7494,Z2177,Z2177⟩,Z3351,(R Z5065 u84 84)⟩,⟨⟨Z1105,Z5872,Z1105,Z1105⟩,⟨Z2408,Z7715,Z2408,Z2408⟩,Z3670,(R Z5201 u90 90)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z5379 u90 90),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z6911,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R (R Z2741 u54 54) u61 61),(R Z4173 u84 84)⟩,⟨⟨(R u76 Z588 76),Z5506,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7283 u44 44),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z3022 57),(R Z4942 u90 90)⟩,⟨⟨(R u1 Z825 1),(R Z5751 u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2224,(R Z7557 u44 44),Z2224,Z2224⟩,Z3415,(R (R Z5089 u84 84) u96 96)⟩,⟨⟨(R u7 Z1145 7),Z6772,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2454,(R (R Z7744 u28 28) u44 44),Z2454,Z2454⟩,Z3716,(R Z5242 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5289,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1235,(R Z6835 u44 44),Z1235,Z1235⟩,⟨(R u57 Z2525 57),Z7779,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3787⟩,⟨⟨(R u1 Z398 1),(R Z5402 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1672 1),(R Z6988 u44 44),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2846 u39 39),(R Z4429 u96 96)⟩,⟨⟨Z652,(R Z5620 u96 96),Z652,Z652⟩,⟨Z2050,(R Z7392 u44 44),Z2050,Z2050⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4988 u96 96)⟩,⟨⟨Z919,Z5801,Z919,Z919⟩,⟨Z2295,(R Z7614 u44 44),Z2295,Z2295⟩,Z3503,(R Z5150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5323 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1368,Z6860,Z1368,Z1368⟩,⟨Z2613,Z7822,Z2613,Z2613⟩,Z3833⟩,⟨⟨(R u76 Z467 76),(R Z5438 u96 96),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z7027 u44 44),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,Z2888,Z4575⟩,⟨⟨Z693,(R Z5644 u96 96),Z693,Z693⟩,⟨(R u121 Z2126 121),(R Z7450 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3260 u125 125) u128 128),Z5034⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5845,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u126 Z2377 126),(R Z7690 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3619,(R Z5185 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5365 u90 90) u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z6888,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,Z2658,Z3881⟩,⟨⟨(R u76 Z573 76),Z5480,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1879,(R Z7136 u28 28),Z1879,Z1879⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4910 u84 84) u102 102)⟩,⟨⟨(R u7 Z725 7),(R Z5729 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z2186 u122 122),Z7515,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3372,(R Z5072 u84 84)⟩,⟨⟨Z1121,Z6723,Z1121,Z1121⟩,⟨(R Z2425 u39 39),(R Z7727 u44 44),(R Z2425 u39 39),(R Z2425 u39 39)⟩,Z3675,(R Z5206 u90 90)⟩⟩,⟨⟨⟨(R u7 Z312 7),(R Z5383 u90 90),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1558,(R Z6922 u28 28),Z1558,Z1558⟩,(R Z2766 u125 125),(R Z4203 u96 96)⟩,⟨⟨(R u76 Z592 76),(R (R Z5601 u96 96) u102 102),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u103 (R u71 Z2007 71) 103),Z7294,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,(R u57 Z3032 57),(R Z4947 u90 90)⟩,⟨⟨(R u65 Z845 65),Z5760,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2236,Z7581,Z2236,Z2236⟩,Z3427,(R (R Z5117 u84 84) u96 96)⟩,⟨⟨Z1182,Z6786,Z1182,Z1182⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z7750 u28 28) u44 44),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3735,(R Z5246 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5265 u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1197,(R Z6802 u44 44),Z1197,Z1197⟩,⟨Z2493,(R Z7758 u28 28),Z2493,Z2493⟩,Z3754⟩,⟨⟨(R u7 Z338 7),(R Z5389 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1574 u29 29),Z6932,(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R u126 (R u114 Z2803 114) 126),(R Z4297 u90 90)⟩,⟨⟨(R u76 Z597 76),(R (R Z5607 u96 96) u102 102),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u103 (R u71 Z2018 71) 103),(R Z7322 u28 28),(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,(R u121 Z3047 121),(R Z4953 u96 96)⟩,⟨⟨(R u65 Z854 65),Z5773,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2241,(R Z7591 u28 28),Z2241,Z2241⟩,Z3445,(R (R Z5123 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5304,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z6844 u28 28) u44 44),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u121 Z2544 121),Z7800,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3806⟩,⟨⟨(R u65 Z424 65),(R Z5412 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1698 65),(R Z6998 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2851 u39 39),(R Z4451 u96 96)⟩,⟨⟨(R u30 Z658 30),(R Z5625 u96 96),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u57 Z2089 57),(R Z7419 u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3207 126),(R Z5007 u102 102)⟩,⟨⟨Z943,Z5816,Z943,Z943⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7629 u44 44),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3545,(R Z5158 u84 84)⟩⟩,⟨⟨⟨Z87,(R (R Z5342 u90 90) u96 96),Z87,Z87⟩,⟨Z1374,Z6868,Z1374,Z1374⟩,⟨(R Z2637 u52 52),Z7834,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3858⟩,⟨⟨(R u76 Z481 76),(R Z5457 u102 102),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u103 Z1802 103),Z7068,(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4635⟩,⟨⟨(R Z703 u94 94),(R Z5649 u96 96),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7468,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3326,Z5053⟩,⟨⟨(R u93 Z1054 93),Z5851,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u126 Z2393 126),(R Z7696 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3649,(R Z5192 u84 84)⟩⟩,⟨⟨⟨Z269,(R (R Z5371 u90 90) u102 102),Z269,Z269⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z6893,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,(R u116 (R u114 Z2703 114) 116),(R Z4059 u90 90)⟩,⟨⟨(R u76 Z580 76),Z5487,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u103 Z1908 103),Z7241,(R u103 Z1908 103),(R u103 Z1908 103)⟩,(R u121 Z2962 121),(R Z4921 u90 90)⟩,⟨⟨(R Z780 u12 12),(R Z5737 u102 102),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z2210 u44 44),(R Z7526 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3382,(R (R Z5080 u84 84) u90 90)⟩,⟨⟨(R Z1128 u94 94),Z6733,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2430,(R Z7736 u28 28),Z2430,Z2430⟩,Z3694,Z5218⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5274,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1205,Z6813,Z1205,Z1205⟩,⟨(R Z2503 u128 128),(R (R Z7763 u28 28) u44 44),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3759⟩,⟨⟨(R u7 Z342 7),(R Z5394 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u30 Z1608 30),Z6940,(R u30 Z1608 30),(R u30 Z1608 30)⟩,(R u126 (R u114 Z2816 114) 126),(R Z4311 u90 90)⟩,⟨⟨Z621,(R Z5612 u96 96),Z621,Z621⟩,⟨(R u103 (R u71 Z2023 71) 103),(R Z7343 u28 28),(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,(R u121 Z3057 121),(R (R Z4980 u96 96) u102 102)⟩,⟨⟨Z875,Z5792,Z875,Z875⟩,⟨(R u76 Z2275 76),(R Z7596 u28 28),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3470,(R (R Z5138 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5314 u90 90) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1341,Z6849,Z1341,Z1341⟩,⟨(R u121 Z2551 121),Z7809,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3825⟩,⟨⟨Z436,(R Z5416 u90 90),Z436,Z436⟩,⟨(R u65 Z1704 65),(R Z7012 u44 44),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2856,(R Z4463 u96 96)⟩,⟨⟨(R u30 Z666 30),(R Z5630 u96 96),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u121 Z2112 121),Z7439,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R Z3232 u61 61) u64 64),Z5016⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5822,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2330,(R Z7649 u28 28),Z2330,Z2330⟩,Z3575,(R Z5167 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5347 u90 90) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1378,(R Z6878 u44 44),Z1378,Z1378⟩,(R u116 Z2643 116),Z3862⟩,⟨⟨(R Z515 u12 12),Z5466,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u36 Z1819 36),(R Z7097 u28 28),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u116 Z2916 116),Z4663⟩,⟨⟨(R u7 Z713 7),(R Z5715 u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z2164,(R Z7483 u44 44),Z2164,Z2164⟩,Z3337,(R (R Z5060 u84 84) u96 96)⟩,⟨⟨Z1076,Z5868,Z1076,Z1076⟩,⟨Z2404,Z7712,Z2404,Z2404⟩,Z3658,(R Z5198 u90 90)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5375 u90 90),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z6897 u44 44),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,Z2732,Z4111⟩,⟨⟨(R u76 Z585 76),Z5501,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1928,(R Z7268 u44 44),Z1928,Z1928⟩,(R u57 Z3019 57),(R Z4937 u90 90)⟩,⟨⟨Z811,(R Z5748 u102 102),Z811,Z811⟩,⟨Z2219,Z7546,Z2219,Z2219⟩,Z3388,(R (R Z5085 u84 84) u90 90)⟩,⟨⟨(R u7 Z1139 7),Z6759,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u103 Z2441 103),(R Z7741 u28 28),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3710,(R Z5238 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5285,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z6831,(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨Z2507,(R Z7772 u44 44),Z2507,Z2507⟩,Z3763⟩,⟨⟨(R u1 Z389 1),(R Z5399 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6975,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,Z2829,Z4359⟩,⟨⟨(R u93 Z635 93),(R Z5616 u96 96),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u36 Z2042 36),(R Z7373 u44 44),(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3071,(R Z4984 u96 96)⟩,⟨⟨(R u114 Z909 114),Z5798,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u76 Z2284 76),(R Z7608 u44 44),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3491,(R (R Z5145 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5319 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1363 u28 28),Z6857,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u116 (R u114 Z2599 114) 116),Z7816,(R u116 (R u114 Z2599 114) 116),(R u116 (R u114 Z2599 114) 116)⟩,Z3829⟩,⟨⟨Z459,(R Z5434 u96 96),Z459,Z459⟩,⟨(R u36 Z1725 36),(R Z7023 u44 44),(R u36 Z1725 36),(R u36 Z1725 36)⟩,(R u103 Z2868 103),(R Z4539 u102 102)⟩,⟨⟨Z683,(R Z5635 u96 96),Z683,Z683⟩,⟨(R u121 Z2121 121),(R Z7447 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3257,Z5027⟩,⟨⟨Z973,Z5836,Z973,Z973⟩,⟨(R Z2345 u125 125),Z7672,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3613,(R Z5173 u84 84)⟩⟩,⟨⟨⟨(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R (R Z5351 u90 90) u96 96),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100)⟩,⟨Z1391,Z6885,Z1391,Z1391⟩,(R u116 Z2647 116),Z3868⟩,⟨⟨(R u76 Z529 76),Z5473,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z7128 u28 28),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,(R u57 Z2940 57),(R Z4904 u84 84)⟩,⟨⟨(R u7 Z720 7),(R Z5723 u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z2180,Z7496,Z2180,Z2180⟩,Z3352,(R Z5066 u84 84)⟩,⟨⟨Z1108,Z6713,Z1108,Z1108⟩,⟨Z2411,Z7717,Z2411,Z2411⟩,Z3671,(R Z5203 u90 90)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z5380 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z6918,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R (R Z2743 u54 54) u61 61),(R Z4183 u84 84)⟩,⟨⟨(R u76 Z589 76),(R (R Z5598 u96 96) u102 102),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7289 u44 44),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u57 Z3029 57),(R Z4943 u90 90)⟩,⟨⟨(R u1 Z827 1),(R Z5752 u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2225,(R Z7568 u28 28),Z2225,Z2225⟩,Z3422,(R Z5094 u84 84)⟩,⟨⟨(R u7 Z1146 7),Z6774,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2463,(R Z7747 u28 28),Z2463,Z2463⟩,Z3719,(R Z5243 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5290,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u57 Z1239 57),(R Z6839 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z7787 u44 44),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3789⟩,⟨⟨(R u65 Z415 65),(R Z5408 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1689 65),(R Z6993 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2847,(R Z4431 u96 96)⟩,⟨⟨Z653,(R Z5621 u96 96),Z653,Z653⟩,⟨(R Z2054 u39 39),Z7404,(R Z2054 u39 39),(R Z2054 u39 39)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4989 u96 96)⟩,⟨⟨Z926,Z5810,Z926,Z926⟩,⟨Z2310,Z7615,Z2310,Z2310⟩,Z3505,(R Z5152 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5324 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1369,Z6863,Z1369,Z1369⟩,⟨Z2625,(R Z7823 u44 44),Z2625,Z2625⟩,Z3835⟩,⟨⟨(R u76 Z470 76),(R Z5439 u96 96),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1765,(R Z7031 u44 44),Z1765,Z1765⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4579⟩,⟨⟨Z696,(R Z5645 u96 96),Z696,Z696⟩,⟨(R u121 Z2128 121),(R Z7452 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3261 u125 125) u128 128),Z5035⟩,⟨⟨Z1023,Z5846,Z1023,Z1023⟩,⟨(R u126 Z2380 126),(R Z7691 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3620,(R Z5186 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5366 u90 90) u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1484 93),Z6889,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2665,Z3882⟩,⟨⟨(R u76 Z575 76),Z5481,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1893 u39 39),(R Z7148 u44 44),(R Z1893 u39 39),(R Z1893 u39 39)⟩,(R u121 Z2955 121),(R Z4912 u84 84)⟩,⟨⟨Z758,(R Z5730 u102 102),Z758,Z758⟩,⟨(R Z2187 u122 122),(R Z7518 u44 44),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3373,(R (R Z5073 u84 84) u90 90)⟩,⟨⟨(R Z1123 u94 94),Z6724,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2426 u39 39),(R Z7729 u44 44),(R Z2426 u39 39),(R Z2426 u39 39)⟩,Z3677,(R Z5207 u90 90)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u39 39),(R Z5385 u90 90),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨Z1560,Z6924,Z1560,Z1560⟩,(R Z2767 u125 125),(R (R Z4263 u90 90) u96 96)⟩,⟨⟨(R u76 Z593 76),(R (R Z5603 u96 96) u102 102),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u103 (R u71 Z2010 71) 103),(R Z7297 u28 28),(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,(R u57 Z3033 57),(R Z4948 u90 90)⟩,⟨⟨(R u65 Z847 65),Z5761,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2237,(R Z7584 u44 44),Z2237,Z2237⟩,Z3428,(R (R Z5118 u84 84) u96 96)⟩,⟨⟨Z1187,Z6788,Z1187,Z1187⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7751 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3737,(R Z5258 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22434 ok22434)
