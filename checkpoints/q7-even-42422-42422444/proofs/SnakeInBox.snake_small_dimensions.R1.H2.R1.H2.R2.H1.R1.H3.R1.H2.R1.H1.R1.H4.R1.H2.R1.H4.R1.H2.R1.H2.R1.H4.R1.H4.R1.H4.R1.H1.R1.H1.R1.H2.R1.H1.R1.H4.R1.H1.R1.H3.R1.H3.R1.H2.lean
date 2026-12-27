import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s37100 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440961) (lf 999906881764573252) (lf 90117)) (node (lf 11208532131) (lf 1080983764853276683) (lf 11208532131) (lf 11208532131)) (node (lf 5973286983) (lf 1026926274868248640) (lf 5973286983) (lf 5973286983)) (node (lf 1859747) (lf 855768600991186956) (lf 1859747) (lf 1859747))) (node (node (lf 614411) (lf 3424633) (lf 614411) (lf 614411)) (node (lf 97318390292645) (lf 7822320292945868685340) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989007) (lf 1026938369496236108) (lf 14966989007) (lf 14966989007)) (node (lf 130857051963562) (lf 7674755343157132083220) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1204243) (lf 981879282806915083) (lf 1204243) (lf 1204243)) (node (lf 101167016476820) (lf 8412616112101741101100) (lf 101167016476820) (lf 101167016476820)) (node (lf 48934106488855) (lf 8855473108646722584676) (lf 48934106488855) (lf 48934106488855)) (node (lf 991349) (lf 909828290133966874) (lf 991349) (lf 991349))) (node (node (lf 118757323341960) (lf 109960223096904) (lf 118757323341960) (lf 118757323341960)) (node (lf 140750441922736) (lf 9150548930943806783542) (lf 140750441922736) (lf 140750441922736)) (node (lf 122610245066955) (lf 7453250292487068925960) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326217) (lf 999900283486847014) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597573) (lf 3375437) (lf 936856487383924804) (lf 1597573)) (node (lf 125905692565637) (lf 1035953265466703883) (lf 125905692565637) (lf 125905692565637)) (node (lf 119311039013063) (lf 8855419045659984740416) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449927751) (lf 7453277316283856453644) (lf 7449927751) (lf 7449927751))) (node (node (lf 774698310208405636) (lf 3441023) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3154468903) (lf 8855392004271011168284) (lf 3154468903) (lf 3154468903)) (node (lf 132505178595529) (lf 1117019159478976588) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856897071) (lf 6494001593950499291158) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7748434236364146507923) (lf 963870384875814966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 8855401020266358947884) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068439) (lf 111063426048074) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577650871) (lf 936839987327189024) (lf 16577650871) (lf 16577650871))) (node (node (lf 981870491076804746) (lf 1080973869248479243) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 46734412128323) (lf 1026926274868150330) (lf 46734412128323) (lf 46734412128323)) (node (lf 15101305051) (lf 909831587460890632) (lf 15101305051) (lf 15101305051)) (node (lf 3277077) (lf 8781559997477323096102) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3490135) (lf 7969930296323065118788) (lf 1409392645)) (node (lf 2617548809) (lf 774704901707366428) (lf 2617548809) (lf 2617548809)) (node (lf 99739700883462732043010058) (lf 8043735289215570313288) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108012517094375590) (lf 8191264172823892541452) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1187975) (lf 954848888546885643) (lf 1187975) (lf 1187975)) (node (lf 7583703087) (lf 8486529180390187106332) (lf 7583703087) (lf 7583703087)) (node (lf 5839151123) (lf 9150611997831264501844) (lf 5839151123) (lf 5839151123)) (node (lf 7583965233) (lf 891813891356016662) (lf 7583965233) (lf 7583965233))) (node (node (lf 14295408773) (lf 109955995090955) (lf 14295408773) (lf 14295408773)) (node (lf 16711622839) (lf 9150666019036560490540) (lf 16711622839) (lf 16711622839)) (node (lf 119311441764553) (lf 8191020976244990836744) (lf 119311441764553) (lf 119311441764553)) (node (lf 2105565) (lf 118760007204896) (lf 2105565) (lf 2105565))) (node (node (lf 121506572230797) (lf 136348502523980) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026937276696404162) (lf 1035944469373550650) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 123710025162959) (lf 7969930263337716285448) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178785) (lf 8781559999676346351658) (lf 3178785) (lf 3178785)))) (node (node (node (lf 73735) (lf 3342687) (lf 73735) (lf 73735)) (node (lf 11745452195) (lf 900805692213379100) (lf 11745452195) (lf 11745452195)) (node (lf 100344827939109294114947084) (lf 1035951073020133448) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8121000009) (lf 828759098391920660) (lf 8121000009) (lf 8121000009))) (node (node (lf 2214731789) (lf 1116978477548142599) (lf 2214731789) (lf 2214731789)) (node (lf 8855301943827497320592) (lf 1026915279751823404) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 102762974726246480931749908) (lf 9150666042126304673878) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958547) (lf 8191264178321450680342) (lf 958547) (lf 958547))) (node (node (lf 14429708439) (lf 954868683179196480) (lf 14429708439) (lf 14429708439)) (node (lf 106115691372719) (lf 8412616117599299239990) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101272265) (lf 6125057697579801018376) (lf 15101272265) (lf 15101272265)) (node (lf 3195139) (lf 7969885242734605287460) (lf 3195139) (lf 3195139))) (node (node (lf 14966579355) (lf 981902375571374166) (lf 14966579355) (lf 14966579355)) (node (lf 127008023060679) (lf 1080989262411497530) (lf 127008023060679) (lf 127008023060679)) (node (lf 9445746397716005191888) (lf 7969660049559096819724) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3391789) (lf 8191264192615101841456) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 155655) (lf 3195205) (lf 999907981276201030) (lf 155655)) (node (lf 11476983971) (lf 125359358771211) (lf 11476983971) (lf 11476983971)) (node (lf 5436416069) (lf 8412670166292385923136) (lf 5436416069) (lf 5436416069)) (node (lf 7315693637) (lf 7969687071156861091852) (lf 7315693637) (lf 7315693637))) (node (node (lf 1663115) (lf 3187075) (lf 1663115) (lf 1663115)) (node (lf 130304007577765) (lf 8412616103305648078876) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714443) (lf 1026940568519524428) (lf 16040714443) (lf 16040714443)) (node (lf 7584194605) (lf 828747003898052630) (lf 7584194605) (lf 7584194605))) (node (node (lf 5570207763) (lf 1026915279751708683) (lf 5570207763) (lf 5570207763)) (node (lf 1396180759362289702) (lf 954857684640301100) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 103367511432038939215151174) (lf 666609718516678668) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 991351) (lf 882809990904578074) (lf 991351) (lf 991351))) (node (node (lf 118759605043336) (lf 954873077803057163) (lf 118759605043336) (lf 118759605043336)) (node (lf 5033730115) (lf 1035951071812173878) (lf 5033730115) (lf 5033730115)) (node (lf 999920078253867210) (lf 7453277314084833198088) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260685) (lf 972881984257458214) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597575) (lf 3539277) (lf 972886383914582086) (lf 1597575)) (node (lf 3691307043) (lf 1080989264223535204) (lf 3691307043) (lf 3691307043)) (node (lf 114912455598217) (lf 1117015865776078912) (lf 114912455598217) (lf 114912455598217)) (node (lf 61029808365607) (lf 909828289194442764) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 253969) (lf 100064886702087) (lf 253969) (lf 253969)) (node (lf 11879702695) (lf 8486466129995403804700) (lf 11879702695) (lf 11879702695)) (node (lf 132505178546321) (lf 8486466160781729382484) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175194319) (lf 855777397755428886) (lf 16175194319) (lf 16175194319))) (node (node (lf 1243008891726479364) (lf 123157516566539) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 135801968320663) (lf 8486484153190006341676) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 855760904141242376) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775325369) (lf 936845484885409824) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 18143888236557) (lf 1117002666804314123) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 954873077803057210) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101304989) (lf 7305793433487435923464) (lf 15101304989) (lf 15101304989)) (node (lf 3227927) (lf 7453277332776530870314) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630683653) (lf 3342681) (lf 7969930297422576746566) (lf 4630683653)) (node (lf 319497) (lf 8043555121041219354652) (lf 319497) (lf 319497)) (node (lf 14698537163) (lf 8855392028460266979400) (lf 14698537163) (lf 14698537163)) (node (lf 8121016421) (lf 7231799298206673846292) (lf 8121016421) (lf 8121016421))) (node (node (lf 1302667) (lf 981870486713761803) (lf 1302667) (lf 1302667)) (node (lf 62126769446957) (lf 9150620974244193681436) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916691) (lf 8412697199984778100822) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363537) (lf 1071957876451164182) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14295474325) (lf 119852807700491) (lf 14295474325) (lf 14295474325)) (node (lf 16711688377) (lf 1026920777309962294) (lf 16711688377) (lf 16711688377)) (node (lf 136904298930391) (lf 7453160220494521352200) (lf 136904298930391) (lf 136904298930391)) (node (lf 25636552814) (lf 6494001601647080685604) (lf 25636552814) (lf 25636552814))) (node (node (lf 120956816408716) (lf 981901276059746388) (lf 120956816408716) (lf 120956816408716)) (node (lf 1026937276495052932) (lf 1026938369496236090) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8265145767599913156766) (lf 5682263784414951669772) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3326241) (lf 891817191635730480) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1122439) (lf 3285391) (lf 1122439) (lf 1122439)) (node (lf 26941055131661) (lf 1035913683047759900) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 8855464086054305038408) (lf 5436465227) (lf 5436465227)) (node (lf 991345) (lf 909828289731313684) (lf 991345) (lf 991345))) (node (node (lf 3288473609) (lf 819749693805658123) (lf 3288473609) (lf 3288473609)) (node (lf 3959873587) (lf 864785691555921964) (lf 3959873587) (lf 3959873587)) (node (lf 119311307415701) (lf 8486529214475047567450) (lf 119311307415701) (lf 119311307415701)) (node (lf 974899) (lf 909811792090497050) (lf 974899) (lf 974899))) (node (node (lf 7896026205551422750854) (lf 981890277923356683) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105565935550622) (lf 123157516746806) (lf 105565935550622) (lf 105565935550622)) (node (lf 1794139) (lf 7453223270889304653832) (lf 1794139) (lf 1794139)) (node (lf 3285391) (lf 7453250308979743342630) (lf 3285391) (lf 3285391))) (node (node (lf 35736342749213) (lf 1035945571099918422) (lf 35736342749213) (lf 35736342749213)) (node (lf 8486430125394151096454) (lf 1117024657037197370) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1153045214564909264) (lf 675616912067182604) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3408183) (lf 8191327243009885143088) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548875) (lf 3211591) (lf 999910180299456586) (lf 548875)) (node (lf 15235113123) (lf 126458870718566) (lf 15235113123) (lf 15235113123)) (node (lf 4899512329) (lf 1008923977160769600) (lf 4899512329) (lf 4899512329)) (node (lf 130307497435301) (lf 909804095509102604) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 81000833945388945089052676) (lf 3416479) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693907620) (lf 981870486714155036) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1712209) (lf 125359358771276) (lf 1712209) (lf 1712209)) (node (lf 1974509) (lf 765694402843901974) (lf 1974509) (lf 1974509))) (node (node (lf 10403094675) (lf 1116987274916986924) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 1026915279751970860) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653084887) (lf 909808496441638932) (lf 135804653084887) (lf 135804653084887)) (node (lf 974935) (lf 7674755346455666966554) (lf 974935) (lf 974935))) (node (node (lf 85231410240267290920763402) (lf 981894678989979720) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161584323) (lf 8855464076158700388406) (lf 14161584323) (lf 14161584323)) (node (lf 999919527894007962) (lf 882806691161735176) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211535) (lf 8191237165519779430438) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335443) (lf 3260753) (lf 972888582937837642) (lf 1335443)) (node (lf 127005875298467) (lf 1080990361923141643) (lf 127005875298467) (lf 127005875298467)) (node (lf 7969930299079227113608) (lf 8855473088855513284672) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 127008828350631) (lf 882809989965053964) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 253963) (lf 774704907143184412) (lf 253963) (lf 253963)) (node (lf 12819226795) (lf 8412697168098940895260) (lf 12819226795) (lf 12819226795)) (node (lf 1080978823360086160) (lf 8412697198885266473044) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16040911055) (lf 7231916392896497319958) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220755) (lf 1035927976698888203) (lf 1220755) (lf 1220755)) (node (lf 9076626847213796245654) (lf 1035951071141085228) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 5534689829625983565832) (lf 1777753) (lf 1777753)) (node (lf 136905708208312) (lf 108863999754272) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 18143888187405) (lf 117656804573260) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926681115941660810297348) (lf 1035937872303685690) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 52232909938767) (lf 8781532959386884407304) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162395) (lf 936853187506864170) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074084997) (lf 3473755) (lf 8191291228506517274698) (lf 11074084997)) (node (lf 401417) (lf 8855211860285916020764) (lf 401417) (lf 401417)) (node (lf 59928820162635) (lf 8486466154184659615816) (lf 59928820162635) (lf 59928820162635)) (node (lf 7584145481) (lf 7453178241490100633620) (lf 7584145481) (lf 7584145481))) (node (node (lf 1433735) (lf 1026906483658555403) (lf 1433735) (lf 1433735)) (node (lf 132503030849709) (lf 8043600165833586163756) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569923) (lf 1035951073959657558) (lf 14698569923) (lf 14698569923)) (node (lf 141303419117745) (lf 936853186164686870) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10256632915856606773254) (lf 126453166161978) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11584825526706189451290) (lf 7896071254737473241142) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 16711885015) (lf 855768600722751496) (lf 16711885015) (lf 16711885015)) (node (lf 17249018081) (lf 855780697229885476) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214846491) (lf 1026937272333533268) (lf 2214846491) (lf 2214846491)) (node (lf 98530627489893313900199942) (lf 1026940568519524410) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1004422578034032798) (lf 6272559594774731063308) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3424553) (lf 7453367408067613327408) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1122313) (lf 3539313) (lf 1122313) (lf 1122313)) (node (lf 59926403964941) (lf 7896071240443822080028) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302214727) (lf 9150666034429723279432) (lf 5302214727) (lf 5302214727)) (node (lf 16040878283) (lf 909831588266197012) (lf 16040878283) (lf 16040878283))) (node (node (lf 5436219409) (lf 864785690750451723) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 1008911881190506540) (lf 12282388643) (lf 12282388643)) (node (lf 972894631594852500) (lf 9150621008329054142554) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13651122103079349665842) (lf 7453232287984164061210) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 12416376969) (lf 1035933476472012864) (lf 12416376969) (lf 12416376969)) (node (lf 1581121) (lf 1008922876978036790) (lf 1581121) (lf 1581121)) (node (lf 12765570287955625000986) (lf 855775197792616456) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3449251) (lf 7453277330577507614758) (lf 3449251) (lf 3449251))) (node (node (lf 1297071879269629980) (lf 1080981565829988363) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 1646665) (lf 8043681241621995257920) (lf 1646665) (lf 1646665)) (node (lf 15504023779) (lf 7231799293808627335180) (lf 15504023779) (lf 15504023779)) (node (lf 3391803) (lf 111063426596938) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 999917876880851032) (lf 1106053)) (node (lf 125905692565667) (lf 136354475212807) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973286921) (lf 9150548936441364922432) (lf 5973286921) (lf 5973286921)) (node (lf 1062975421309026468) (lf 7453232280287582666764) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 95118293082253) (lf 3539325) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 1116978477548535836) (lf 1433647) (lf 1433647)) (node (lf 12396716465226540220432) (lf 1035953265466703948) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16175177901) (lf 891795194289324054) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013723795) (lf 900819990360948790) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 1008922876306948140) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976631495) (lf 111058526748704) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130775) (lf 792724797103849504) (lf 16712130775) (lf 16712130775))) (node (node (lf 120407194820755) (lf 1035937874518523976) (lf 120407194820755) (lf 120407194820755)) (node (lf 15235342531) (lf 9150666024534118629430) (lf 15235342531) (lf 15235342531)) (node (lf 6241869853) (lf 972878683709308936) (lf 6241869853) (lf 6241869853)) (node (lf 3326223) (lf 8191246172719034187814) (lf 3326223) (lf 3326223)))) (node (node (node (lf 872488965) (lf 3391829) (lf 1071975471321563224) (lf 872488965)) (node (lf 1035927981061849222) (lf 1117019160754192486) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 972891882211803272) (lf 1026930672914759752) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 135805189808295) (lf 999903580276899852) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647199) (lf 85771235573788) (lf 647199) (lf 647199)) (node (lf 16040583343) (lf 1026943870812586012) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 1035951073825439828) (lf 1728595) (lf 1728595)) (node (lf 7584211025) (lf 8191147084731138834454) (lf 7584211025) (lf 7584211025))) (node (node (lf 14295408787) (lf 1080963975456096310) (lf 14295408787) (lf 14295408787)) (node (lf 1515703) (lf 8855464070661142249516) (lf 1515703) (lf 1515703)) (node (lf 66526426865737) (lf 7305577260705321746440) (lf 66526426865737) (lf 66526426865737)) (node (lf 892989) (lf 107764890763296) (lf 892989) (lf 892989))) (node (node (lf 85837127663781805736280084) (lf 15033524300) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125908377215173) (lf 126450682921018) (lf 125908377215173) (lf 125908377215173)) (node (lf 6376054863) (lf 8191246156226359771144) (lf 6376054863) (lf 6376054863)) (node (lf 3326235) (lf 7969885246033140170794) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13221601413) (lf 3211615) (lf 8191327260602071187536) (lf 13221601413)) (node (lf 32438613270563) (lf 8043600157037493141532) (lf 32438613270563) (lf 32438613270563)) (node (lf 44535388872717) (lf 8412697192288196706376) (lf 44535388872717) (lf 44535388872717)) (node (lf 843849) (lf 909808493555613716) (lf 843849) (lf 843849))) (node (node (lf 1695919) (lf 1035913685531148316) (lf 1695919) (lf 1695919)) (node (lf 132504104607889) (lf 864785690750566444) (lf 132504104607889) (lf 132504104607889)) (node (lf 46734814781461) (lf 8855464093750886432854) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445818464107209818288) (lf 7674728322658879438870) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 84023517546408279781031942) (lf 900825487650652224) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094124061) (lf 900819986133090358) (lf 4094124061) (lf 4094124061)) (node (lf 136903762026697) (lf 101164196823048) (lf 136903762026697) (lf 136903762026697)) (node (lf 17248821441) (lf 882809991575666724) (lf 17248821441) (lf 17248821441))) (node (node (lf 6375596059) (lf 1080980466318344203) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768159698950) (lf 126458870415418) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 141302345490649) (lf 7231790286609372577804) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260715) (lf 7969885249331675054128) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1138699) (lf 3506547) (lf 1138699) (lf 1138699)) (node (lf 90673421184014633310388236) (lf 8486367050803601473564) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7449731143) (lf 1080980466318344268) (lf 7449731143) (lf 7449731143)) (node (lf 130857723248842) (lf 7969876226739257507860) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 11879456905) (lf 94567328743468) (lf 11879456905) (lf 11879456905)) (node (lf 12013838485) (lf 9150449846254446313516) (lf 12013838485) (lf 12013838485)) (node (lf 48934106587207) (lf 1117018066946818148) (lf 48934106587207) (lf 48934106587207)) (node (lf 1859795) (lf 7453277323980437848090) (lf 1859795) (lf 1859795))) (node (node (lf 14563844233) (lf 1080969471201902603) (lf 14563844233) (lf 14563844233)) (node (lf 141300197695665) (lf 1008923976489680950) (lf 141300197695665) (lf 141300197695665)) (node (lf 122610379350219) (lf 7674593206973476683784) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178761) (lf 891813892429758502) (lf 3178761) (lf 3178761))) (node (node (lf 1335331) (lf 123159933182042) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 9150485886046581620800) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892579) (lf 693631310576697356) (lf 1892579) (lf 1892579)) (node (lf 3522875) (lf 130854635896942) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155653) (lf 3473729) (lf 909835988728627270) (lf 155653)) (node (lf 11476967587) (lf 1117012562409111563) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964745) (lf 1035933474257207360) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876069) (lf 7305604284502109274124) (lf 1876069) (lf 1876069))) (node (node (lf 1155211) (lf 3449251) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 7896107269240841109532) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 1035945568885194828) (lf 16040730831) (lf 16040730831)) (node (lf 1941613) (lf 8191264177221939052564) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 981879286095626284) (lf 1543675923) (lf 1543675923)) (node (lf 11946721428) (lf 8486403088396713525292) (lf 11946721428) (lf 11946721428)) (node (lf 52232641470487) (lf 9150621013826612281444) (lf 52232641470487) (lf 52232641470487)) (node (lf 958565) (lf 936849887898239002) (lf 958565) (lf 958565))) (node (node (lf 118759605059732) (lf 109956263641099) (lf 118759605059732) (lf 118759605059732)) (node (lf 140750441873584) (lf 8412697182392592056374) (lf 140750441873584) (lf 140750441873584)) (node (lf 122610245066907) (lf 828759097586614280) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178765) (lf 1071957877524906022) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1138823) (lf 3440973) (lf 972885284402954308) (lf 1138823)) (node (lf 15369281669) (lf 1035953267949748324) (lf 15369281669) (lf 15369281669)) (node (lf 114912455614601) (lf 9150566950839874437184) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927719) (lf 104465953816588) (lf 7449927719) (lf 7449927719))) (node (node (lf 774704907479523466) (lf 3506559) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7449468971) (lf 9150539909450900865052) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353743) (lf 1117024657037197388) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584210991) (lf 828753600967917590) (lf 7584210991) (lf 7584210991))) (node (node (lf 1220629) (lf 963870385144250422) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 9150548925446248644652) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 5460866824533992112136) (lf 135804116066455) (lf 135804116066455)) (node (lf 1117028512710705334) (lf 909820588183601184) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 981871590588432522) (lf 1080973871060746312) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 46734412161093) (lf 1035933474257109050) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832853205) (lf 936853185225162760) (lf 14832853205) (lf 14832853205)) (node (lf 3326229) (lf 7969930279830390702118) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483134469) (lf 3178841) (lf 8191327254005001420868) (lf 2483134469)) (node (lf 319525) (lf 7084324429206577840156) (lf 319525) (lf 319525)) (node (lf 12175202411205714526218) (lf 1008922878185996360) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1108016365720617126) (lf 8781559983183671934988) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1302673) (lf 954848892238331932) (lf 1302673) (lf 1302673)) (node (lf 62126769446959) (lf 8855464061865049227292) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430150867) (lf 8855473099850629562452) (lf 14430150867) (lf 14430150867)) (node (lf 13577312605488510795824) (lf 909828289865531414) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1745045) (lf 5100748811) (lf 1745045) (lf 1745045)) (node (lf 1581241) (lf 900819985864540214) (lf 1581241) (lf 1581241)) (node (lf 136903762043093) (lf 855766401699463176) (lf 136903762043093) (lf 136903762043093)) (node (lf 1941725) (lf 909834881834975264) (lf 1941725) (lf 1941725))) (node (node (lf 121506572181645) (lf 136347495530507) (lf 121506572181645) (lf 121506572181645)) (node (lf 954873085387358340) (lf 1080980466318344250) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 123710025162911) (lf 8191291192222633558024) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211553) (lf 104465954111536) (lf 3211553) (lf 3211553)))) (node (node (node (lf 188423) (lf 3514795) (lf 188423) (lf 188423)) (node (lf 783720904639398026) (lf 981870486714007580) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 100344827939107644646129676) (lf 1080987069293920328) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 991333) (lf 7453277320681902964756) (lf 991333) (lf 991333))) (node (node (lf 3288473613) (lf 1116978478555529244) (lf 3288473613) (lf 3288473613)) (node (lf 1080969475564880016) (lf 1035922479140782124) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 102762974726248130400518164) (lf 1026943874973335642) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958515) (lf 101165404782618) (lf 958515) (lf 958515))) (node (node (lf 14429905047) (lf 954868679756480523) (lf 14429905047) (lf 14429905047)) (node (lf 106115691372703) (lf 8486403093894271664182) (lf 106115691372703) (lf 106115691372703)) (node (lf 16711950553) (lf 6493992579054663139336) (lf 16711950553) (lf 16711950553)) (node (lf 3227907) (lf 8191264186018032074788) (lf 3227907) (lf 3227907))) (node (node (lf 12819095703) (lf 123159664713814) (lf 12819095703) (lf 12819095703)) (node (lf 127008023044291) (lf 1117018059967332410) (lf 127008023044291) (lf 127008023044291)) (node (lf 1013431976714764496) (lf 8191020978444014092300) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3457325) (lf 8781560002974881234992) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548871) (lf 3227973) (lf 1071965575314260038) (lf 548871)) (node (lf 12013854883) (lf 125359359090788) (lf 12013854883) (lf 12013854883)) (node (lf 44535120437257) (lf 8486457142587358347328) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778560549) (lf 101164465258508) (lf 6778560549) (lf 6778560549))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 8486403079600620503068) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972615) (lf 1035947767908483148) (lf 14966972615) (lf 14966972615)) (node (lf 7315693645) (lf 855768601662275606) (lf 7315693645) (lf 7315693645))) (node (node (lf 1812127763) (lf 1026915282369413164) (lf 1812127763) (lf 1812127763)) (node (lf 1396180759362289686) (lf 963864884029259820) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 103367511432038939215151126) (lf 792710508083281932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147479) (lf 909831588668850202) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 963880277192015879) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 1080987068085960758) (lf 5033746499) (lf 5033746499)) (node (lf 999920078253867162) (lf 7674638242969750470664) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293453) (lf 1071961176059789350) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204363) (lf 3178833) (lf 999907981678854214) (lf 1204363)) (node (lf 3691372583) (lf 1117018060974129252) (lf 3691372583) (lf 3691372583)) (node (lf 119310502109321) (lf 8486529200181396406336) (lf 119310502109321) (lf 119310502109321)) (node (lf 61029808136231) (lf 936849886958714892) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385041) (lf 117656804573195) (lf 385041) (lf 385041)) (node (lf 12819243183) (lf 8855401011470265925660) (lf 12819243183) (lf 12819243183)) (node (lf 132506252353681) (lf 8855401042256591503444) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194287) (lf 7453250300183650320406) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182981046450943836164) (lf 123157517262902) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7010591510958326464662) (lf 8855419034664868462636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076770979996205891734) (lf 7305541231908302716936) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140754200477912) (lf 1071953475719790624) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 33537319477275) (lf 1117002668079775816) (lf 33537319477275) (lf 33537319477275)) (node (lf 55531042021381) (lf 963880277192015930) (lf 55531042021381) (lf 55531042021381)) (node (lf 14832803997) (lf 7453367386077380771848) (lf 14832803997) (lf 14832803997)) (node (lf 3277079) (lf 104465954062378) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 8191327255104513048646) (lf 4630814725)) (node (lf 3288637449) (lf 1008900885000323100) (lf 3288637449) (lf 3288637449)) (node (lf 14698504387) (lf 9150539933640156676168) (lf 14698504387) (lf 14698504387)) (node (lf 6913040457) (lf 8781325800401094754324) (lf 6913040457) (lf 6913040457))) (node (node (lf 1433739) (lf 981870490002604060) (lf 1433739) (lf 1433739)) (node (lf 4362477585) (lf 9150666010240467468316) (lf 4362477585) (lf 4362477585)) (node (lf 14698602707) (lf 8486484176279750525014) (lf 14698602707) (lf 14698602707)) (node (lf 141303419363505) (lf 882809990636142614) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14295408773) (lf 15033524282) (lf 14295408773) (lf 14295408773)) (node (lf 1414163272303001642) (lf 1035927976698921014) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 15101272279) (lf 7674521149379438624776) (lf 15101272279) (lf 15101272279)) (node (lf 25636552798) (lf 828753601907441700) (lf 25636552798) (lf 25636552798))) (node (node (lf 990878240020267148) (lf 981901273039798283) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026937276696404100) (lf 1035945568885194810) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1008928926708973726) (lf 666609712812425228) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3260711) (lf 909831590145245232) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1237127) (lf 3309935) (lf 1237127) (lf 1237127)) (node (lf 59926672416811) (lf 1116978477548388380) (lf 59926672416811) (lf 59926672416811)) (node (lf 5436465223) (lf 9150611991234194735176) (lf 5436465223) (lf 5436465223)) (node (lf 925769) (lf 936849887495585812) (lf 925769) (lf 925769))) (node (node (lf 5435957257) (lf 819749699509993516) (lf 5435957257) (lf 5435957257)) (node (lf 1499315) (lf 7822284272944942678060) (lf 1499315) (lf 1499315)) (node (lf 121510330671253) (lf 8855464095949909688410) (lf 121510330671253) (lf 121510330671253)) (node (lf 811091) (lf 972862187813208090) (lf 811091) (lf 811091))) (node (node (lf 10134659209) (lf 123158187737099) (lf 10134659209) (lf 10134659209)) (node (lf 105565935485086) (lf 1026920777310109750) (lf 105565935485086) (lf 105565935485086)) (node (lf 52232909905947) (lf 7969732104954111623176) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293443) (lf 828759099599880230) (lf 3293443) (lf 3293443))) (node (node (lf 35736342732817) (lf 1035945568885194763) (lf 35736342732817) (lf 35736342732817)) (node (lf 8486466154191170060422) (lf 900825483691229248) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1153045214430691536) (lf 6272568601973985820684) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3424567) (lf 8781623053369664536624) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286739) (lf 3227975) (lf 972891881070067792) (lf 286739)) (node (lf 1351717) (lf 131956428824688) (lf 1351717) (lf 1351717)) (node (lf 5973352521) (lf 8412679173491640680512) (lf 5973352521) (lf 5973352521)) (node (lf 129757741859012) (lf 972854491231813644) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 81000834017446539126980612) (lf 3441021) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693907596) (lf 123155771916316) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62127843418185) (lf 126458870415436) (lf 62127843418185) (lf 62127843418185)) (node (lf 1941733) (lf 792716001010778134) (lf 1941733) (lf 1941733))) (node (node (lf 12013707411) (lf 100059450884107) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 1035922479140929580) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610110881943) (lf 909809595953266710) (lf 122610110881943) (lf 122610110881943)) (node (lf 974903) (lf 8191264180520473935898) (lf 974903) (lf 974903))) (node (node (lf 85232590831888008332066826) (lf 123158724673543) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235326147) (lf 9150611981338590085174) (lf 15235326147) (lf 15235326147)) (node (lf 1810525) (lf 891813890416492552) (lf 1810525) (lf 1810525)) (node (lf 3244303) (lf 7453376409769309945894) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3293521) (lf 972891881472720976) (lf 1597587)) (node (lf 127005875364007) (lf 1080990363735162982) (lf 127005875364007) (lf 127005875364007)) (node (lf 936859236700815496) (lf 9150620994035402981440) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 135805726941383) (lf 891817189219811340) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 385035) (lf 819740897712504843) (lf 385035) (lf 385035)) (node (lf 16040452267) (lf 8486484144393913319452) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069898670224) (lf 8486484175180238897236) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16040911023) (lf 7305703369191469744150) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295408787) (lf 1035927979182309430) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651826838) (lf 1080987067414872108) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 6124985639985762959368) (lf 48934106603593) (lf 48934106603593)) (node (lf 140754200232120) (lf 111063023042592) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 33537319477261) (lf 119852807847947) (lf 33537319477261) (lf 33537319477261)) (node (lf 117111478853827) (lf 1080973869248479290) (lf 117111478853827) (lf 117111478853827)) (node (lf 6376087639) (lf 7453376393276635529224) (lf 6376087639) (lf 6376087639)) (node (lf 3195163) (lf 972881984525893674) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221568645) (lf 3490139) (lf 8781587038866296668234) (lf 13221568645)) (node (lf 1333091880531165192) (lf 9150359765465805717532) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 44535388921869) (lf 8855401035659521736776) (lf 44535388921869) (lf 44535388921869)) (node (lf 925799) (lf 7969687075554907602964) (lf 925799) (lf 925799))) (node (node (lf 1695879) (lf 1026906486276390940) (lf 1695879) (lf 1695879)) (node (lf 132504104607919) (lf 1008906383632285740) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698569875) (lf 1080987070233444438) (lf 14698569875) (lf 14698569875)) (node (lf 1153054011731837136) (lf 972881983183716374) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10256777031044682629126) (lf 131948912001035) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1414162721943142426) (lf 8043645207327418089526) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123709622493385) (lf 7305604282303086018568) (lf 123709622493385) (lf 123709622493385)) (node (lf 17249018049) (lf 7453277329477995986980) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214846487) (lf 1026937269984591883) (lf 2214846487) (lf 2214846487)) (node (lf 98531217785703672605851654) (lf 1035947767908483130) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025212121) (lf 6493920523659648335884) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162411) (lf 7969876242132420296752) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740205138888510980100) (lf 3359091) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055082509) (lf 8043645193033766928412) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 981901273039798348) (lf 6375989323) (lf 6375989323)) (node (lf 16040878251) (lf 936853186030469140) (lf 16040878251) (lf 16040878251))) (node (node (lf 9731940489) (lf 900814492534374444) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 8412580083304722071596) (lf 12282388627) (lf 12282388627)) (node (lf 990909030104334484) (lf 9150666044325327929434) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023651) (lf 828755800259641370) (lf 2023651) (lf 2023651))) (node (node (lf 14563860617) (lf 1035933474257109003) (lf 14563860617) (lf 14563860617)) (node (lf 175926223011888) (lf 8412670160794827784246) (lf 175926223011888) (lf 175926223011888)) (node (lf 12765570287955624935450) (lf 7231871349203642138632) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3514795) (lf 7969786164642314584102) (lf 3514795) (lf 3514795))) (node (node (lf 10625612834976808796176) (lf 1117010364392734806) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 44535120453701) (lf 1008916280579260480) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876195) (lf 7453160222693544607756) (lf 1876195) (lf 1876195)) (node (lf 3440955) (lf 114361961480272) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138821) (lf 3162443) (lf 1071975470918910040) (lf 1138821)) (node (lf 15369281699) (lf 136354475335800) (lf 15369281699) (lf 15369281699)) (node (lf 114912455614661) (lf 1008926176184057920) (lf 114912455614661) (lf 114912455614661)) (node (lf 129757741613220) (lf 7453250294686092181516) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 95118293049477) (lf 3359103) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719403) (lf 8043735265026314502172) (lf 3288719403) (lf 3288719403)) (node (lf 12396716465226540187664) (lf 1080989262411497548) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 15906676909) (lf 909809593067241494) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161207443) (lf 100060658843659) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 9150539918246993887276) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 101166210785318) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130743) (lf 101166210138144) (lf 16712130743) (lf 16712130743))) (node (node (lf 711654513434574986) (lf 1035937872303685643) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14161633475) (lf 900825483422728250) (lf 14161633475) (lf 14161633475)) (node (lf 6241820749) (lf 999900281473581064) (lf 6241820749) (lf 6241820749)) (node (lf 3178773) (lf 7674755353052736733222) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409359877) (lf 3424597) (lf 7674737355146901635140) (lf 1409359877)) (node (lf 1035927981531652230) (lf 1117024658043895920) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1663051) (lf 1035937872303718472) (lf 1663051) (lf 1663051)) (node (lf 1108016365720846534) (lf 7305793435686459179020) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 647215) (lf 864776894657298443) (lf 647215) (lf 647215)) (node (lf 8781505959783715651750) (lf 1035951070067343388) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167571) (lf 1080987070099226708) (lf 5839167571) (lf 5839167571)) (node (lf 7584210993) (lf 8781442895090918227990) (lf 7584210993) (lf 7584210993))) (node (node (lf 1286293) (lf 1116992772206690358) (lf 1286293) (lf 1286293)) (node (lf 16711622839) (lf 9150611975841031946284) (lf 16711622839) (lf 16711622839)) (node (lf 1549287205854937160) (lf 7453151213295266594824) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 761917) (lf 108864402407456) (lf 761917) (lf 761917))) (node (node (lf 85837127663781805736280076) (lf 125353386082380) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117111478853765) (lf 131948912148538) (lf 117111478853765) (lf 117111478853765)) (node (lf 12913148743045081579550) (lf 7674755336560062316552) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3375389) (lf 7674755355251759988778) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074183301) (lf 3244383) (lf 8781650092559614853200) (lf 11074183301)) (node (lf 10994466657705893576714) (lf 8412535038512355262492) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 51132727140365) (lf 8486484168583169130568) (lf 51132727140365) (lf 51132727140365)) (node (lf 8121098341) (lf 828753600833699860) (lf 8121098341) (lf 8121098341))) (node (node (lf 7600842271574581133446) (lf 1080949681536499740) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 864788446912544912) (lf 900814488306401324) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48933972254741) (lf 9150611998930776129622) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153054011731607728) (lf 7453376400973216923670) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10671546515) (lf 900825483422728203) (lf 10671546515) (lf 10671546515)) (node (lf 4362575917) (lf 7822320307239519846454) (lf 4362575917) (lf 4362575917)) (node (lf 14564368585) (lf 891787497707929608) (lf 14564368585) (lf 14564368585)) (node (lf 1157561459784024256) (lf 909831589339938852) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 6375596055) (lf 1117009264881107028) (lf 6375596055) (lf 6375596055)) (node (lf 127007083520195) (lf 131956428636218) (lf 127007083520195) (lf 127007083520195)) (node (lf 141302345490641) (lf 7305577262904345001996) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309867) (lf 8781541988576371720240) (lf 3309867) (lf 3309867)))) (node (node (node (lf 106507) (lf 3252619) (lf 106507) (lf 106507)) (node (lf 90673421238059478307651596) (lf 8855301932278463594524) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449862223) (lf 1117009263874179148) (lf 7449862223) (lf 7449862223)) (node (lf 130857723248810) (lf 7674737328758622568468) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 14026940553) (lf 954857684640038923) (lf 14026940553) (lf 14026940553)) (node (lf 12416491669) (lf 900814488574951468) (lf 12416491669) (lf 12416491669)) (node (lf 52232775721031) (lf 1080990369439416422) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859763) (lf 7969786158045244817434) (lf 1859763) (lf 1859763))) (node (node (lf 14564139157) (lf 1116998269764829248) (lf 14564139157) (lf 14564139157)) (node (lf 106115624272048) (lf 8412679167994082541622) (lf 106115624272048) (lf 106115624272048)) (node (lf 122610379350171) (lf 7969741112153366380552) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211529) (lf 909828290939273254) (lf 3211529) (lf 3211529))) (node (node (lf 2885984291) (lf 1026940568519524363) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852103) (lf 954868679756578880) (lf 48933703852103) (lf 48933703852103)) (node (lf 15504007363) (lf 6125012663782550487052) (lf 15504007363) (lf 15504007363)) (node (lf 3350935) (lf 891820490707484740) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3522881) (lf 936857586492899398) (lf 286725)) (node (lf 12013838499) (lf 1117012563684425818) (lf 12013838499) (lf 12013838499)) (node (lf 4899528713) (lf 1116998268757835840) (lf 4899528713) (lf 4899528713)) (node (lf 7315693667) (lf 7453178237092054122508) (lf 7315693667) (lf 7315693667))) (node (node (lf 1269899) (lf 3506553) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 8043681221830785957916) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 1117010363385823308) (lf 13893198023) (lf 13893198023)) (node (lf 7584194661) (lf 8781559987581718446100) (lf 7584194661) (lf 7584194661))) (node (node (lf 1812111379) (lf 123156845395979) (lf 1812111379) (lf 1812111379)) (node (lf 12349374612) (lf 8855337969871575646252) (lf 12349374612) (lf 12349374612)) (node (lf 47834326425623) (lf 9150666049822886068324) (lf 47834326425623) (lf 47834326425623)) (node (lf 958549) (lf 972878684917268506) (lf 958549) (lf 958549))) (node (node (lf 972878684649324680) (lf 109960491532360) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1597507) (lf 8855419040162426601526) (lf 1597507) (lf 1597507)) (node (lf 122610245001371) (lf 855780695350837256) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 891817190964641830) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204359) (lf 3457357) (lf 909835989131280454) (lf 1204359)) (node (lf 1026915284114751620) (lf 1080989262411497479) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502125705) (lf 1026943873228505152) (lf 119310502125705) (lf 119310502125705)) (node (lf 6912794663) (lf 882806691430170636) (lf 6912794663) (lf 6912794663))) (node (node (lf 774704907278172292) (lf 3539327) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7449468967) (lf 1008923974744850460) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353737) (lf 1008923978502946900) (lf 132506252353737) (lf 132506252353737)) (node (lf 13503521126143398363182) (lf 855775198732140566) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 46731190509587) (lf 981884783653765174) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802505322663) (lf 1008926174841880620) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571270) (lf 5682227753418909384712) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 104465416192032) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 1117002666804314119) (lf 1286173) (lf 1286173)) (node (lf 55530505183301) (lf 1116998268757737530) (lf 55530505183301) (lf 55530505183301)) (node (lf 14832853149) (lf 972881982244192264) (lf 14832853149) (lf 14832853149)) (node (lf 3162391) (lf 8191327237512327004198) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630618117) (lf 3227993) (lf 7674755370644922777670) (lf 4630618117)) (node (lf 3288653833) (lf 7379472334386467536924) (lf 3288653833) (lf 3288653833)) (node (lf 12175256455500754599946) (lf 8412670170690432434248) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9076870067985174806694) (lf 6493929535256949604372) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433745) (lf 963856091224653852) (lf 1433745) (lf 1433745)) (node (lf 4362477613) (lf 9150611967044938924060) (lf 4362477613) (lf 4362477613)) (node (lf 14698586323) (lf 9150621005030519259220) (lf 14698586323) (lf 14698586323)) (node (lf 132507192107217) (lf 936849887629803542) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10537312389) (lf 9328754746) (lf 10537312389) (lf 10537312389)) (node (lf 16711688377) (lf 981884780365168694) (lf 16711688377) (lf 16711688377)) (node (lf 14564384981) (lf 7231799291609604079624) (lf 14564384981) (lf 14564384981)) (node (lf 17181802716) (lf 936859778536783904) (lf 17181802716) (lf 17181802716))) (node (node (lf 86321998758028) (lf 136348770959436) (lf 86321998758028) (lf 86321998758028)) (node (lf 1026930679425286276) (lf 1117009263874179130) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 122610245099679) (lf 8191327221019652587528) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244321) (lf 909828291610361904) (lf 3244321) (lf 3244321)))) (node (node (node (lf 319495) (lf 3424613) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 123155771768860) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114897932) (lf 1117015866312949832) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 827465) (lf 104465953882132) (lf 827465) (lf 827465))) (node (node (lf 5435957261) (lf 1116978477548142603) (lf 5435957261) (lf 5435957261)) (node (lf 1080969475564863632) (lf 1116987273641410604) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 117112149942421) (lf 1080987070501879898) (lf 117112149942421) (lf 117112149942421)) (node (lf 974947) (lf 104463939665946) (lf 974947) (lf 974947))) (node (node (lf 118209782145171) (lf 963875882433953856) (lf 118209782145171) (lf 118209782145171)) (node (lf 864796144030826654) (lf 8855337975369133785142) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16711885001) (lf 828752500516749320) (lf 16711885001) (lf 16711885001)) (node (lf 3252619) (lf 7969930278730879074340) (lf 3252619) (lf 3252619))) (node (node (lf 14966579351) (lf 123159664312331) (lf 14966579351) (lf 14966579351)) (node (lf 127008023109831) (lf 1080990361923141690) (lf 127008023109831) (lf 127008023109831)) (node (lf 1153045214564942040) (lf 8781316788803793485836) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522861) (lf 7969930285327948841008) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 155659) (lf 3342661) (lf 936859785516154954) (lf 155659)) (node (lf 15235080355) (lf 126458870685798) (lf 15235080355) (lf 15235080355)) (node (lf 5973286981) (lf 8855392024062220468288) (lf 5973286981) (lf 5973286981)) (node (lf 107598678076771388835266596) (lf 104463000141836) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 42334217805837) (lf 3375485) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739076749) (lf 8855337961075482624028) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714439) (lf 1080983764853276748) (lf 16040714439) (lf 16040714439)) (node (lf 7315693613) (lf 7453178242589612261398) (lf 7315693613) (lf 7315693613))) (node (node (lf 5570224147) (lf 1035922479140667403) (lf 5570224147) (lf 5570224147)) (node (lf 11437512780695877238806) (lf 981879282807177260) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311441748167) (lf 101164465954828) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147447) (lf 936853186433122330) (lf 8121147447) (lf 8121147447))) (node (node (lf 32437539397651) (lf 963880280480464968) (lf 32437539397651) (lf 32437539397651)) (node (lf 13356277955) (lf 1117015865104990262) (lf 13356277955) (lf 13356277955)) (node (lf 999920078253801626) (lf 7969786148149640167432) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326221) (lf 7453367402570055188518) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335435) (lf 3211601) (lf 1071965575716913222) (lf 1335435)) (node (lf 6912663591) (lf 1117018059967332363) (lf 6912663591) (lf 6912663591)) (node (lf 119311039013001) (lf 8855464081656258527296) (lf 119311039013001) (lf 119311039013001)) (node (lf 131407143526599) (lf 972878683977744396) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647185) (lf 126452897726475) (lf 647185) (lf 647185)) (node (lf 16040468655) (lf 9150548916650155622428) (lf 16040468655) (lf 16040468655)) (node (lf 1080987069898670280) (lf 9150548947436481200212) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192058063) (lf 8781415873493153955862) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1243039678052057092) (lf 1026920777309929483) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9076653869361651925158) (lf 9150566939844758159404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061472918) (lf 7453115184498247565320) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140754200477880) (lf 12752191520) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 51129505521691) (lf 116557292929100) (lf 51129505521691) (lf 51129505521691)) (node (lf 97926090784102505085681668) (lf 123158724673594) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1008927827197329564) (lf 7674728314962298044424) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3293463) (lf 909828291207708714) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 8781623065464292442182) (lf 9463472261)) (node (lf 401445) (lf 8412490002516081475612) (lf 401445) (lf 401445)) (node (lf 981897982089117834) (lf 1008923977697640520) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 843877) (lf 828747003763834900) (lf 843877) (lf 843877))) (node (node (lf 1695883) (lf 123155771523083) (lf 1695883) (lf 1695883)) (node (lf 7583834161) (lf 7379517379178834346028) (lf 7583834161) (lf 7583834161)) (node (lf 14430134467) (lf 9150566962934502342742) (lf 14430134467) (lf 14430134467)) (node (lf 132507191877809) (lf 891817189890899990) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1237015) (lf 125351036928011) (lf 1237015) (lf 1237015)) (node (lf 1414163272303001626) (lf 1116992771199549494) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 136903762043081) (lf 7969669054559328321544) (lf 136903762043081) (lf 136903762043081)) (node (lf 25636487262) (lf 7453232293481722200100) (lf 25636487262) (lf 25636487262))) (node (node (lf 120956816359564) (lf 123159530496084) (lf 120956816359564) (lf 120956816359564)) (node (lf 1630279) (lf 1080981565829988410) (lf 1630279) (lf 1630279)) (node (lf 1008928926708908190) (lf 6051198665889813790732) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309863) (lf 936853187909517360) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1368199) (lf 3342703) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 7379562406379015110684) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 8855473093253559795784) (lf 6376005711) (lf 6376005711)) (node (lf 991305) (lf 972878684514615316) (lf 991305) (lf 991305))) (node (node (lf 3288604689) (lf 94561892663307) (lf 3288604689) (lf 3288604689)) (node (lf 1466531) (lf 7896071249239915102252) (lf 1466531) (lf 1466531)) (node (lf 990910679573217476) (lf 9150612001129799385178) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 811059) (lf 7453223280784909303834) (lf 811059) (lf 811059))) (node (node (lf 12416376981) (lf 1026926277217255488) (lf 12416376981) (lf 12416376981)) (node (lf 864796144030826654) (lf 1116992771199696950) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 52232909840411) (lf 6494001586253917896712) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 855780697364103206) (lf 3318163) (lf 3318163))) (node (node (lf 10625612834976808796176) (lf 1035945571368353878) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8486466157489772093574) (lf 7822320312737077985344) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859683) (lf 6493929530858903093260) (lf 1859683) (lf 1859683)) (node (lf 3522871) (lf 107764891713604) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548883) (lf 3260743) (lf 999913478834339920) (lf 548883)) (node (lf 6778363941) (lf 131956428636171) (lf 6778363941) (lf 6778363941)) (node (lf 48933703852041) (lf 8486466149786613104704) (lf 48933703852041) (lf 48933703852041)) (node (lf 129757741858980) (lf 855774098549407756) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 81000834017453136196747268) (lf 3473789) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1062944631225090188) (lf 1026906483658948636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396576851988690042896) (lf 131956428636236) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1941677) (lf 104463671230486) (lf 1941677) (lf 1941677))) (node (node (lf 14161191059) (lf 864791188308672523) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091735) (lf 1080958476085723180) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415303) (lf 765696606900404250) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798679) (lf 8781559990880253329434) (lf 7986798679) (lf 7986798679))) (node (node (lf 120407194837147) (lf 123158725189704) (lf 120407194837147) (lf 120407194837147)) (node (lf 13624729795) (lf 8855473083357955145782) (lf 13624729795) (lf 13624729795)) (node (lf 6241869909) (lf 909828288926007304) (lf 6241869909) (lf 6241869909)) (node (lf 3260687) (lf 7674737338654227218470) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597603) (lf 3342673) (lf 1071971073275052112) (lf 1597603)) (node (lf 819750800901554310) (lf 1117019160485757030) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 972888033719779464) (lf 9150666030031676768320) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 135805726941351) (lf 909831587729326092) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385031) (lf 819740903416971292) (lf 385031) (lf 385031)) (node (lf 12819226791) (lf 8855419025868775440412) (lf 12819226791) (lf 12819226791)) (node (lf 8855446076609906933904) (lf 9150566961834990714964) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1080995317645164718) (lf 7453277321781414592534) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10537312403) (lf 1080963975187660854) (lf 10537312403) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 1117015864433901612) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882133) (lf 828743704423596040) (lf 66526426882133) (lf 66526426882133)) (node (lf 958573) (lf 114361557975072) (lf 958573) (lf 958573))) (node (node (lf 51129505521677) (lf 15033491532) (lf 51129505521677) (lf 51129505521677)) (node (lf 125907571876035) (lf 1117002666804314170) (lf 125907571876035) (lf 125907571876035)) (node (lf 6376087631) (lf 7674737322161552801800) (lf 6376087631) (lf 6376087631)) (node (lf 3244315) (lf 7453367404769078444074) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000375941) (lf 3539291) (lf 8781623067663315697738) (lf 10000375941)) (node (lf 1400875) (lf 819740897981153308) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 9150548940839411433544) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121016393) (lf 101165002129428) (lf 8121016393) (lf 8121016393))) (node (node (lf 1433759) (lf 1035913685262712860) (lf 1433759) (lf 1433759)) (node (lf 132504104607917) (lf 8412535047308448284716) (lf 132504104607917) (lf 132504104607917)) (node (lf 8043744303020015894674) (lf 1117015867252473942) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153054011731837104) (lf 999903580947988502) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10256777044238822162438) (lf 136347495383051) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362575931) (lf 8412580088802280210486) (lf 4362575931) (lf 4362575931)) (node (lf 136904298930389) (lf 7453178234893030866952) (lf 136904298930389) (lf 136904298930389)) (node (lf 17248952545) (lf 104465954013220) (lf 17248952545) (lf 17248952545))) (node (node (lf 6375612447) (lf 1035944469373550603) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821732469624815622) (lf 1117012562409111610) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025212113) (lf 828743704692031500) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195179) (lf 7453376415266868084784) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13490069641) (lf 3391859) (lf 13490069641) (lf 13490069641)) (node (lf 90671650296583557193433100) (lf 1008911880116764700) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7449731147) (lf 123159530078284) (lf 7449731147) (lf 7449731147)) (node (lf 16040681643) (lf 972881983049498644) (lf 16040681643) (lf 16040681643))) (node (node (lf 11879456909) (lf 900814488306286603) (lf 11879456909) (lf 11879456909)) (node (lf 12416606373) (lf 8486367059599694495788) (lf 12416606373) (lf 12416606373)) (node (lf 990910679573102740) (lf 1035953273654001764) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2023635) (lf 855777398023864346) (lf 2023635) (lf 2023635))) (node (node (lf 14564139159) (lf 1035933476740448320) (lf 14564139159) (lf 14564139159)) (node (lf 175926223011872) (lf 8855392018564662329398) (lf 175926223011872) (lf 175926223011872)) (node (lf 12765561280206010400794) (lf 7305658325498614562824) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3547567) (lf 104465954029606) (lf 3547567) (lf 3547567))) (node (node (lf 1297071879269629968) (lf 1117010363385823243) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 48933166964805) (lf 8412616123096857378880) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369789635) (lf 8191029985643268849676) (lf 15369789635) (lf 15369789635)) (node (lf 3473723) (lf 118760007991384) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 1071978769453793374) (lf 1204357)) (node (lf 11611185285) (lf 136354475212811) (lf 11611185285) (lf 11611185285)) (node (lf 119310502125765) (lf 8412697187890150195264) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892455) (lf 828759097855049740) (lf 1892455) (lf 1892455))) (node (node (lf 6346382602072256233604) (lf 3383707) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 1008922875233206300) (lf 3288719399) (lf 3288719399)) (node (lf 12396716465226405969936) (lf 1117018059967332428) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1957999) (lf 1071939182068498454) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 100064886882358) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841255) (lf 1008923975818592300) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804653068487) (lf 101166881873968) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781975) (lf 891803990382395424) (lf 16577781975) (lf 16577781975))) (node (node (lf 8043492070650799079562) (lf 1035937874786959432) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235375299) (lf 981890277923356730) (lf 15235375299) (lf 15235375299)) (node (lf 6241820701) (lf 882809989696618504) (lf 6241820701) (lf 6241820701)) (node (lf 3195157) (lf 7969903258232626429990) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483101701) (lf 3473749) (lf 7969885260326791331908) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 1117024657037197323) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033081294923) (lf 1080973869248512072) (lf 50033081294923) (lf 50033081294923)) (node (lf 1108016365720846502) (lf 7453376395475658784780) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 81605370723245044590002182) (lf 864776899690758172) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 1080987066341130268) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 1117015867118256212) (lf 6107603027) (lf 6107603027)) (node (lf 62129856716849) (lf 104465953898518) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14295474325) (lf 1116992772475125814) (lf 14295474325) (lf 14295474325)) (node (lf 12953526455) (lf 8855473077860397006892) (lf 12953526455) (lf 12953526455)) (node (lf 1549304248486510664) (lf 7674512142180183867400) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 1711431637323710524) (lf 111063425695776) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 85837127663780156267462668) (lf 126450682920971) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125907571875973) (lf 136347495530554) (lf 125907571875973) (lf 125907571875973)) (node (lf 123710025195735) (lf 8191264170624869285896) (lf 123710025195735) (lf 123710025195735)) (node (lf 3490077) (lf 7969903260431649685546) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221666949) (lf 3277151) (lf 13221666949) (lf 13221666949)) (node (lf 11745468587) (lf 9150404801462079504412) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162573) (lf 9150566955237920948296) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584129097) (lf 7453232284685629177876) (lf 7584129097) (lf 7584129097))) (node (node (lf 1187857) (lf 1080949679992307723) (lf 1187857) (lf 1187857)) (node (lf 1080969475564880044) (lf 981879282807029804) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 102762974726248130400632900) (lf 8855473100950141190230) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153054011597390000) (lf 8191246163922941165590) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 12282159251) (lf 105562176585792) (lf 12282159251) (lf 12282159251)) (node (lf 4362575901) (lf 7896107283534492270646) (lf 4362575901) (lf 4362575901)) (node (lf 16711885013) (lf 909801896485847048) (lf 16711885013) (lf 16711885013)) (node (lf 3162371) (lf 7969876235535350530084) (lf 3162371) (lf 3162371))) (node (node (lf 10671579287) (lf 1117009263874179083) (lf 10671579287) (lf 10671579287)) (node (lf 118211393167559) (lf 136354475212858) (lf 118211393167559) (lf 118211393167559)) (node (lf 123709890961617) (lf 7453151215494289850380) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326251) (lf 7674755358550294872112) (lf 3326251) (lf 3326251)))) (node (node (node (lf 221195) (lf 3375481) (lf 221195) (lf 221195)) (node (lf 90673421238057828838834188) (lf 9150449837458353291292) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027448523) (lf 981902372551442508) (lf 14027448523) (lf 14027448523)) (node (lf 130857723052202) (lf 7969885233938512265236) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 14027202705) (lf 954857688331354156) (lf 14027202705) (lf 14027202705)) (node (lf 12349489316) (lf 7896107278036934131756) (lf 12349489316) (lf 12349489316)) (node (lf 52232775720983) (lf 1117019166458445926) (lf 52232775720983) (lf 52232775720983)) (node (lf 1728691) (lf 104465953931290) (lf 1728691) (lf 1728691))) (node (node (lf 14564139145) (lf 1116998268757737483) (lf 14564139145) (lf 14564139145)) (node (lf 1153027620231119024) (lf 8486466144289054965814) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 121510733439179) (lf 855777396815904776) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227913) (lf 936849888703545382) (lf 3227913) (lf 3227913))) (node (node (lf 2886000675) (lf 1035947767908483083) (lf 2886000675) (lf 2886000675)) (node (lf 5436416071) (lf 963875879145537600) (lf 5436416071) (lf 5436416071)) (node (lf 15504007331) (lf 6272586616372495335436) (lf 15504007331) (lf 15504007331)) (node (lf 3375425) (lf 936856486981271620) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 972886383511928902) (lf 548869)) (node (lf 15235063971) (lf 125359359058020) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852101) (lf 1008922877649125440) (lf 48933703852101) (lf 48933703852101)) (node (lf 6778806341) (lf 7674539165976971395084) (lf 6778806341) (lf 6778806341))) (node (node (lf 1400971) (lf 3539321) (lf 1400971) (lf 1400971)) (node (lf 97318390243469) (lf 1008916278163341340) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 123159932780620) (lf 14966972619) (lf 14966972619)) (node (lf 7584194637) (lf 7969930269934786052116) (lf 7584194637) (lf 7584194637))) (node (node (lf 3422724115) (lf 123156846174252) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 9150485875051465343020) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 9150666050922397696102) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023543) (lf 999900282681540634) (lf 2023543) (lf 2023543))) (node (node (lf 118759605059720) (lf 954873081225707592) (lf 118759605059720) (lf 118759605059720)) (node (lf 4765294659) (lf 1026943872557416502) (lf 4765294659) (lf 4765294659)) (node (lf 120410684874907) (lf 7231916385199915925512) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244301) (lf 909831589474156582) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335431) (lf 3490125) (lf 936857586895552582) (lf 1335431)) (node (lf 1368103) (lf 1080989262411497483) (lf 1368103) (lf 1368103)) (node (lf 119311039013061) (lf 1035951072483262528) (lf 119311039013061) (lf 119311039013061)) (node (lf 61029808365639) (lf 891813890684928012) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 139275) (lf 85771235328007) (lf 139275) (lf 139275)) (node (lf 11879702699) (lf 8412679153700431380508) (lf 11879702699) (lf 11879702699)) (node (lf 123709085524113) (lf 8412679184486756958292) (lf 123709085524113) (lf 123709085524113)) (node (lf 16175194343) (lf 7453232285785140805654) (lf 16175194343) (lf 16175194343))) (node (node (lf 46731190509573) (lf 123157517230134) (lf 46731190509573) (lf 46731190509573)) (node (lf 135802505322647) (lf 8412697176895033917484) (lf 135802505322647) (lf 135802505322647)) (node (lf 8191327264458147414166) (lf 828739306377019400) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1693419988264583256) (lf 909823886718533664) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 18143888236565) (lf 1117002667811340360) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042054213) (lf 109956263641146) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101305045) (lf 999903580008464392) (lf 15101305045) (lf 15101305045)) (node (lf 3211543) (lf 8781623047872106397734) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483200005) (lf 3277145) (lf 8781560015069509140550) (lf 2483200005)) (node (lf 401447) (lf 774704902915325980) (lf 401447) (lf 401447)) (node (lf 13893198019) (lf 8486457146985404858440) (lf 13893198019) (lf 13893198019)) (node (lf 7584145509) (lf 855766402504769556) (lf 7584145509) (lf 7584145509))) (node (node (lf 1695889) (lf 963856087935844363) (lf 1695889) (lf 1695889)) (node (lf 7583703085) (lf 8855473069064303984668) (lf 7583703085) (lf 7583703085)) (node (lf 14295916739) (lf 9150666041026793046100) (lf 14295916739) (lf 14295916739)) (node (lf 132507192107185) (lf 999900282413105174) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117108525670533) (lf 116553870163979) (lf 117108525670533) (lf 117108525670533)) (node (lf 2039993) (lf 123157516599350) (lf 2039993) (lf 2039993)) (node (lf 123709622509769) (lf 7305586267904576503816) (lf 123709622509769) (lf 123709622509769)) (node (lf 210014640652382) (lf 1071971067906097184) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 120956816408724) (lf 963886877550231636) (lf 120956816408724) (lf 120956816408724)) (node (lf 8412670170696942895236) (lf 123159664312378) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1008928926708973774) (lf 5534689831825006821388) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3277089) (lf 936849889374634032) (lf 3277089) (lf 3277089)))) (node (node (node (lf 581639) (lf 3457381) (lf 581639) (lf 581639)) (node (lf 26941055131685) (lf 1026906483658801180) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 8486529204579442917448) (lf 1695823) (lf 1695823)) (node (lf 8121098313) (lf 891813891221798932) (lf 8121098313) (lf 8121098313))) (node (node (lf 2214731785) (lf 1116978478823964700) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 7379562415175108132908) (lf 1466419) (lf 1466419)) (node (lf 121510599237829) (lf 1117015867520909402) (lf 121510599237829) (lf 121510599237829)) (node (lf 974931) (lf 891797393312579610) (lf 974931) (lf 974931))) (node (node (lf 118209782210711) (lf 963875879145439243) (lf 118209782210711) (lf 118209782210711)) (node (lf 105565935550638) (lf 9150485880549023481910) (lf 105565935550638) (lf 105565935550638)) (node (lf 9150593986187843240136) (lf 855774098280972296) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3260675) (lf 828755801064947750) (lf 3260675) (lf 3260675))) (node (node (lf 14966841503) (lf 123159664746582) (lf 14966841503) (lf 14966841503)) (node (lf 7896134315035445444742) (lf 1117019159478976570) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1153045214564942032) (lf 5682272791614206427148) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3359031) (lf 8191291214212866113584) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 286731) (lf 3162439) (lf 972888582535184458) (lf 286731)) (node (lf 12013887651) (lf 126458870415371) (lf 12013887651) (lf 12013887651)) (node (lf 48933166948361) (lf 9150539929242110165056) (lf 48933166948361) (lf 48933166948361)) (node (lf 125909316706469) (lf 891789696731185164) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 80999653353768227677749252) (lf 3391869) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 792728653582860428) (lf 9150485866255372320796) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040845519) (lf 1117012562409111628) (lf 16040845519) (lf 16040845519)) (node (lf 7315497005) (lf 8781343815899115896854) (lf 7315497005) (lf 7315497005))) (node (node (lf 10134659219) (lf 1116987273641295883) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091763) (lf 123156845658156) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610110881991) (lf 104463000838156) (lf 122610110881991) (lf 122610110881991)) (node (lf 974951) (lf 972881983452151834) (lf 974951) (lf 974951))) (node (node (lf 50031738724379) (lf 963880280748900424) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624713411) (lf 8486529194683838267446) (lf 13624713411) (lf 13624713411)) (node (lf 990912328639266970) (lf 104465953783816) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162383) (lf 7969876236634862157862) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597579) (lf 3244369) (lf 936859785918808138) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 1117018061242564708) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 972891882211819716) (lf 9150611986836148224064) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 131407143526567) (lf 999900281742016524) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 90119) (lf 774704900767711243) (lf 90119) (lf 90119)) (node (lf 11745452199) (lf 1008926173768138780) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322158224) (lf 1008926177526235220) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 132507192058031) (lf 855780696290361366) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1243039678521843716) (lf 1026920779927552054) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 9076653869361651925142) (lf 1026943871886327852) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 7674476113383164837896) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315055288) (lf 107764488110112) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 15944730714125) (lf 116553870311435) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681079912863791333380) (lf 1026930672914726970) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826911) (lf 7969876220142187741192) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 909831589742592042) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10000343173) (lf 3440987) (lf 7969930299621600002122) (lf 10000343173)) (node (lf 303113) (lf 8486276978811053899804) (lf 303113) (lf 303113)) (node (lf 44535388921925) (lf 8412679177889687191624) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121098343) (lf 855768601528057876) (lf 8121098343) (lf 8121098343))) (node (node (lf 1302663) (lf 123155772432412) (lf 1302663) (lf 1302663)) (node (lf 106114751783085) (lf 819749695282135084) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134419) (lf 1026943874704900182) (lf 14430134419) (lf 14430134419)) (node (lf 132507057660081) (lf 909831588400414742) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 47830836371475) (lf 126450682773515) (lf 47830836371475) (lf 47830836371475)) (node (lf 1414163272302936090) (lf 7822284278442500816950) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 14564384969) (lf 828747002958528520) (lf 14564384969) (lf 14564384969)) (node (lf 17249018097) (lf 828759099465662500) (lf 17249018097) (lf 17249018097))) (node (node (lf 1302559) (lf 123159530528852) (lf 1302559) (lf 1302559)) (node (lf 56630687899719) (lf 1117010363385823290) (lf 56630687899719) (lf 56630687899719)) (node (lf 1008928926440472734) (lf 6124985642184786214924) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3375401) (lf 972881984928546864) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1630343) (lf 3482023) (lf 1630343) (lf 1630343)) (node (lf 33538124898317) (lf 7822284264148849655836) (lf 33538124898317) (lf 33538124898317)) (node (lf 7449747535) (lf 9150620998433449492552) (lf 7449747535) (lf 7449747535)) (node (lf 16040960227) (lf 882809990501924884) (lf 16040960227) (lf 16040960227))) (node (node (lf 5436088337) (lf 94567328596012) (lf 5436088337) (lf 5436088337)) (node (lf 1466515) (lf 8043645201829859950636) (lf 1466515) (lf 1466515)) (node (lf 990910679573217428) (lf 8855473103149164445786) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 679987) (lf 828753601236353050) (lf 679987) (lf 679987))) (node (node (lf 14563860629) (lf 1026926274868150283) (lf 14563860629) (lf 14563860629)) (node (lf 105015575691422) (lf 8043735279319965663286) (lf 105015575691422) (lf 105015575691422)) (node (lf 12765570287955625001034) (lf 828753600028393480) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3350935) (lf 7305703377987562766374) (lf 3350935) (lf 3350935))) (node (node (lf 1297054836638056464) (lf 1080981567373705302) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 8486466157489704943750) (lf 7896107289032050409536) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6913040483) (lf 855766401967898636) (lf 6913040483) (lf 6913040483)) (node (lf 3359035) (lf 108864403341382) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 1071971072872398928) (lf 77978150488493595035746308)) (node (lf 11611185315) (lf 131956428857456) (lf 11611185315) (lf 11611185315)) (node (lf 5436416009) (lf 8855401031261475225664) (lf 5436416009) (lf 5436416009)) (node (lf 125909249589412) (lf 828753600296828940) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 86321394720901) (lf 3506557) (lf 86321394720901) (lf 86321394720901)) (node (lf 1062946280693858444) (lf 1080949679992700956) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 101553901283135817486237712) (lf 136354475212876) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175177957) (lf 882787994900365334) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403111059) (lf 900819990092513334) (lf 10403111059) (lf 10403111059)) (node (lf 101717107859607) (lf 1116987273641558060) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 909811794976522266) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130791) (lf 909817289648668704) (lf 16712130791) (lf 16712130791))) (node (node (lf 120407060603027) (lf 1026930675263766600) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161600707) (lf 9150620988537844842550) (lf 14161600707) (lf 14161600707)) (node (lf 6241869901) (lf 936849886690279432) (lf 6241869901) (lf 6241869901)) (node (lf 3293455) (lf 7969885243834116915238) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 999917877283504216) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 1117019159478976523) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 972891882211819656) (lf 123158724706376) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 131407143297191) (lf 972881982512627724) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385055) (lf 85765799510027) (lf 385055) (lf 385055)) (node (lf 16040452263) (lf 9150566931048665137180) (lf 16040452263) (lf 16040452263)) (node (lf 1080987069898621072) (lf 1026943874570682452) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1974385) (lf 7969786155846221561878) (lf 1974385) (lf 1974385))) (node (node (lf 117108525670547) (lf 1080963973643681803) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526455) (lf 8486529189186280128556) (lf 12953526455) (lf 12953526455)) (node (lf 66526426882121) (lf 7231790284410349322248) (lf 66526426882121) (lf 66526426882121)) (node (lf 893021) (lf 122058139484192) (lf 893021) (lf 893021))) (node (node (lf 51129237020685) (lf 15033008139) (lf 51129237020685) (lf 51129237020685)) (node (lf 125908377182403) (lf 15033008186) (lf 125908377182403) (lf 125908377182403)) (node (lf 6376087583) (lf 7969885227341442498568) (lf 6376087583) (lf 6376087583)) (node (lf 3277083) (lf 7453376411968333201450) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074117765) (lf 3162463) (lf 8781650089261079969866) (lf 11074117765)) (node (lf 32438747504683) (lf 7379517370382741323804) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132727140421) (lf 1008926176720928840) (lf 51132727140421) (lf 51132727140421)) (node (lf 991335) (lf 104463537012756) (lf 991335) (lf 991335))) (node (node (lf 1695903) (lf 1035913683047514123) (lf 1695903) (lf 1695903)) (node (lf 132503030833297) (lf 9150404810258172526636) (lf 132503030833297) (lf 132503030833297)) (node (lf 1744981) (lf 8486529212276024311894) (lf 1744981) (lf 1744981)) (node (lf 1085498367919390896) (lf 1071961174986047510) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10256777044239291965446) (lf 136348770959418) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4094124077) (lf 9150449851752004452406) (lf 4094124077) (lf 4094124077)) (node (lf 15101272277) (lf 7674539163777948139528) (lf 15101272277) (lf 15101272277)) (node (lf 17248952513) (lf 909828290805055524) (lf 17248952513) (lf 17248952513))) (node (node (lf 2080595991) (lf 1080980467862077524) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768226848774) (lf 125359358771258) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025179345) (lf 855765302456254476) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244331) (lf 7674737344151785357360) (lf 3244331) (lf 3244331)))) (node (node (node (lf 900799099506311300) (lf 3424627) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90673421238059478307651620) (lf 8412580074508629049372) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6375989319) (lf 1026937269984591948) (lf 6375989319) (lf 6375989319)) (node (lf 15235375275) (lf 7305793440084505690132) (lf 15235375275) (lf 15235375275))) (node (node (lf 14026940557) (lf 94567060308012) (lf 14026940557) (lf 14026940557)) (node (lf 12416606357) (lf 8855301941074556616748) (lf 12416606357) (lf 12416606357)) (node (lf 1761367) (lf 1080989269927788644) (lf 1761367) (lf 1761367)) (node (lf 2023603) (lf 7453250302382673575962) (lf 2023603) (lf 2023603))) (node (node (lf 12416360585) (lf 1080969472745799744) (lf 12416360585) (lf 12416360585)) (node (lf 106115691389105) (lf 9150539923744552026166) (lf 106115691389105) (lf 106115691389105)) (node (lf 12765570287405265141786) (lf 7453232278088559411208) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3383707) (lf 882806693175001126) (lf 3383707) (lf 3383707))) (node (node (lf 1297071879269613584) (lf 123159932780555) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 4899528773) (lf 8855337980866691924032) (lf 4899528773) (lf 4899528773)) (node (lf 15369789603) (lf 8781325796003048243212) (lf 15369789603) (lf 15369789603)) (node (lf 3506491) (lf 122058542874718) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 909834889619652676) (lf 1335429)) (node (lf 15369347237) (lf 136354475368568) (lf 15369347237) (lf 15369347237)) (node (lf 110514274869385) (lf 8486484164185122619456) (lf 110514274869385) (lf 110514274869385)) (node (lf 6913024039) (lf 855780695619272716) (lf 6913024039) (lf 6913024039))) (node (node (lf 702640716170477700) (lf 3408255) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7449485359) (lf 8412670146501176623132) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573321) (lf 1080990361923141708) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584211047) (lf 7453223278585886048278) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161240211) (lf 954863185889493046) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841239) (lf 8486466138791496826924) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976533143) (lf 104465416757296) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781943) (lf 909818389160312864) (lf 16577781943) (lf 16577781943))) (node (node (lf 981871590655615114) (lf 1080973869248479239) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1613893) (lf 123158187737146) (lf 1613893) (lf 1613893)) (node (lf 6241755165) (lf 891817188951375880) (lf 6241755165) (lf 6241755165)) (node (lf 3227925) (lf 8191264187117543702566) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630585349) (lf 3490133) (lf 8191246189211708604484) (lf 4630585349)) (node (lf 3288653861) (lf 1117024658312331376) (lf 3288653861) (lf 3288653861)) (node (lf 50032947060803) (lf 1117002666804346952) (lf 50032947060803) (lf 50032947060803)) (node (lf 1071983720075411622) (lf 7674755338759085572108) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1187979) (lf 900805696441352220) (lf 1187979) (lf 1187979)) (node (lf 4362477615) (lf 1117015863360159772) (lf 4362477615) (lf 4362477615)) (node (lf 6107619411) (lf 8855464092651374805076) (lf 6107619411) (lf 6107619411)) (node (lf 7584194609) (lf 882806692101259286) (lf 7584194609) (lf 7584194609))) (node (node (lf 1220741) (lf 105557411708939) (lf 1220741) (lf 1220741)) (node (lf 136902151184567) (lf 9150620983040286703660) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709622509781) (lf 7969660047360073564168) (lf 123709622509781) (lf 123709622509781)) (node (lf 2105581) (lf 114361960628256) (lf 2105581) (lf 2105581))) (node (node (lf 86322065875085) (lf 126453166161996) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377182341) (lf 123159530078266) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025195679) (lf 8781559980984648679432) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522845) (lf 8191264189316566958122) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (node (lf 11611234467) (lf 864776894657544220) (lf 11611234467) (lf 11611234467)) (node (lf 100344827939109294114947140) (lf 1026943873765376072) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 925797) (lf 7453250299084138692628) (lf 925797) (lf 925797))) (node (node (lf 1140957193) (lf 1080949681804935196) (lf 1140957193) (lf 1140957193)) (node (lf 1080961229026328720) (lf 123156845510700) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 102762974726248130400632852) (lf 9150621006130030886998) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974965) (lf 7674755344256643710998) (lf 974965) (lf 974965))) (node (node (lf 14429642899) (lf 105558217064459) (lf 14429642899) (lf 14429642899)) (node (lf 4094009373) (lf 1008916279908171830) (lf 4094009373) (lf 4094009373)) (node (lf 136904298930377) (lf 936823494652723208) (lf 136904298930377) (lf 136904298930377)) (node (lf 3187075) (lf 7674737337554715590692) (lf 3187075) (lf 3187075))) (node (node (lf 12819095707) (lf 1117009265149542484) (lf 12819095707) (lf 12819095707)) (node (lf 127007486189767) (lf 1035953265466703930) (lf 127007486189767) (lf 127007486189767)) (node (lf 141302345441489) (lf 7674512144379207122956) (lf 141302345441489) (lf 141302345441489)) (node (lf 3375405) (lf 7969903263730184568880) (lf 3375405) (lf 3375405)))) (node (node (node (lf 352267) (lf 3408249) (lf 352267) (lf 352267)) (node (lf 90673421238059478307602444) (lf 900805692481929244) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027448519) (lf 123159664312396) (lf 14027448519) (lf 14027448519)) (node (lf 129757540335786) (lf 8191246162823429537812) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 936845489248239752) (lf 963864887586111532) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12349489300) (lf 1008916279237083180) (lf 12349489300) (lf 12349489300)) (node (lf 65426915254343) (lf 1117024664016584816) (lf 65426915254343) (lf 65426915254343)) (node (lf 135255098540210) (lf 891813891624452122) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 101165137297544) (lf 1116998270033264704) (lf 101165137297544) (lf 101165137297544)) (node (lf 140750441922744) (lf 8855401025763917086774) (lf 140750441922744) (lf 140750441922744)) (node (lf 121510733373595) (lf 7231889363602151653384) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260681) (lf 972878685722574886) (lf 3260681) (lf 3260681))) (node (node (lf 3422904355) (lf 1035947770391609434) (lf 3422904355) (lf 3422904355)) (node (lf 44535120453641) (lf 123158187835456) (lf 44535120453641) (lf 44535120453641)) (node (lf 1859779) (lf 828747003226963980) (lf 1859779) (lf 1859779)) (node (lf 3408193) (lf 972885284000301124) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p37100 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38440d78e58a3af05c47804fcb9f0e091c7e551bf82ee3fc23eac083237d1ea623b87919f36108c7c940bd8fae1f5443d888b0f521e4405e815287df01bc1f740bd8b6202f28eac5cd0b9e474e265858ea3a31d041be47b191121ec28e7c10302a1473601983c8a39702140f091b8a393044401b51c7840208928e2ccd70cc6337a8e1c3e10a554706034805100ed46fe13280a08f2b1e5405e51bd82e20cd28ddc0fd08fe036a8dcc0fd236f120406d4c7d8a0e31f23d0c8690f4146d635e8496a367129436e51b1901e1de28d7c061010244fc8cd51ad871611128d5c811103b222c40e5131810e0a9c06d42d785ae036a409c06123551e4e05e913102a51e3e05e878f0f26222443d8779102646ae039800707a10c8e191836ea3531af424d51a780da0aa406d51a5881612528d1d15303e9468644f8746a33f031c171519d8072024a8cdc46900c20e2c1ff83d28f331e6405e519980c2054a8cbc77d105d46563c780bca32705242794875912221d437847a58f4a22243e081f4a3230ce4197518f80c200fc2088072a2170354067910aa31b0dc4171518b86e2099416d5189a2661ed23edc85f0fb5459618a9164901721ec40548198ff620628c3c7910179427605e849b213a1e3a8c2c2ad0da5460e3ce8128a2570804895518180c2037c047807322ff1df43c3516780da459a8bec2ab06d51f4619c82fe8ee31dc43e8517b86aa0dca8bcc89f0fe322443f85177a2661f128bac8350ff61e328b9c7db10be1e2a8b8c0f5050e0b6a8a3c08301ea0a1c8a3516f910220023b7c76f106945b61548234a2d71cf443f8891111d45a60b6837e8ee71dcc41f51678552442a8b2c37706cd458e1a182fca2c3227c426c8911099457e1668372a2071c34184824706e5227689987d68fdf456c3f7889d2205220644188808f2f1e5c05e4839912220e28aec13b05fd1dde1b987770fdd456e174834c9137227444d90fe8f3b1e74445877aa2b3120c06d5157891e17328a0c0f32281448612d80bd22421f523e9c8890fa545561b88366a2a71f143bec87b0ef9454603180bd226205628a7c89d0fdd420e06b836e8f0b222c3c248738de21cf48418872a29b45243a5514b8e0243fc8a4c73d2106226a8a3c0570139451644587d4a28707440d480bd01221e3c4448782a283020c026809ca27f20643b7c0bd0ede1e6289ec793017944ee05e83d30f2644e643d8812a26f0e2c28383d8a26b022423e80da8ed31da405e513390f61ea2898c7a910f61e4a3b4c7690f2944be44487a4a25b018c3af5113817a444c3bc512b856a01b418982348f6f21a43db512988360f12893c37103d91eae40787c08ed31da43d58150a24b0c1c1b3512383ae05423d9c88b0f65203e444880ea243222c3c8511f86e2119c0f680bd22261f020cfc085033d44761b782ab0705446e06182da8ebf02f43c7875f22331f040f747cb8f5621a43e551178f4a22243bc51158f861f36445879c8edb1db43e647658f0e1d943cf81288347021408b81a2a22722243c75111819e03441b7510f818603141b7510d80da0ad4885c2010469442619d872ca20f01b415a8201046d424e029909286d302140d1436786d203541b347ed81ae0daa3bac7750fd944162a1872e841b082c10686fe8ee71dcc44251038ffa0dd2880c163066106e60c781b8a1ff1c243a550fd85d60bfa87dc71b06761cba87cc74f0e5543de10280368eef1ddc3fe50f5859a2ce2879c20300ae0892878c7130e9543be26190e2a1db1ff43f3c89d0fcd43ae06c85cea1d3079c1b650e7868e0bfa872c4c30a8a438e2d590e1827a13ba3b8c7711001437e1a1814305fd1c9e3808726a1bb1c642a88753068a1cba43bc8770de120ee441883aa1b7016c11250d990a6218c3fb484b913a212a86bc4ab0bd543563b887eb0615434e16c82d301b543461588262896f15543a8872a895b12b406384b6a19f184c3a184eca19b1c4c18450cb8e0a14cc25d84dca193007401983c2a18f01741e55097872a425a862cc7b0cc631da860d0c11b820ff46db50c38ea21cca860c413080236d285fc0c3018e173285ec06f07d21c741f350bb902a42e643487aaa16f0334069803690cb1cf443288831125081610282070dfd149e38e852700de12141f450b580de12141f350b38e32171a858c48f01b542be08a84d4a15b1bcc37c8528a1571d4c39950a98e2e1cc2853c39107260be437f48579112215a852c55f0e65428e24084b4a14301a407c8076a13f203c84ec8891055426e0988217006d426615686b4a12f0224242844c8a5b14b437a8526a12b176c2ea8744a11f02241c7908e8b9711fc037841b071a0fa22e3c5cb01ae171a845c47f2115424e03480fb085201da848c06908fe108c1f4508f88fa1132846c47f08460f9a845c4230969422639e8373111e22443ff50878446086c01b456f8ade421639e884b2107227444650818412098a83fc27720fb1cf43f1886f112941ee2da857708ea1d1a83cc6fd028a0bfa24fc49f094e036a83bc74920eb21f4839c89d113541c63a8834120df158c397506d823e0672835c6f90dea190431d82b7046941a665d853519a52bde380870d0e4d29ee1ae835f15ed294653d835b14a1419e26384c9006d4196174906386aa0d2a830c209055e08f282fc2c90d1209da82ec493192d) (ReplayFast.packedGroup 6 0x79c8dc5205809a03e47e2c28701413e860f38f529f271ad47c6c5f90cfd3a0e1c383d08f231aa406d476386ee03e415582db04ca01f4041804d22e205dc0be817100ee3d3472e8ea703f6011c08280630f2202ac077825b1f361f5c21184290ec63e4c1c38f8c8f233a9c0318e5d034e04147ce82ab03a203e4034807d22ee3e7c0f391b91ea63e841518e8304b516c62d887911f89480e0878168a3cb078c03591e4a16318741f44fe183de02443c287c29f97426c1e34fa98b361cf27b8c48f1b793d4e15c90b09e4f122c28f83ec9df317cc33f4e638f3e1e1a710c5f90c813626348867e8f43122c1f345b19f961e843c88f711f5236247108f7105423be479381a901c245cc7a982fb1c423be479381a901c2398c0208f7105420744082807d00ca469489787b11036064c2d8815302e23ad22d8c56908ce13dc2d88fe103ce17428b9c26d22e547de8fb81288f23091c3c85201820a04a27eac45901213ede08581d100fa01d47da8fbb1f6e1d7a3c8cef10f223da23d0c7a11faa3dc46c4c2491b1147fe23f83e68f97054c3e5822ea3fb42e43b351fb88fe12ba7eac7a11faa3da41228d80a3e70314061836a9f6f47cc235806f1f6d47c607b81c3013d45563eb915522660c1c891512da29e22327f1c38d07853f7601a83c49fab3f8c3d0824523e235527e8c20504491e86079804d1fba44b47b88ef91f5201940fe807d1e4e05dc0be8e631fbe069c082909300ee3f44211804909b61e847ea512d9fba0134079912d1dee3c8c0e8817702fa05c472f8fbd1d56069c0828fb500ed45de27e81ef22ee054a7dac42908463ed47db804909b61404095815323ef44bc3cd51f589b601243d04fe38f223bc27eec0f300d2020c7e591f71ee23be47d48fdd00ca0a8403e8fe302ee3c9c73181d101de47d27f1c46d1fc6079c7f051f98a0e05627f1c46708de036c15c8fe2a3ef03cc03480831f9644b47b48ef71f76019414e807d01e247cc0bb8f231cbe07448fac1a70ebd47ce23691f303ce3efa8f9c46708de036c15c8fc0a25b47c41238ef09d0707443ec91450f8e3a0c8c34dbf89b604aa6dec2b90d6936ce233846d08d611bc6de8db31b7e079c037912ca08b41140f39050a313054c8c48192a2ab07443ec87c722aa07b2741c1d11d063a160d381ee9d07119c740846d08de3a0c74281e722591e861c3812b0f421d9a8f8c2470f2147ae246838d07d11f563ea825aa08b1894311904523d6414a8f7c38707a547b623f83eea39f38448ec91cf1cb147ae15c91e9891a036a8e7c041011d46ee4158494a35f015c050486590ca1832896c2b901b51e467e58f1f0f2244b28d6c8410de146963cd81288f231e447bd5199811e001412d47918f2205dc8cc519d821607443c3878922661f1c0a881ed060e0dc41b2519981da386413481a91cba041402091958eca023a3c8c08301e61e428c0c0f7014145ce02181fb011e45cc12d479181da074414d807f02e205dc7538e5d00c6069c8c08f4d23821e443af518181da0a6c13381fb04b6450e3ec87a98f8e07ba3c8c79103ce3e7c23687a8a26f1cf44028374a25b09446bb509b87260e4437f505f85720db2199c74f0e650cae19586f7066502f60ed80bc94f707648964a5181c2450a44cc471235d149e2938528912f04fc84d489581d64692448c46d0935223e04091ac911711cc89b488980f64602441c1d3239d21ee03791ba90ef074c8cc486f80f64672039c06100e51836381860c812701ec049409580f6025212dc07f04b5064e03e819287ab019c1ea43d380ce0f4a047c07b011d110e040844287a3019c1e843d980ce0f621ebc06707ad08be032822e82b3018c0ac415380c6054a0aac06302a9055e031815682a3018c0a8444181021102048c07b0121138e38284e289c31c1427044df8e0a137a222c0810889137638284dc90db29ec528486b86b6417a434c88310ed1fae44187ea90c7224444747e191221f823b1c87b0ec5211643d88448f3f21ec3cf481b911246523aec8890eb9201e444881a900b201c40247f9900e1fe23f2c8070fc91efe40387be90a7218c429484190c6210241fc863107d209e43188268f7b218c3de482590de2092433c86f10cd1fee3fd886c90c31fec43048498ff6212241ac7fb106920363fd880c90bf217c435485d90d22172423c869108d1f1e43487c68ec3222c3b048099116202239ec8990e79224e44b873c911f223c39e488d911a1cf243cc8950e791dae449873c8de321e437840178ed6005a3b3c767002d1d8e3b180168ec31d8400b475d8eba005a891c10b00c6448a0c8c1d1032145b6036916ca20b1c6488250d1810e4342846c06f2119422e07d908a889b022422640a581060292050c083014108d60368234847b01b411e423980da08e211bc06d046d08ee036823a84c7021c1315081810e42021f4c06f07d105a60358168813f020c04f409d81060272051c083014501de0348076a0db0214836419d810a06720cdc0850335068604281a087d701bc1f543ed80de0fb21f3c06f07cd479e38b90f8a16b0e5485a50a180a24282830c06d20c1479615c91588f2301a423380db05723e8423784790f21478e0b88ff0832301f408281a7032147862ff8036a3bf1d6c3a247e390de1f8a8eec54d23b71c6439551d9a3b206a40d38ddca3b3)) (q (ReplayFast.packedGroup 6 0x5f47da8fbc802f36cc00b428ba1360f0a04ac47f07d1005e04e87630b62005c6aa8095240a090c77640959c0a03847744017813a1d8c2d88f87002e0a2c1d0817701291e2e2d581c88517005c1458d9505560ddc8b882431ad10a2e0bb920504863d5a023c28b0141005e0238017074334b40708d5c802f005c04ace2901c23cca00bc2ab03fa02b405580dd00ca0ddc0b882e305b6476472c86b704ca041412d87d70fba1f6c3cf91330ff6005c07080ef1be638fc89186cd045a1a9472140178f16029c70880e5008202547a2812b002e0e848498f42808f1f6469d8fbf1b2a3574155837722ca45c46a48d69224a011a3ecc083055607f405480ab01ba013474f8f3300ee03bc78b81831e26400c76f84a11cd2099417181a704b60dc43ec87c703e1400e79980ef20193c5e216900c9dbf01340504e9f80d2020c15581fd015a02a405580dd06ee05c48b882db05c605f413286b704b61f5c3ee91330ff63c5c0778edf240e1b3474f810b2246054c11686a520ae13f482a4e9f84863a7a76fc0691dbe413c801810b02a613f435290511f42414a78bc2431e2d400e0348edf209e042c0a984fd20893e1e7c38ff102ee36827e0c3790e893e1e3b1809d1f0e36848018fc11fe1400e71a80e11e79396672c80e11bb93f060fe80a701ba0194026817d00ee39c479e9031020a03bc81790930846407c8fa90249f7f34ec0d38d5c9f0f39c40d38f3c813b1d8c124809c9eb703d47ce409d813a3bdc3b185b11b023d6c7d682ab01f20ddc0b881771f0e0b6c7558e5f1c3609940eb8041035e483c7914fb785d60bf27c3c1771cbe03e479181a702e23aac08581d700d20194041804d00ee05f47de8fb722ee0a947df8fa11f813d6e04e8fae9e9b0b7c78fc75706fd3c56236881a9e2701ac0f180da9e230ddc16d4ef18072102c22c8e8d80e639468bf8090813b02746d9c2490ec5236687683728fab0154050409d8ec616c4778809d1aaa3a3446c80f905560a840fe807f00ca1f5416d82e304ca096c3eb91452266461c6d98f1303ce3c7c7748e5106ca0c1c4414db388f611b478a86cd1e2123660e98ee88fab0ddc780409d813a030c07c82ab06d60ddc6ca40bd86ee0d9204ec0bd013a35248b28d94813b365415582a103fa0ddc04e8d2d1aba06a43ea409d86ee0aac15081fd1aba02743ead1550fa902761bb8d5d0106075c15582a103fa01fc032809d034e09941458d3b04b601548a291871b6636ec8f887450da20b8a3eacf5b05b502f615580bd0faa078c0b888d902d63d340e88f329e9b0a848b9806903fa01947ab80511e663d343e081ed06e2482416d4f4d80fe1f4c40d825b08ce099406d82df005a08943488ef891b305c47a647d5854207f47c387d51e9a45cc46c81e71d86042c7ab90a11e66400c80791772021400e150807f084a4044801847714f53a6e897911891b307f41508f870faa3d348b9806905563a6c8748ec302f23d5c799813b055645f41b881ed201e042c00d8077005a0a840fe87c50f8644cc8a2912302a6096c116850104ca236480182df044a17e420f8f9f8d22184a74dcf8705560a840fe807f00ca036c233881b230e1f048a2825b04ca3e7c16d91271d3543a6016801b00ee060c2158f5724120b7c1128f9b8d223d8e2f986129e9b06a479947d581160aac1bb817705b64764132825b0fb21f6c3e3878b03de473a05ec0bd0faa459471447d583c601a415582a103fa01fc032808302e2036c2338f3303a23d343cb8795034a1f6c3e381ed2316096a05ec2a103fa01947c387d51be638a4155807f06ee0b6c132825b0fae44cc891830702ee476405e90e91c811f567c38f631f363b0c026808300d20aac15081fd00fe01947cf81e7202202f43ea4f9f854201fc03280db08ce44f48999123060e3e7c7994f9b9ec63e1c15582a103fa01940d2809d1e9a09940f3825b0fae44cc7cd8ec29f3f036c88f83649f37042c0a98f33202213f40d3900f02f239a27b1c0831f0e01a415582a103fa01fc032837705b645c4132825b0fb245146bb87c7230e069423380db03ce3d8c05e81ef1d3502f63ec87b7021602f40c94f6384863d8a7c3c1d103ae3a6a7adc26504b53d36034807f0106450406d826508ce4482778c5b11de203e46d04ef19de23c2a023c0651106011c08191f69d1b475c7464f1f82ee3c02778c7630b623c7c7a68da1054245cc7ad90a123c646fc767810b1e7a3bc47388ff1008205f48d29031225e054c28090250846107c817901f08b23f827a6c1a91e793c7e78f8da11c6a1d8c15081fd1e7a013477891430fa93c7e6d08e35034a35da778c1d11e7902760d29141013a357402a81a71a7535de026809e8ec716c477887631aee3d3470c8f1f03a23e7c06f80391f0e03f47cd841700e61ea63d4877e9f0f16c477887631aee3d3470c8f871e3e48340e88f9f0556037c01c82db04ca483e04787a90f1148361bb8f7aa4171b443678744a33b0a8c89e4fc581b212ba7cfc1a91e3d3d363b18d770b6203d41278f4d1f3b015c7e24ea78032027a72ec055013d1d8e77885b10ec63c7c7bd8e1901c206a40e880f91f0e0ddc15582db04ca05dc0be81711cba3e747538105008245dc0478f9f03ce46727b4c2e30d320a523b1c5b11de23da478f8f7b0ec63e1a904c2890cfe1bec17f52078556) (q (ReplayFast.packedGroup 6 0xf2c5078fb523e225ca456c8d710a6209c456808100f6473c5078fb50bd6124488f48d7915a235c4ea87051262243444949319262283a4b9d1551461253e37b90e69263473c39c87f7202228dc03e8751068e1cbc4a7871b22b624c246bd011146e15744b988d7079626f43458a21133717cc1dc861292e722b448688930fee25ca456c8ad231525ce486807d00fe1b8c828490d915a415a46bc8ad11ae1a0c3498a21137a1c0c2cf88930d2a0d7c48648ada4264854341912714421c0c50785a9202228dc3a891cf133627f445680791f7e1a5444989731219484e90a8683141e16a48e7899b13fa01f4040807b104e214c77489d5242613b44de839f0b2e118a90aca0f0b52404490e8a36a24f283c2d49011146e1d4489351db8d1648528ebc4ed0df2184a8e7d011146e158c507499b8276266a8b7c4c509d9266e507899b202228dc8b791d6933716948088a37133628c480fc74f2019266e2d29225141e407c4cd516f8aaa48624cdc683202228dc040807b0d2628844de846108c6124c1d4899b13aa157c90c501f8d0620943498a210d2a1c0c80f890ca1d30d541a749eb891e1ad21e5d011146e46941e54829872a0fa21e5ca0f1336404451b88ad00f227ac414890d079625ce1ad8973068a17ac2f28383240e0dfa791c69b0e8920a64cd89eb10431a543a243cb933627ac1e59011146e3c8c51087030d1a20844ea91cf074e43a490f8828904313b490988510fc62082874d011068e28da791c99b224e27ae2d391db13a920a6865872f0e3227aa271d21f09c52086346807b00fe3c8a1e5c3cb137a2084414859f21d1431e34b86dc90530f2c4de8821218e13ac1cf808100f6118c41487bf22de243434a9224a2df048c03e807b22de0d7c87452258e8a404451b91a58ea2283a8b7c1bd21d1431e2759011146e1a0c3438a3110471d3c3a24821937a0f2c02e839f1336020403d89d5218e0f0c8ed859b071e1a4c410846322de283a410c07d0102208c410883b1096432c77489eb13fa360450743cba34a283a1e0c3c100420f2a911c05924370e3c1e151a59336486c4ea91db202228dc3a891a50e89488637d8618a43f20fc44951a59336486c4ea91db010201f48d28ee913fa473c8088a370ea201ec34189bd0746118c411883b219627ac2de85e4a03f407c43c521d8ea21d128d2d21b13aa476c38291cf10a6404451b87510e8a1a0c34a91a51125476e8088a370e82164c5078fb5109e26f441d83a32196476c4f5521ba436169c507521ba43227f427784c3242627ac42987110b66228c3a552198b4613142775217810201ec27884ef073e164c2315011a022198c51052158752118a909c07d010212e426284c313fa27ac2bbc5b30aed404680889bca24f1a4c3a25011a02221fc34987f124261cec8935213a02221fc4268a0f1f6a2204380916f0ed61d143ac897306aa253a908c21f060548361a18304a413087c30a51f582c61c8429751e38e420cba808d011141d414e26184f0a023414c8f1901123e948161dc84f4a0231c24808516f8d0e45ba8fad1f10cd228c28f8c755094a17aa8f1d053137a1d0c3a085931f6a214442988251146413c298808100f6478c518868708c60e7c7b151e38e12129436985e90d3a16bc3a350538e12266c8298726a3c31be430a861300be0e441e15053a0a614c429c853713aa27ac2d391d9898613ba8ccc2eb0601414e829919923af27548e7c59b1379466682981492317235c2cf89bca0a7048c03e807b23161ce482981bd23ad45ce3908163065d414e3dd914f23161ce403e807f22e627f4040884b20a615d28c5d18b0276415e82b88d6a31745cc4fe81230e0201f4040807b111a224c42587bd1dd206f48cc5173a2e6462c3488a30a2e745cc50785a1239e1d143ac897306ba475e09d88d6a39f1c04446914f224f449c4a751bf8b5e162a8d2d01f1219466646b814913a9462e349865b144145ce3418a0f0b4245548b7ca3122cb1d543a251558d0e26f28a1c5f30cf1449e03e807f069d44963ac837ea23f11844de51198e42058c2a28528a19f0ee486750e9827a235a82bc359129d415641d84dea0a71bbc828c351129d413e3848726a08b0ac41b5502f8bee17d401b42d7898a1622168c2d105ad3ba62ca8ee8a04b45bc1ba501f86ae253a808c5310e4d403e0a48302a01b1a443a25003859209ea7dfc59713793eee3f187f49f6b01f404085930b42169c4fe8ee913a93eb616a86dc9f0f214c2ba4f5782f6071a7a2c7bf0e793d0e2f986149e47085413e4f1791021c9a77cc4810956036a77bc7590e893bb617483529dd312f42ba4edf871a10741f34eab80b2027a0acc0630a0e222c85d81589d3f44bc3c14e698bf219e272fc0e308aa01140494e598b520732721c03f07f20f4c71fd1b100e538f6721862b1c7938460ee8117033537ce2bd85d50b9936ce2b085e98bd21d042f14d95823a066a6c0c4cb0b4216f42c44d69844a0bb417f47a1871a147c3d04d5d81ca011422c80929aab1a4c77c4d498f0a45148cc4d3b8bbe1d12696c1e70b9d1f663a185e48ec718048f045b18c5a18cc37f43a18b561d1204ec399072e1bfa00bc09d002e0e846c080e71e450e8600b809d0152037479180e101de386c7dd83a102ee3eb21d0cf231dee397c08281a71f5a01340b880771d56) (ReplayFast.packedGroup 6 0x497445e836f123145260a6830a923300ac06481691232495c92788e692330d2448c88e686cb22f492e9251005603240b480cb06ca45249268919068e239a926d24d11ce0d64174808924a61fe41a6818f140a360450f5253810a22949298a05031e3bf2929c089010a132c2c885af21e1493606680cb0112021c2a8925922d31cfc3a791d2a29300ac0648169116a24f42a8891924b21d44495491982da2462775c6990525383606580bf05c5230e10f8294917b230c92e9251117a383445a870d0e023bac33488de9dd7164c3a18089010e3bac45883571aaa19f4469869d0d1a43568a487489dd71d0c041808705aa0a4a706c8bd11860324065836f1c19394e04489031b02241a706c9191c131d048b448bda4ba032c0648365117a382445a48bd9186164c3a1870124ba49440a68083010e0ba43868e0d117a0d5418587e90fd61fc4431880120ca0dcc15e826b052622c2706c0c901960d94704c083123205b492648cb9c1a3822461c8c302ea05bc298925d029a494c4658e571169232e92888c302de05d4775802b0192230c0b4853122fe49440a68e531249230e064802b02d245fc92e80cb24c6230c465836f1231395e386926a9233020c48c8e0da4aa395c0d78e0c919f1fc43f448c3819200ac0b4926323b2497492880cb010602144678365118622d40c78e0891870534461818f1233020c0428e0891871c3417487010112021c46188bd097a16541aa830b0fd221d443185ed0d0619fa467c0c9005605a493191d924ba49440a688cf0eb217942d789190e1a0ba487f8e4fa1aa2282704ce4f1dc924e63fc915a92331c0445a891f06b216640c784bd1c1215c429c88531232224c8f889390d0e2472729c70d05d249aa467d25d24a224ac0a688ce9c13020c0428e091ca53bae0c78083010a3b8c6ff81b11c99233e38682e91dd6233a935c30b0e4e1dd44435269a1420e0a775c359031e0d3486a87f29c133bac0d88e08a4c70324065836f24c5499e3fc834ca4cb20fc4428af6a4c30224043868d24c1498e932873f24c549960b6874506fe1a0c0a180c9005605a48bf926502da1c0492e925124ce22d448f83590b32063c25e889310a615c42d785e51255499e380814d05d21c3492788c3117a16541aa90d50ed549960b6925d249e232a931c16d24ba03340658089010e493c467875523a73e4c33e517f811202148e9486f807201cc8bf886ea4c33554497525f810602142d481c8a4bb020c042813b0389494692888b90276494445c8083010a071292cc7190e5d494e17382fea4a3494c92892590eb2252a92cc0c901960dbc92c525b819602fc16f5055a0aa1daa90fd21f09b94966929837f24a1495e38c85510ea61cba929c0c902da032c041808506860d9492992551c9f393c0d88e00a4ab069c0d48dd6a4a7020c0428e0d1dca06bc72b52518192032c1b2924f810649369268e2303523cb2926c0851df9492e1578209046d49261549240a48f01640505245841e084437f524380fe0a6c3cb5241840208da91fc10b0f2548f609f8304a47703d414180a0a473077c0cd52378e1e1d2291ac48d07d948ce15382812463080c131522f8cc2196c636522d8c9e19543248c68a42b1c742fd863c9137226c43e50e180d648524ddc5a90a7e130c8704981a45a26041d389baa45b0ea41d18996a457114c2278dd8a2d72bdc1ad916aa4530d6c16490889c7f38fc1e85161a2c215c2913c44d0d01489629e88490f014856037852ca42700e42298090a39f15b422047fb8ff61f728d2c6370479462e07584690f2536fe0248dbea2ab021c15880daa24f136c29d479d881e136c3ce8072a23f040c0858dc88f3b1e740955057823a0da23c9c0630f25414602f8036a02317ec7dfc71f0dfd3ed623c862107a52f9606c80c7046e007c03b4bc183ba045c0b44bb98a1e2e8e24583ec905312144144b4b85520b7a571c53f0a8e0f0a172c0f501410b7617280c505b929a657b90750e9529562f285e70ac212c222fc6f708be439a527c2ab06dd28de51b83829497123c84c4a37a40e17aa22fc45f0e361c5c37b834714620bf451b8a4b06aa0d641ab8a43043e193453b4a4b86ce0d1c5258a5f14aa0d6c5208217047208b47ba4a4b868e0d744ea8b9e946f1c6c22f83470dee0bf451b835906be293c10f8a690e2e292a534c64d1691293e4ea8ade94970d1c10b82390ea60dfc1c182ab05aa0dbc06b8dbd13aa2f6c116869f1f0528de3a986f7068e28c422f838313aa29941ab8a4b05aa194c55e49d58ac6430a22fc7170dee117c1aa835906ae0d1c51882fd149e29e43a9821f15820e0c16a865f158d20f62d485e488bf1c5c22f81431781117e37b90e713aa1c645e584bb0e362d2c39d812309be20f441b882520e6117c8784a21868e0dfa22fc71917961bd439d87390b5e16cc5e98bd90b4216243a8843b0bca179c2af849117622ee41d1845e93ab27545f386f7144229a4518c34722b928864ea8be70a620d745d18a0f8ea627f61a2873293ab14c44ea8bc10a722ec45ec8a0f14d20d741af8ba315c60d0c3ac838305aa27f2507c5a923e227f63348be493ab14c437a89d521c629a24eac6f706ba437c5d149bd8b4e1d124b9c5a71ded24c62d384ec921b1d3c39648d78996162a456c11103350f2e8088a37234a235c4568853239e)))) (q (q (ReplayFast.packedGroup 6 0x34cc4f485491a7e0fd49668d369a673504034806d1a664b3c50d862525a3198450692b9140d4b3e03580690a960602966c3f10052006492783c2a59734fc1fd8d3c9a8301a46a0806b03024b2c2eb92a51a794b2e03492991a814b2640a9139217244f40068152a58f0fdc6d652c58be21852961c6f90de614aa763c17b1b2d294603e8a508c87034c067806f2096173c38e8ec68c7f190c379863ea583401495fc3f91ff94af61f89290a57701bc94890049dcf105c6c94e638362398a707d2bb1dce06bc70752bb8362069c70152b98e3a49ea95bc4f70b9d4ad62c285cca56700a400c869707894ac62a283c2a55f46ac22051938b56464a956c38b088148fe0eb923ea55700a400c83c2a553168c3a24e638122398c09548ab8f26151445552a7a52e364a952c06f00d20ff469c52a380de01ac03483fd1a8d4a86037806907fa356a94fc65914194a7601f8073075e20243bd529b85aa0e0a94cc0d3019e173a94bc3ff08163fea19fc71b067e22c294ac4bb09b949f638d833b24f9390e1c38e4293df259416689eea52701bc036806907f610546ba5111932a14cc4f14ec781a6033c037806b0b9e4a4c2e64927924e08b450649e9868e444494a806b00de14b4036901920123b1c7c085010e621c5c38d89e9045a248294ac0d3019e01bc03585cf0b9a1c64949c4cb0a554a4606980c1095d4a3e804862b203944461a3928f019e034c2a885cf01a244441b68ff6a2234a3c888875306fd4a3e06880cf00da01ac195871b11620daa946d0f125170dcc944c80511494a1e037806d080a09247ca528585020b6a941c5a50e894a0612282411e9d49fe34d821f24420bf293ec06d00d60bac198527b80de01b493cc5f10c81204e3bf881507fe204a93bc6750cee18ea93ac5a5039949ce1c383f507a149c60108029005e00d483384f0a4db11a42278441075a202c40f526ba16e0fa2933c48d07d14986358925d8bf218ea191c2b5064549361c7844c8b07160c1b4521b841a08d28fec39d0dfd1b6e2c290968daf1b5c39f86daa3db06fc45651cd81e601da855d24d0d493e360c5834c9de701ac03481809cab130c729c7210dfd38c621a91ed087127e626383c4937316a42f34945867243f226cc6eb09b21832491c35f12451f563a181c90faa071a495c5f10c25249630a861300be486a491c68f011a21e4412846482730bbc09c8302923f0ed41de8036923b00748e649118d1a0d6c10a82c504fd23f62ab921891df016405248eb8112021c7c648df9ade3ddc1fc8f78917322e40939255068623ac51986570cb228fc46f89a291d719a445c83430cd6194c51c899d11bf159485548b9824e4954044808711721c5c46986690cbe355451748d38112021c51f86631aaa28a245cc12724aa0d0c45888b9147e198c4618a28917319a41a188b1024e197c4618a2e916b1c5c458c7530e5922a63a9855d0e5d06ee1dc8434824f049c4a5812701960d0c47780c90106497c45c8945011a0dbc7114127868606ec3ac812720de220e06680cb0112021c37987171c99049e0dd925f024e0d0c48888e70112020c0438085138a02346aa88a911062812454ca2f138a032c0648083005e006c45e89df07920dbc1d48e309107063c6ff48418c2a1bec17e41bb824e06ec50f47bf811202142d2858c8a131c5c396443f805a08d2138c6fd05fd09662a4925883771d4c46f412786860d9404480850e0222c41ab925d04e2498445a892b11a6247c2ce8127124a16846c0858d0b1e248c2d784b90dea1be4385853511d6223442090730a121d1c1e686210d3a18ec4994127923e167493088a906ae1c040418079010e02140c7873d111a1efc4258ee9123a023421f8dfd1bce06f40dd8259024e04948fe888291a722f4492818f0106021447e8dfe84e30d0c458925d11a622f44dc8e5304e225cc4fc42718e02020c04380850b32063c17483571de637fc13892669ca722c492e89b905d20d5c38086831ca616640c792669ca7234c45e89f90e861cfc1a180cb017e0e0c2ab85eb0d9e0b7a4dcc089010e198c72a48d391620d0c92e926b11a626e43ac88df8686032c064836f06fd234e7298089010e355446987450d22196c46f526b8e860d0c044801b010e00b46aa867f24c71bec11282fc937326e404689cf0112020c017801b010e355450583c907523892378c6f1107e1372929c59b1e2d474e34b87449cab35544694e53819a032c04480870e7e1d5c8e94e4d8cfe1a0434886b4920f1a743a449038d4e1b5247ec08d123923ae1ab8701110a224c57b9260916323ac481890711fa22c247fce551c9a06a46ea48fd91fa0d642ce870111f2242c431887f0b3a0d6438692630e4e063c29a8e5311fd240e47583430106021445e890324d649b492980cb019202140c7836f1df949be348867ca4db22f448182e90e0216ac45888f906b2063c4859267a4ce1cf2935c5991162241e92f8906a4a7494c45852638e0224e649c873c92170224043868b1aaa242a461c083010e1a6c46152578aa613b292ac083010e0b54775478b810602143c552538292072a928c71d2385493e2d3853f23b1493642f8796a2ff195c3318a229e2f3c5c3b5426784da099c70f4e15819a0324044808522fe173c2c649199c2a09a47a848bd811202142d184c50b1d0d961b280cb0192) (ReplayFast.packedGroup 6 0xfc40358d470206176c4d68db71ab6074c0a991330f8a35ac69d8db50bba35ec0708d2a9af71774034806f00d6351c0e981ef036234ae69a8d2a9a7701a4037806b1a8e074c081815322661f14060801901de34ec0f74d6b80d201bc0358d470482176c6ad81d30206054c89987c507e24a446da80ef03de0694077806900de01ac6a381d30206054c89987c5019e00940f7819b034e354a6a2c1b101c202424d6c06900d614c409181808bb70904034806f00d6351c1f884f7135a36d42ed8db709fa101c6dc8d451b5135363cf87b49a8b048c06980cf259e4aaa69bc0290032169c1e145db8bb6155c4d68d369a7706940d8809f1a5534e60d88fe09a6f0fc40148019078634fa4d6c5db00d201bc120812307e200a400c8ef30aae0f0c6d48d311ec626b23b7c45501211ca602080e11cc5176e1f880d3018212bc034806f1b2601ac6a385db1b6e0fc401480190ede1ca42ae8d3f078e49ec94f476f8cda286a2edc4fd0a6e27a450d424180de01a412085db0ede34ec69b817b1a7134ee3b785db00de01a469d4d3f80de01a469ec9e11b5210246da4d3780d20fdc0bd8d369a774b046c94d358bbe034c0609293096134ce037806d0e3a1902698c3f101a60304258869713592b8e03580691a8a0fcc6a549e187fa4b1a4d6c3f113592726035806907ee35123b7c4110edd271e13980928edf10142ed824100de3fec0bd8e768bc716ec43087ae8bb709042ed85e3080a01a41f8802900320f0c27480d3018201ac69892a50a0e34f42578ae30aaa19b44f946438ede12622f1c06f0c86178c73d806f00d2105c69c45e38bc605ec120464384820fc495e85dd0c85178e1f880290032178c1e14643a56634ea2f1c069048201bc2748d35080a399a1bcc6fd0dee14ba120c3f101a60304014801906f2178c1208643138e0f0c2d384ae938f01bc03489219242364c2078ffa9243100c1fa8d908c8709041bc83f100de01a47368d99200e3b1c1fc8ffe84830de42c985db0b5e438469985a10b4e34fc1a38339124209042d989c88483176c2d790e106f2164c69985a10b4e0fc40148019078634fc32183470672248417d806d00d212ec26f883f110a26c44e083a31b5e3e3c1208f5c93631c2c3934921938e27844f98921136212f457b83a30ee6137269fc3471f4a271c29c89f29a674af42f1464380de01a469f8e7d07f239e22f1c3790bb616bc0378d331b3617a42f186431ebe3d822f1c5af0bd243841f880690bc6444420183fb09f60fd44e384eb1b59178e0368d4d07fe3e8c17d82411ec90de62ed806d00d20de47438d331b363f5c2f18d8d1af60bec11f8d6a8bc74aec2d790e109f6178a95dc06f00d216bc870806b1b6e351c27e85e38bc6278a7ebc06f25763d849658415048a3f5a965c06f1ec209147ec52bb80da100c1ff8fa3048a3f92743d2bd1d0e176a7ccc401081a36a2743c5af25a61d542f24d9b80de366c7438e7d082a39ea743c40307fe3a1a6cdc06f00d24b2c69c437980d601a41bc81869a6701bc95d8d3308060ffc8094d33a00e1054802437980de01a41bc8d9b1cfe43021bcc5db1a660de406880c124160b8a6e2c411083240f2699c5af07e201bc2f292911a66366e202806f00d243026a6c5af21c201ac0348d4d0a0e278a699ce7f0c8716bc870806f00d601a46db8d4709fa278a2edcdc5080a34cc3218d9b1b8a176c1f8806f1f324b54207841525a240ea96ac06f07e2412420592d120793e663218d9b1b8a3e642ed83f100de175496b841125aa40f296bc4191b894b563a292b381a6030495984b0a5a70fc406980c109613e9629b853313b53e6603792d28bb701bc3ac87551f3210147d285db25a710648254fa580de3e5c7eb84151fb13e660368f9907fe100c1228fa50bb63e8a7ccc06f00da09147cc85db1ec137166cd806f00d2371486052d19d8e17aa95dc06f00d2364c6cc83fb1b2d37163218d9b1b8a0fc406980c100de01a425892bb080210346d492b321294aee06083f101a612c42ea85db00d201bc6db83f10e8a4acc969529380324604804c6990e893e560e981f49d8f00a400c84eb07853716034806f1b7210046e24d9b8c8634cc0348f951d8e175c0bd8d9a9f2f034406082e29d8f34cc3218f951f2e0fc40348ec707e605ec2ab92ab1b213b1e7ca80691d8e34ca4d6c981135a0e944e84f979f2a4a4c6994f958c8634cc7cb83f908160e7c03790090bae3e52804c06f25753e5e3218d3307e201bc7cb85d702f6155c95592971ff93e5e03784051f2b05ec80446439f2e190c699840513d201a47ca817b25830fdc6c84f9594360fc42748f950acd4aee0bd92c09f2f3e5c32189e9143601a44e6853925764b44969c3f71b5d4b461f892aaa5771014321529380de01a40bd8d929f2b195496846439a66190c7cb849113d2286c0378069139a14e49498f951ec14a4e037806902f63b9a321c9e9143634cc1f88f97139a14e4321817b2575190e4f48a1b0c8619545064f97828634ca7cacdb7200e3d7e17d82411ebd3d86037806d1f2e4a4c7ca4f5f9ec210547af4e7f882e10648244d3380de01a46998d391cfe105c73d4e7f9a6601a40378d391cfe034c06784191cfa175c4f48a1b0caa19845068a072572173a699c4051a654b3e90c85d0a59b00a400c8d418aae0f0a699c0691a82)) (q (ReplayFast.packedGroup 6 0x12341f353418aca42a299fc69d0da94cf638f85fd0dfd4cee2d98cd4a6731be437a82310c8940ee209840d080240ea99bc5b3199d4cd62d184c509da48641c7805d07894cce34b892aa6631c7437f532f957e167c64b532d8ab613ba995cc910b3e2ae2973c2c52111362e34c8d8a9a731b4c69c86d68a4b4b9c2924ccd8d1a218a439c4bd0976333240bc85f102d181e3038872a65316542cd8c86a64f12946d953258aca1cca991c01f22d94c862cd8878a30b461436e531f8e3e0cc290fc705243d4c7629c8af6a6371c741f08524a633015c05251fd873647f298bd2c50c7e1b5c7ae9166a62b14d4667530f81b2031c987531381fa0b6a988c4a50da54c3e16d92fea61b41f413e530b811a224c4138462a6134c2454e859f18e94c262cd859d15254c1e02b809ea60b2a8c2cf8c7aa6070af4148530181ee027a97fc47d09121b6297ec71d0c754bee29a8aa4a5f31c243878d02a5ef1c7432252f5831e2a22979c7110b664532978c0d706d9472604484ed09de0e3c8e452ef8482269a4acc24112b14bb60ef836aa5d703ec03b52e983160722973c6f90c754b962668036a5c7058c90152e18e261d2296fc71d0a494b7686c8ee8873b0e741c78612a5b708441018614a5b3133c01b52d78df21bcc29252d58a6a3c5a969c5f1259d4b4607e82e2a59f1c5c31d52cd899e1bfa965d07321e14b1e3aa85e6a5833e8c0c3489b91361c9a812d02515ed4af634f92369b170b546c552bb80be0a5a95ac183085605fa45fc241117d4ace1208986a557108431f52a5a2f21d22936c7091e2d248e2cf892294d31c4c534520f81c2483a8bbc1d522ed04b6024812c9cfb03ac73e43cf81c20f3a409c0eb102524661c4926c84cf099c48c52a381ce07ba6f9c1e11be505660ed8158913303ac44c4e8781063a1a0dcc3590371271e02189c693c310144f04dc5880a3712917c649245d3f560728fd48aef12fc2bb51b38eaa46ca778c0e51de122460778890911f11c4447488b80ce222a444c0391111495e2d39256a223082c8884d8788d2361a6abc1e11aad4a860f08d729a8b01046a248a98eae4a6a1a4c34911510c8e0f18322969703e45a551a5856e469282fc1e720bd3d0e34b8f42808f03dc02350a58ea242928a1c6932285160e0f0858284b31d4412c490b8d1e242a94fc13b1289473602691cca1030abc8405299891e0acc06d52938916143c76f49098d2a1a4c48452918aa61782943c201046949ee83e827aa45b1f8413d52038a9e14b28b8c2a9047504b626d812c8f1f1e3c00080111c7d44461888238a1c3080411c50c18df619027ebc5f30d2618527d2c6fd06610f561c383d49f47480c0c44f8f891e079c2e64a918b2a16742cd8a909ecb169c2774f6181fa17a27afc7210e3e0faa328c65d0ca2199c6814f5d8e3e17c431d4f538cd2194c6374e7f9cfe430278ec0f905c539fe2028e7e9db319ac3348c6a9d8f191c32e865b18dd3a9e635922d18cd160e08f85829d0f01a40798f529cfb105424d4e7b81e635da73cc2030449399e262858a9c77078445641b98b3206e26e1c5fd006d36ee1c691fe9b171d5c36c4d878712113c2204d79823e161c1b44d5f8096102430583ae9aaf121c95a4d4b8e9e35061a3872c9a730b6c34c82e29a6b16a4697c75520112b8e31f863b06521c740b449c983c60db2455c2a9046d176e29a89e28483399c2ed840500d2090403588ab257a4a8c6a548ab8bb6101445582410bb636e41f892b3139122ae1f885db04824b340358ae307f20ffc76c45df8e8e41d439343cf808234e2120c5db0482399c71d85df079e0ff41f88d4107e2040c03680691b7635e46af84710716074c45581530f5e206431283d8915701a427b85071b864b3494c43cf8bbe38ec73382410206176c09183f101a603040368069005200646a083c3089a135c27385570a8a0f3c6bc8d5f03a634d46c58d57053a03b4697809f038e16146e184770a0e22aa69ac01907e2177c01483c51cce0f0c2ab8545079e17cc34984e71a8238ec69a80d100d23f046c38d2f22e218521e7c5db136a01bc03683ce9b0f00641f885df0052034c73383c30a8a155c26b844d1a8238ec2ed824100de01b40348d571b0e0f3e24989e314260f3c5068e778d4e18fa6abc0410ad2040c6af81d3036204ac3cd912f0f62366c0c98dc30b0a355a6c3c241008238ec07292a103a634e26b9c585033934fe2eb85ce9a63074c07687928bbf399c71d8d3f1cee0fc406980c1095e17742ef85570e8a01b40348d311ae6091c6c34d3f9c7634fa73bce3b1cce34fc1f880d3018239dc90592d29a83034c06080290032350273bc5dd095d39b626a86fe9ccf09040918ef29cc70344067836c9c7710142ed4d419a8212ba707c06b030936e62ef85dd0e89366e0ed8d8d8a0e054a6bdc123030935ae8478d47a4320f0a4d6c411082e40ea2edc5db135a351a6adc4d70785351e037806d04923c7269dc4d7025526b669d89ad250e176a69dc4170bb534d612081231a5701ac034817e935b0fc406980c1095e09044d6806902460fc403581810bba34d24d6c241024601ac0348e59135a06042b1866d11c526b606781a5004a01bc12085db135a383c0ce85a10362048c1f88d2b2566104471d4d2b80d601a43a285df030126b60d280c11d4d176e03780690482) (q (ReplayFast.packedGroup 6 0x530e37d86f3065d53063d9877a99bf1c2466f54bf8c6a1bfaa5ec4bd09c152ee2d785e4a973079c1b554b79886166c61b54b588fa12baa59c71f0c814d5e9ab8b8ca44750bc911542b877e50aaa58c4c509920da2a57c5f704321852a56c2f306d14cee99d8ce6a7131c849c4544184465102a55c201220152a61759010a94f16f446b54a580ee0602a51c13d11f952861db84c709e5527e353867aa59b1c74966549d84463d0aa35c25528d5522665e859b192d488e09d922329120732a3fc08928fd526e09d81cca93350cc72954978902173aa4ac0c101a20b6aa49c63f27e642d29fec19727f9394e2658e52a6a74fcc9a9548581b25212a48c2a7055a19eaa47d2330cf54e5649291429eab030c9ca42739f86388c1398f54a91b017c30949038d2e240a9add35b0a72522e32b8c60a91316aca41511b81aa446aa41d4831e85521e34b8614a90b031c16d4fd5808a3f52a41c6970be62494a30548183be0da2a3fc38f006d4bfe1c792ff089951f61a1941ca8f708b465c547982a6003440d54778206054aa3ac6970eae1d12a39c39b089951762d5814909e613d437c86fd098a131c264861905fe421c7ab80cf06d14e4e9c9945ca8930d6ca245393a88a4e4aa38c35b26b151be24d946d82521f3441653d781864f5aa35c69d0cf515ae3f888750ad60d3266fc71119bd51a60b1910123c6519e15a8236a8cb122c1f45223a4463e6a91fc507247d518e1aa8374a8c317cc34b91430cfe080ca1f545f86aa456aa2ec2eb1ca5516e1ab915a9b6f0fdc6db5459812a499c36b5457832a162aa20d08728725102a2ac71f28661bfaa29c69728a3087c9625443a8721bfaa20c13505fd488ea2082651e86183c10d944324464a02a21d43700b2020c2d583b70292491c0e380c1018e03d401b86d7032e1134a21544f807601caa26c68f04fd512e1c69438a5031a5ca1f9142847f08fc6b292811e9551261628274a88f0cc408d86fea8830164a1782e528813b9e1fe8ee6a88b1c849665441a85e50dc04186970dae1b743a0944124460e3c24492470ce2493406086150292421c0cb81c6a8871a5c2f9867f25b650faa20c697285e50dc36b8059010623cca1e821b0c1e50fe33f86ab04c550f630a86fb0bea17dc181943b826a00daa1cc2ed05de00da936c70124d950ce1789432a7ff01b406893fea86f01648c0543583ca061a6c1c4cb281908fe11f8d82a8670bcc01b5431890212baa17c21f1e8550b615b8236a0ef1c2483b45df8e12177a8bcc3550e9645e41a7542b876e04f4a14c13906060bb401b5427878617d430a423f849608fc6b7542582920c12a11c721099e0bcc37f41378b56419c01b813709dd50862d49164a83f087c14b51018e424402a0ec13b0609506e8fa8566a8330d54952834e995f30a4603853917e5329665285b3195d360e7b592811b051e3e033878ea82f1fac45054158b524872a09c113022a1bfa9f0c70927c1504638b8640a7f34fe47b582491b05503e7a98c6d0cae31c2a06c5a50b11502e2f992098d2a4822a04c6571419501e1749405845a4332a01c2cd251950061168cfca7ff01ac067836b06554ff6269858aa7f71a1c2cd9088a7f3091c9fbc2511add4fd62df8db2a4a71c0429a9252a35f16a477b50d78eaa16a486b813b060646bc0e64029803200a4034806f079210d29f9c71d0c794fc65e08180a7df2f040e348f3848223ca9f6c6f509d94fae35e864299bf1c3c66f53e9871a0faa325c64b1a0d4f9e2528436a7a30ea49e853e58ac247c29c1d38311194f8e164928aa7c31c443898b80a7bf4a243a453dd903a20b29edc71727b31d442af872aa2c31c442d984bf22c21d1a9ebc0c70ba14f5644f8748a7a74f4c2ca859718f54f4e65a859b191d4f461d38c3ea79f32dc2cd8c90a79b16ac27753cba71630929e4c75721a60e0a9e3c71d0dfe370e2fd8dc2a78b4cf401b53c38dde15c244dc70911354dde1ad9376a7831f843ff53bf899a40429ded17509294eee4038782a7730ea41d38c3ca76f0ea41d38c36a76b1e5442e85baa7671c4425f85b3276345843a553af8b2e4bca884c74f0e36442287cc7190a9a43e29d6c54d0e614eae8c3881d1b0d4ea609e855d09dd49ee164927aa74f05b40e353a5890e17229d1cc1d06b62c9a8f4c06f23d14e8601a84d4a73f02741f7539d8a5214ac24585cca7370adc90d5399818e173a9cbc13b060541de83b8726a72b035c2575393899a421a9c8c48f0b914e3e1668ae6a71b41cc483538b868645729c4c4cd0dfd4e1e3e68810a70b0cec87e5383909615c29c0c14504460c0a9bfc565141d4df61a08730a6f70ef430b53798b3632529bbc2c525194dd61008640a6e71cfc1c153718746432a9b7c3e10d3a4bf29b6c18b038d4d8638e9360a6d70adc11a53698be2185a9b3c3e125f94b5638592d4a6cb1a5c96253638d2e186a9b0c3e10c814d76994935ca6bf007c01a83c2a6bb31d42cb8cae9f7f17c47df535b8cae19b46235359858a0dca9abcb710a722d7a9aac4bb243d14ce9ab93550a654d5e6528cbd0a6e310a9aac5350a7231329a9c3e70c7d14ce632853319a93c5e3808f16a31702048c55351839a03cc0c0534f8e4e1c343858b50a69b036406382dea69704ac9a4d11503dd4d1e2d5813d0ab613d2945d28b0e914d16320863d2687) (ReplayFast.packedGroup 6 0x56a62a385bd0bc1495692a8126ab4f040c0ed8152ab4b203c42155a3902e0f5a8d8d1b129e1568623e84b0ab3f1e146a2559d81d6537a640c6850d0e3202acdc539196d566625486dcab2f47340c054e78092539aacac3e50a59499e29785290a82499aac9c71306b24352ac8c6952b1f17e433d558d8c26185417a805f04361bfc84d84d3006d562e86b91710da9562608892a0a6070d54832837304aa4c0aac3c3552111561621d8e68ab07143c85a5581a82600da7eec01f1fb955fe02a80a4aafb0bb417e54518d365142abdc69b0c29532ea658036aaf3132ca3955778792154c1e2557580c203a414d8794a697040c0e9934aa98f0134a63557380ae460288cc4c3223155c692785a70a7e55ae02e84ecaab70ba41a5549f8bf2527aaacd56b2ab2556aab7c5ab09e555b63538e68aad706c4aad4dfb8362069c6fd55699fde18947ba556788fe0fb23bbc77720c95596ab2824d04863daaab2cf4f048e3d2aab1c7050b3a218aab0ce210d69557e8ff955d804201daaadce0b034e37faaacc1af1dc55556aaa95578cae198c3348d00aaab555468286531a055556326865f1a0d554e3328d04887f10fc06d555185f60e0aaa7c03d00e5553601c808eaa97042c0a955458be61a4caa255498216064aaa3c6b304c219eaaa2d491237149169228262aa87121c2c2924caa83121c926553fa48a4342a9ec7c703e94cd699a858eaa77140429d4dbb883636eaa9cc38b08e20f4aa9bc03900e554d63448685160154ce06180d7096154c608d8168aa5f0074a974dfd80fe01f46fe552f80660f123d2c1d30f4a0542406c80d0f1954b634d8612aa571a54a0a55298ea217aaa93c0ef03dd549610482af0469548e07c82a905c5547e242839507dd54768e393ad85d60cdc02d82fea64b108c03b52b5855a467c84c529187f612528b2c62107b2205e40b86a49f1b1a4c7c6430d80c6019418650d7856e08ea7b0c163030d2c26a8d943322012bee23484968a931d442a44acf8e324eb2523d439161200da47cc5a7094a1d5494848f791ee23e48b28a47159e2c5c33186690cda2c4458a8afb26ca4ccc10d8223076a247ca1c8b0982620bfa574d28925c12b3e523916516121c5c45a90a90e5a2ba439f874f162a0b7432f866b059a2c4457d8fc30be224ac420910d083a1902523ca47162a19a41a38b16948f45945848347162e198c3368b1115f64d9434b82f506862b3c5878ae90ac212948d9875521ae461415e8a4705b60d747b085af2519459658986570cb2194c58b8afb162a0d1c585c74f26492c2695a8b1706761c6ca908b151f6e2c243298b1296131c7ca8e8b0b2a3e2c54a908b170cc619b45888afb26661a5c1cf83b9161250442c99165161d548619d890caa3f1c7c17588f711f219a432f866b162e2c4457d833b04361cb439f892b1f7e43f408a891eaa3b1c7c95a8b1706761cc4396854d0e9e2bec3358b14aa3717ec1f18640a56b195c3348b13256a2c52a55c33905d652aca3452b5867223dc47c86630cda2c4457d933326ca0ed4843815d02624ad2a8cc1430ab613c2a8bc5a510455456243844caa270d741ba551182924862a87c5bb03261ecc42c550d8bf218f2a85c44b0b11542619b90fcaa0f1664a82c35910c5540e19b8fb6aa03017ca3f5469867251a2a7fd0d90ae1504629a9411209d53f603893f8a9f715b47774e4f8e26393c87854c18d0619e28dac0f123691d9e1c4804b0ecd4e7e01d8105034e039c0c994c100e5444688883ef273e00d418c8238a9f3076c27e9476a9ef11dc93954f588d6140493951b781f601a40f391b6a9e7021c15780daa9e311c41c583d0a9df106c3d054ed820a07440c94e8d881e1154746421184c6084433c54eb83aa4a8aa74c11725411e7601d879ca3f3076c8fc54e7870e0fd4a04c4db07594cb621680fb24fb175ca1850f981ee11f404f802108993e362f9867a9ccf168c7334ea58efe01ca50dc8152172054a285c2e91f19130608184c10a1528367fc862b1fdd27a62d5813d2659278e2ad921883db039c0f6915300e526561dc8f9e924f141c7c045db8bb6286c93e8a0d0bb6286c6a59409141a176c50d8241132a43e44f189e901a2033c037806d00d61c5c1b689271f0a141c75254098bb6286c120937f1329176e2ed9408940f0ba418449cd8d321d5c16a86d4936b166c94a45db941a09044ca866329ce281c4e692b90be23e7c2ed89e3073e26d4827859b282321fc41c929494271c5c7104a0d9426283432f8a06941b2834a0894e9143550462f8806f00da5042a74c6691425283650986531419539e33486631426281c34b94e5877224aaa71c637285928863a98a20902711ac4094df3890237ca2a4c7190a91527e348949ea75316ac9d449b98eb226e2743c1e71d0d271e07189c6a94f1684a5353fd8b4a4ff2a57c69b295d45be2d1916ea0e31c6c838476980c61da253dc07d14f54b2603192c8a9c3074ca3b54df881600fc0394e3f90260ffc85c8877002a000c71f54dd80a243da666c7031999536e1f0854f086d53663818862a9af165c3b545498a921caaa6ac2cd21114dc62cd9370a9a7050ca6754d180ba0f0aa67c5571ec9533604280890b1d36de6e28db71b5d05960b28330a99750cca2254c98dea1bdc09054c781e60282a62c5f5076e184aa13d4270c35))))) (q (q (q (ReplayFast.packedGroup 6 0x1c1c379801b0da61a7436e85af2166545c2bc867f24663f5c4c08bf313230d741aa8a6093034684a5b89908e8f1d1c4c08d53114926065a1928d173510fe3488ffb0d2210fc7b1801b0e9e1b4c353869d0b5e15442e392a91301264661b8c5f0d1653624c0c531296e31843878747113e20e46218c4d252a4edc62f443f8d221d3c36986a9230a1b742b1855d0aa2173c06181e71c4228841e08fd7250a355200dc74f0d221b744f08e4d0e9e1a4436986a71772264400d81e7080a0ff46d1401b8e9e1a4436986a71772264436e8f9113c2006c3548981135a407c38c843ea03f1d3c34886d30d521b743538bb91322407c7c8443f887e1cb280fc5cf1ff7174c41149e18e9e1a4436986a7177226444f0874f0d221b7436986a7177226447c8817d07ee0ff47fe4f919cfe03e403b805308020fdc1fe904097732ee45d1851d0e5526b62aa85430b9d10fe1e085f32b1a1d142e991568037006c01795ad087e0f1a4c8c6910e9e1b744c889ad1c9b03e46dac05300ed26b66da817d135936d681d903d1b53102482449ad9ff6102480249918d221d3c36e8e7f135a36d42048da91322208a710c6711a6f24941e049ad8d221d3c36e89ad0e8a2646273898707823f5c9198d54930f15e4aa0498184821a443a78e210da61a9c4c885db0a92034c067806f00da266490e8d370b42169c7b185d11302261a710c5db0d224254120901f0bb62644037806d0d2234dc2ee85a71ec6479c4c38999130326047c88625207d26462ed85491c4209044c685b3132138862ed86910b42208a00bd5ad002d28a6261933091cf1c0484440179452005cad688e69b631f8c13d4dab867246626d3c70b24a5368604480871b11273e4e7853513cd364e25d853509bd35fea8488b89453021ca4f8a289afb1d544de4d758aa647c26a8c5531ec928a68bf801691cf239c3348a2891cf198c00bc8e7002e287a694c4c32a31005e00b80cd005e00ac00d802d1a5249ac1f78d49868e2b3a694c017019a00bc38b8d4307ce15446944d438aca34e638b8d29868e1cc2473c017019a00bc473854907ce4f6c1f74a338b421d12511c69511d5285e86c857494231bdc37d863a94171a14ad68a2e940b1a2491449ff8106021c7754023880a26b200bc01711ce27fc0118a0b0e36032c05f8083010e548419d82e3140a1cb2505c0230e3627fc06680cb017e022400d8087005a0b6c175952106760bf439694fd044a1cfc11b8f931eb9008e1a38022887f033406488bd0aaa150c2e440238046032406680bf019610fc4ff8a0b11061cb2505c0cb017e1d3c17194fc93ff0cfc45c49ed849209441278f4892a3032c499c0c906d515c625f857091cf021cad688e7145d005ead68016925f0cf41bf4017802e2544499892e937f1bdc8604933817e006c499874f00ee15941a3873292eb37343058dd89267033406580c9004602fc00d8077087e1594499834712e924ce05f801b00ee4f6471089329357173c4cec5a10b1d25d638b90c31265254600b892f0e3602fc00d80770aca4df2499ca11142e191c505492f945e021c473c64d0cbe28e4a4f8a3e896f032c05f8d38802f005c25b88e7144628e4884865f1465239e00b84b711ce189432680cb019200b4517833f06d608dc6b84017896e239c49789ab0c4a28e400b862512661c4c51187030112021c33e86810d061cfc3a186f90e5a1caca6689bf133a27fc1a189510b66165c4ba83552299005e4998713019600b411e8067019a0324044808300f2021c042869d0d6a005c238836f24aa25d44a892e106aa4f7c6948d511afa22940d481d101c20a84402918726b235224d5c0cb005a08f4064836f1ae126763128a23011200bc00d808713da47742a1899d078e0fdc32e8d7f1b5636c4150847107164592497c6f3019a032c04480871c9912de06580c9096e24bc38f836e925f49744d58e21096e56d449749ab8bf2190425b95b5121a28bc33289ab2aee287a497c0cd019602240438f930e7e1cb44974a1b871611c41fb8455255e0f4a4c2c1a903dd255e017801b078924f627483c6896f239c49e895706ca12da445d13907a512de30e8089010a36846a884b71a86222c6d344b7811236840418d290e2e00bc00d8a1b0ea24f6c25b872b078e175c4c24a1b811236840418d29019a00bc06480bf003602148ea85cd0b9e1d0445e91dd095e0f244c2cda313c2114c4c2488b83ae042c2838a1b1115255e38b80cd019602fc04480830036021c016833f06761cb439f874f1f260b8c967829324c524f66c78339145e033406580c9004602fc49e843f0cbe18fc51f869d24aa25fc9708d71114a255c1238d53900a45ea502c73f052524be517865f147d239e4978d751b26239c3a188ea91cf45a4a668a05010a354c4738a1ea2d3032c06486f50df219048b48d9eab6b032c064916986260dba473c957031e497c4734d758e2e0d1c396873f11d524beada95b90c9a45a4065802d046e35d4116833b125d56e63268a2eaaef00bc00d84a5086e55dc21955b7899616428b4c08701120334065888322d21cb2adaca392b6a0d1c8618a10ab6b288c3328565133956ce37b82fcab631a6441155af8266057c2a2818494cb167c53255ad810e02246aa55ab852a03d404f53dfa7be518a2f0c5e122831d0c3694283850645026dec4891b79) (ReplayFast.packedGroup 6 0x3752aeec03d048e09246e994cd1a4552fe012802b007a0374ae780db0906377aa23c6310c721bfa8d2c0330062469431b867105e65114ae4429d853a0a6401882352b760a723d2c3ff2662348a152c62f297d0a766e782a11ba20a746e98dd7054a37940558299020200f41b7836b060e0bcc6e5837106ee19cca2383270f4a371aae9c569212d3a061288d229c4311bc2488ddd1d02574c1c48e20abb7075484e533985e24ce499e55d988de11e423a8ddf1bb63774044887aabaf105c03952739bb6188493955d58d3e2242939cddb070e11ac1f883d3227220bc35c88909ee320646ec83f12b9e55646ed846b203e0e1c93986b70d7a0f4c27d8de50c3a378c7b88dd6aab30fc4aac8de308da4972aacc3f124ba11bcaac8de4aba7573c2488ddd1d0257362348494aab3005c0378dd72ab23e82aaec48d007a0ab400b94cca7ab00f405e5159855a4562964c0e700e5466e151825a9abf357c6e980fb2382447e1268dcc9abf120407d803d002e469c0a78dce86274b241e8424384860e546ee838d1bb20e141898ddf1d0211a48ee8ddf0812573c61b8495105e202c6af8dcd2142374c3608c3d0eaa36366c685ea8627090c07d955c8487122c6e5946507ce13dc287851f1bc2371c0a78dcf0c6e379400b81ab0412090c6ef420988de08220d5c03d05320a7c0d54243802e00f407d91c1234e4aba104c1d300c6573c35c841328f2126a0d5d4cd1ba5053e12182471b9a42846e9403dab9a348c01e83f10626377c0618dd502fa37846da84071bb100f61898ddf007a11b48cd403d8626377cae7803d1b9e073c6e582091bae078c0ef81e71b8e372488f8de3029e378427e91770f26054c0d582a50f5e20d44248891092a14f429d86872ac61c249ea414fab9a053aae8c8350929573e0778dca87ab0fcc7414313807a373c06195cd1a46090c6e691c108460f546ed881521720c4c6eb43d5ab9a348c01e8dcf07e210b421184291bc2376c6ec862507aa13ec2808de303ca371a3bbc3550eed573601e95cb8492373a104c07d041157162fc86750c7956fe33a8ddc9b1b1d0c36e4b4b81da372a189c1cf03c6077c0f38dc7223e36346f142099b92077c6eb403d807a371c8bf8312807b56fc06a82350476030c01e82091bad00f606a8235003e030c189807707e208046e6823b0c3a073c6ed803d049a37546e9817d1bc214045a58ddf08d60f5c40a90b91bae054c0ef911e9697035411a952504021b345a58695052900f606a823501860c4c11d803d1bad56fe19c8dd4a4cf0b7c6e943139a4603541278dcd1baa0c4c943519bab7e378a788c6b721312b8e2d384f291330a0416f420b860e08d2104c637007a348c10095c4807b080410582b50bfa00d4016801f00ee00f46ed926707be3c4c0c18f691e224aba01ec01f00ee0fc41048dd11bca0a8c03f823104020ad42fe8031005a18741e68479007a0f5c44c8dc703c62b8a44cc8152172372c15a814d03a64b240a980ed01de447c6e98ddf03be469c250842d25a20ddc0c1403d806213dcae38dc7007a141c0f38de2807b37346e385011bc2141c6f181f9005a009c06d8481090e377c6ee803d029f4774691403d8716019c01e919b113220440a78760ab9312341f755c783c605a2ae2c24f1b99570eadd9524ab830ce48b355bf83ce375aabbd5771bad56f62438de2ab773754189c3131bad56e603683210dfe426c08d906709a956d623490918712110a3e5c4232aba4242007c00d001e1f2aac6cde501b20314237847908f6377c6ed8de307c60f842fc949f244e16f425a431783a60c5aabbc37720bd556615e84912a4301d407f509d88da42724d5c1e70cea26ac2e8550d860e02f46ea54fd9ba653669038dd6a8f320bc415913328f1533603480f901b5515e72c94e89a7f120c69f508d872a4232828d09b20a10c5e6ea83171b8d4f7e07883f3105e1b0457d53b7818a031c35a533187f648727b4c20904020a3c07c82a91baa3da41bb8dd6a64711bc6f252afa4d63732942c0f924d709346e95267884a43641f39263818e01da8eac47723aa378a92ec0f10d82126a92ad32300ed1fee151825b0ff61a92929c3131ba948a620f8db4a43b37848eec17d1ba94756238846b1bba377c04491b6a3430ae46eb5199848e09348c2cdd51b9e37348958dd6a2ff05c46ea5175850e50da8b4c09903994596261926691ff556447f50d98a2a143437f416782ce1c8429450c18b4a515a740d0c11d0211546ef50c188b2113c6ee5049870e3ed281fc1d30a02055a80fc46b07f6126a7fdc02107d13e4602f83c890df037c4374e4d889e2bec710c82d103a110a57dc44f15f5359607584150936358e8cb80729ac345d424b4bb98e2e27b6353950c93c31e4c96489ad802a0f424c0c9810492090c6b249819e96093c6b7445fa2e210fea92949e80371a443a7801b212a117c21f872a8af707842bd819e887f12042a8843e8e8f173470a80da8e671d1c4f687330e8e27b46b14747849a093c1218d6c8e67091c6b045798d22524435586d488bf1c64240843f9eaa173a00dc6910e9e10fc395801b0e8a4aa42d390b280371d3c21f8733068a1d3c34887450b261b74369843f0e561c6438d870700361a7415e85af0af21684a0a845f0e8e2fbc5cd8a6d17e2063c8b045798e9e1a443a2843f0e56)) (q (ReplayFast.packedGroup 6 0xa7400b803d2332374c07c91a707fa1ae4ae78dcb041249cc89c8de3105e121c57d8ddc853b46646e980f92b7649520a7c29d018e11fc2428ddf1bba05546e9814f07be42846da8dd924564da44ba84091871053e14e847f1bbe1ae4245831519f617a4212814f17ca373a18ac69d053a11fc6ef8155091612146ee8d09062a1a4434e86d30e821d5c0e68c271576324c1ae859f08a2422218ad2c70eaa45020aac29d057a031c06c8247049a373c6e6815507be470214ec01700d2001414e8dd3048e09346e78dcd1baa01441008037072e0e6417a94470dfe08e43909110853b005c01e95df2999082e23581d307f61404105801113c1082e1fd820a852f122415694cc848b372c01e81d503a2378c6e4848728ae16142e4420b83a61404189420988d60fcc8f7415988d64cc492e41559ba608dc100911e81ff17cc30c40bd8d2a0a5a012c4051f69003e07e9158800b00cc0028ddb01fe3724007846708ee11c46f1820b1bb9003e0078de302aa056405e80ff1b9200146ed83151b8e0a740808025005600f41048dd32396377c6e581d31c7e348ca6684871bba02043c942098f5a090a0aac7ad1b9e08246eb40bd801e378c05e95cf1696377c0aa8dd2817b0c546e395e30f5a373c6eb80bd04130aac75240bd862a371c3d68dcf041237541838dd7000a376c2808de1007a02f412287a4841313dc10483151b8e0a740808769001e378c07f8dc9004a00ac01e80811bba121c2c293d701b508260078de301fe372401e80d9041202046ee86778b0a1742104c3150412371a1ecc487041716142264159804a00ac01e80dd2b9e036c2408dde801f00c40078dcf1bae0ad4105800f1b9e375c15a83151b8e076c0028ddb0a0e03fc6e4811f023a0a74080803123f21ebc40c815922a201fc04080111ba237741ec861d047a19dc19286fe82b300c40ac861d046d003e0078e811bad003e1238dd3000a376c3b68de50c56577c18a8dc703b6141c14e810102b2003c8a84e81848e374caef803d2a191db61238dd3062a371c0ed80051bb6141c14e8101055a52fc3c9807f010256fc6e840ff8eda03fa3d2c17d1a451db67408de5062a371c0eb807d000a376c14e8101004a00ac01e82ad297e1db406d80fd1bbe11ac6ea923f0ed2378c18395768edb3a046f283151b8e075c03e80051bb6018c14e84670912123c24187991bba378c6ef88190716141c3d283d081ff03fc6eb83071ee21db207fcdd31ee21eb46e780051bb6375c07f91d5048a348a07fcdd31bae2d2c7408de5062a371c0eb807d000a376c14e8101004a00ac01e915109ee141c2808de31bc23e8469f91dd01fd3dc68bf8e818f5a373c75295df0f5a373c7408ea5848e374a740cdd51bae4f540028ddb08f21eb46e7862b062a371c0eb807d053a0404183876902b300146ed83151b8e0404012802b007a0374ae780db1bbe120423e8de302b237723d6c0311bae0ad49298234845f0dc482f420982020a743b440e9823a047ca234005841200146e740bd817a374a002c0e91a46375c1178005060e1db601e836e845f0aac1228dd2841300141838031041208d2074cdd7045e03a4012802b007a0f7c03a80db05560ad46e98243848e373a117c315006600741218077018e0f9c85e84cf23ba14a2104c2b51bad0556012802b29b103a618a8dc7020200cc0aa83ef07d213dc1048ddf0846348c07480b9015a054c88b95e081d300cc0aa83e90412377c2118d23062a371c012802b007a1db46f181db045e037407480db1ba60aa4ae5476d8412377c012802b29fa00cc0aa83e90412377c2118e8084130c546e395e3006605541f783150412348cae784f71b8e0a74080822f231637748d295ca841300cc0aa83ef0eda378c2878de107d213dc18a8dc7053a04046e581d30412054c6f287af2aba20d4aac8dd28edb573c248803302aa0fa41f883ef099e13dc18a8dc700c60a7408085af03b611b41178d23084a372c29485e90f2651e444887190796193c50e422f806605541f483f107de13dc18a8dc7053a04040a98793217200047524155862a371c14e810108ce122c242847f1bc637746ef81db0102573c3c9847f1bbe573c18a8dc700c6119c2458de303b60a742428ddd0102206c3bc803309ee13f41f58de1083a10946ec94df1a450016002848b1bc60c546e3846703b611fc6ef95cf02020a742428ddd01021da2002c01d1ee200146ef815525d6348a0aad5e5000a377c0198f7107d20f9c012802b007a575c07e887b22b244c4ac6400580663dc41f4861d07ce0a74ae793231bc6143c6f082431a4609440aa84151ba61eb485c95d90eda1dfc6e78073000a08ba991d5cf00663dc41f4861d07ce133c27b83151b8e0a7408081db08da454403e800f1b92373c08e94469ee33dc469193231b9e5764af2c2511ba5578620d918f1bb1469623791a51bc95766018803d2bae0aa4aec53239ee209246914f71abc21ebc41a8423083e10946ef8de11ee2374caeb955d2645578618a8dc72bc2578e0e98dca82ab0c546e3810109ee0552af0c3151b8e04040a855d7abbe0c546e3829d02020094015803d01b621eca6680dd1bbe348c6e581d302a21da485c80010efe575aaecd5d91bca18dc11b517fa342379218ac31522fe374caefc2ab1bad45fe8bf8e80862b375c01e836f062a) (q (ReplayFast.packedGroup 6 0xce48b94dcd82c6152c6e482311ba2373426683e30a55374619c8fb69b9b0ce46e68dca9b9f17ec1f1863a9b9b016c02881849b9700dc09889449b930bac19c91009b8f0c44118944520a1357e1f092789a470bac2f8939326c93426a8191f2999f0d741aa8a62950b16745424c7d8d763f9a5f2c71f065d2aee0f093a493cf1bd437e832e92eb50b433d437d85aa0df20aac06d02a922662a291d891170edc1df84eb285104d6177813524211f2e1af868f261516e61af868f011a167c986450b8d36186226ec69d1f190d4e1a984dd0e3a1bdc37a85b9178e16ac3e5904f10fe1fc40a482ff09de22642858f568b7316e437a835313d22eb4445866117ad222e37a835313d22eb4911866717b516e61a984dd0dea222c8718531209e226c2d985b88e0f1e7c09545b9834a1c1c37b938b0b72306a445c353111625d444d488b86a6222c4bac5312a21222e1a985af0dea16ac2c484dd05d21c1c827907710fa1a743f38309044e27a437994928f9714c4871435389ba1c7437b86f50cc61f2c4ba85a513ce0d4c5df8abb17ca43c4452880528a2222c58c4be585d21c1c37a85af09fa162c185818b0fd21fc4a2d8be49577413c43f87f115762f96a288b1886a713743e58535209e21f483990f10b5e25d42d286f50b16062c3e58535209e221c40286f70e3a137433189e706a6514456f938b28e22e7a1a9c53520ee1a74827887f0fe20ba41a98ad384aa3e324f3c5a5196e2f5c98a904f113621fc2d787f10b16062c8ad8355279525d63e586630e3a25d465b8ce3262a16cc44d4975a8a21f2c26e8ad312ea2c942d98a6892eb1c7426e8ad313ce1f2c99487010de650441cf86130d0645ac96a835712e92b4e3e584dd0e3a14d44f3cad3163116e643e907321e216e444388050fce21fc3f882e906aa45ec8ad94631716395c15f82cb14f51f2e38e8663199e1a4c7eb8f630f96514458e47cb8cc61c74667869309ba1f2c60889e70bb61c5c383835b26ee4d642d788010ffa2204839821b0e4e19a43a4853320d21a7448f956d27fa423c84b931697170c2c27e90f09697042c8c4489986aa2262569c6f7194a4e2c9bb8c069577516c0c591bf113525d637b938b173d22669c58c1091174e2ca388c0689bb1c7c37984dd0cc62e1c44583b91f3e19a45c544dd8e3e1c745bc86f316e214d4827887f107213745b4488b96be488c3338b8a89bb12ec29a87010b3613741cf83a9170e184c341869b25aa2b4c1ab8b468f971bdc9c547ad826a071a3d2c21d02960c0a3b6c6fb0de60cb218ac0ed06291da62b68c7c88a31d040e6437783be071218bc2ad0d9a0b82153c0ef1e29093e15491672a120b6a122cea7245e3b1c638424380b251fa0d5d23921a20da42d2916882b3031411a4155840241420a7c38d07cd00f61538898803f0ab48f44005800a348c124824f2309001601e8069002e053c6f2801f0c3a00140aa8dd3055a091435680da82ab00140a78de5002e01a401e81ab000a007c30e81551bb6053c6f2801700d200f423583fd04860adc06d848902b23774417829d8716222a002c01f0c3a05546ed814f1bca005c0348005018a03e407d8dd31bbe11ac1fe829d1b9e18d41268dcd1baa01449438201062200dc1529051070a0e6c6ec83d31bba44e49ef429d818e031400b95dc803f005c00f8dcf053a031406395dc853b05546ed801f1b9e18940a78de5002e372c034803d053a090c6e9800f055a0a5c6ef80db1bba11ac1fe848f0716378c1e9909f11210a760aa8ddb003e373c312814f1bca005c034803d0d6e09146e986c10357377c24181aa848b05546ed814f1bca005c6e58069007a003c156829705c6377c06d8ddd06e2573c23583fd091e0e2c6f183d303aa54f440a401f829e379400b8dcb00d200f415b90d7249650b492083171ba2007c6e6928501b601dc24183f11bbe3da412286b70d82499a122cdcb029e37942418ddf091e378cae7846700fe05546ed806709364274418829b0f8e374c0fa8371290905560a78de52aba05546e941aba342036a0a7c01700d200140a7861d0c4618846e78ddb0356377cae7846f0d720a746e680510402490401b80c5070a0e341ca82451bb237741f88e4c853b4a140a7861d0c42376c0d58ddf0c46373c00b803d048a0fc420f8dd91c4212148d3926a848b01dc5f28ffa835703ec3e5414f8356377c122814f1b9e03ec00b8069007a091c6e98dd51bae0aac1bb80db09423c720a7c4510796053c6ed84790356377c8498dd907ee0e1c1e9881900ce372c9258dd105461da418b87991696374c924829c8ed345c487092ae88a3053c34e801700d2001431f845100a2080401b85fb0c761c7c8868dd688a31a740a7863f2b860a7218ac29f22790a760d58ddf21263734122814f1bb611e46ec83f7070e0f4c408914501f6005c01e8dd1255e07ec8d382a909420b7c132919a848b06ac6ef814f1bb6424c6ec83f723ba378407d91c112ea357c6f184fb1baa05c42968c5126d2313a0d5d21d053a0f2c0a78ddb07fa1ae4ae7847900ce005c80f882f106a44e41e983d7071613dc27d85011bba378c6e38245090e06ac3cc429d829e376c8cc8dd301f20ff435c95cf08f21a7400b803d0c7e469c14e83151bb210ac6f0901f105e44e41e983d7071613ecade8ddc862b053c6ed869d0c7e) (ReplayFast.packedGroup 6 0x43826bdd29b1e191e4e8498793128a443473947938f2635ea79fccd90cc633826bdd4ed21263cfc19c8d7a9e7f424c8868f3e8f272514a76842b083e424c100952522ce08d48868299056e3b4408187929f6330b43318c348f273b447e69027206a3ec481981d301da11e403f85010f2553b620f820129bf05c487e82ff046a438415b8a10a9bb1af483451a988de46a2a6cc33903052f96924816b17c942be2f993cb237d139627290aea0d341a467f54d583fa0a8412d4ee58d2a180412f867a9d173a2c0eb81d31dc93a2e74581d11d29533685693f2a533021c94c53d589fa4a6a9a4c1df1b294c1606180d7096941d657b907525c146569ea90ac95ff14e457f415982b201da88dc069009e5602828c1990b8a235a809c0530791401634886d49f3b4c147a6c59d0b362a6279ac0511ad13b1602080e304d238aa735c0d50186078c7a6911a9c5704140d791949af739ac7628f351f3a41447158d7b202640140bf505183a6040c02081b101c24d240945017a0a207127cecff305fe0bbc1828f9d202b07140e685a529013f1e87e83669f3b40547ce8fc721fa44341238f7c8c8b0f6c3225015818a030c87e836f1fe540168e680f3010652fc0348103085610947fe9005009204a43cd880f225e41246cd9017202a3e847f954bf834a39ea6bdce7b0a6205346bd5485880a4012828d2750345045637f82ff022a4142a3cc07f053644f2a31c0fd096946ae95691ab29e14f1634d93c5295e247a2bdc5831c7615ec277545789f613f4766544b8dee1bec31e5445a88a32743478b3aa88b1a343458b1691ef1a3434588f6a1db1a1c4464375a1da0dd2a1fc7030d0a541246cc8d9280d233e8ad88cf280d440e3ff9102a7bf122422641678b86059a9e2d3c50c252eee5dd868b17c14f7612a949ea7ab519496153cb8d6639a29e2d02f0442186a9e1c59d031e12f49e14f479e8e1f129e1d4ff22b54ee6037843712b1290e0c7859914854eb684b94730a550ad64f382b51f493d1e899929a9263130c4984f2b911a45348a786e9255d3ca67958f290d763d1a795c6c10d723caa293c4cb0a4d29d6603859d14e9149e2c484cb11ae38442935061a0c208f415b8f8c861f0c3c1b34e4f85d2393a9d2c1192b8d44c6898858e828304cc0a08036930b07444c246558e3a19529cfc1d1273d435e01f90d69a7f079c69f420b81de082a0abc1d302ad407e077901ea72701fcaba51b588de46d2956c471255948be22795b4a443169c9104ddd8ab648ba41ec75910790d061a08ddc87ab11ac1ea4dcf8e3a373a879c28521e5495607c9254a70701448e3429781120a5a18bc0fd062d4dee2fe9546a6b3037ca9b533d8e3a546a998c4fb29ed4ca60d394eca64701b4a7942d78b460b5a7b1c6931ec54c5e348956c9bfb01ec6fe530d898655c20d1c1dd03454c2e07b8eaaa60301a4a6e52d58e0a4b52378c7050de14b96348943ea55f0d541a642f185e24cf2953c38d072e13ca2f1c5e328ed2aee2c28abaa1ef016c87b498581c2261294dc1d72a954a26239844f1b0e4f7444a528584d2553293bc1df22a941261fb90489f4b1bd47d25273a54e40128c5c753231544a61c69128a20b050c44c45438ab648120b6c54302da4412935c7190a861caa1d0c6990741499e3f58308a4a71d5c16c86972b3148fe38b92d324f24b1415b9286a4730534297522f82820eec27850558e0a4152915c71122f64a243a552218aaa13ba51bc7590b5228dc892521d876613b28fcc55721c547be2cc818f270547a60ea91208a4b1c741f08524a3bb0d74a6a51d590be1a921bec75706f9473e3298a8aa3971c7429551c38672291c09f90fca0fb0d7c046859f20fa09fa8dfc67f0cf20acc35a512180fe448249ec05d127946963a79168a3430aac16f80c3149d466619d8fb6a3170d148c4c2fd0dee1cba0b6c4c323b213b402e83c5071a05b4295518585d64e4a876d0ed061145fe09d818881ff1a4c07f487585d221d28b8d4ab2a0545ae2358496901b01141d6880d01211b962f686e5120e19ea8b4c55124b137960338de48edb1db431e515983ca173a63cd3b918920e9463c51518b36453252fca5f293538fe2358e3ea28b074c0f74a5f8b4a16a47c746c78d961b1c3a24a43a1fe227c3f8884d27860d32520ca5f14860d545204a5f86b60d5c52f514186be0d64572513f80de512a271c70509c544c60cd81a103c2162288fc4752121445e04e83e6815b14ec4218845101e1f141e880b9015a07ba88ac47709f60f44ad2853a825f136c097511188fa1132880c4730b75435e207909fa9d6454c964509daa4e44546df479d820a1e7282fc473239d3fee0e48055038d3f9e02d805703953eb608a92e49ee317042f4847f0a593da63aa834325353d1617594a927893c56817952c83730d647a281b89d8f087ca144ea782220672752c0552601222e10f8743111648841814e8189a6134484346618eaa403232ac54f23851946647868f1659192e244924c848b0914328864b0cc21954680464b8ca2192c6824e218b7e4302325c6030ca2192a6f2d04908f244fa3eac6990fa9378e018801d044937861ac8f169bbf1a44ab6949f212e49da6eec5650e361cc26edc7570d323eb23c8c6ab0f213766ad987309baf17c49bd4dd5a75a540a180c2eb067204fc1804dd385d6)))) (q (q (ReplayFast.packedGroup 6 0x16a449586d31cf6471ca9187708f9f04540968491085e0f7c1ed86310c720804a7180e305ea014403491f10bd6071ca91873f1256471c73d87718526021c792844d1cd118de2a985a709e918d6071912b007a05348c84445a0ce13ca096c0e306725494a4f812c887f198c609412d825a108c0348051040204540718339046a032c725803d029a3cec15b912b22ce0d1c1a1817d00ea089c038843f04a7094c22293e10c6a0a742d7874b11421fac31b8ba5140e2d5a31bc2cd1732281c5f44635853a16bc3a5889b1142140429a87eb205a1aec5ba8bc305d24332222cfcf0a023f22129c213044e11149f0863504a619a43e78b81179e1f9c5034635982e2f348bd877104a5111610082350c6a111479f463581b224ac10f873f0e8629542d78b7f088b0b343348c18887f08040718339025a08d406c8075096504b60348051040204540718339046a032c725803d029a3cec15b80d92216459c1a3817d05ea44ac21786d70c7218c40748f25206617440968db309fa41a463e905a864b4e24a65412d9af61e9c3e68e73020604b4810429d853a141c27e9028853b40ac280903681c70804028806905fe0bac11a80cb056e038a01ec20100a201a401e816b02e23b1417f811905d608d41b28a4701aa0adc6e78168807b080401e9467053a05dc75e429d807a04be4a290e081c728441ed9438807b01a40288201022a11148c8823501960a6406a952522ce00f421f861d07e218d4217812f02ee04c409d88ad006e3a2c1c28ea501c60a746c58e9c853b37f47648a1b0fb23aca097c201022a11148c880690c6a10fc217916700a208d40658e4b0532549401e861d064a0fc431b8e951542372c0978a1b1dad04be75b8eb11c8a0a7402488110f9a52fc0974a1b81da3b347658a1b1d51372e0ea8ed31dae3b2c7578e470d76136c5ba8e4f17852a866e590311da63b5c7658eaf1c8e37bc6f986bb09b606c40e68aa09b973b5c6f280e31b163b346e587d9070e3ac26f2c07f00f637aa6e5c47900ce1f6418a8007002a0e1c3cf8df11c9206c40944d8b9d223a6474b8a1b80fe379231bc201022a10fc222919100d218d4835803d142210bc8b382350532036406595250c3a0c9403a83f100a23a2c0908037070a12cc31b85d5038e39ec6fe8ecd1b161f64071ca1b1d26038c6f44d8b9bee3aea50dc0ed01c237b23ecc06708f244ea31bc1152b224e0c495873f0fb118d61008115088a46448b3806900a208d40658f3b1c96036406a803d087e0c9421186390c620f6ca1c8f25223617440c18db3068e3b42222c03d04020144034912b221a11141ed8017148d111600b8792807b10fc08a832500ea014403482b7250e3d8c31a8fcd0c6e10bc24182b70402471c222803d05123a3c7c9444584ca0ce421784830c3a0fc400b8fa11b96036c1c281df0d2a3a3c7c990f3143611147444a1b94363b6c2398edc943711dc2388ee0888b11147598eb11bda3ae475a86d18ada286a222cfb31d7e20447618785103a397c222856d1be910fe100842502f205f4368432584020c94216842502f205f421f86d185fe25149b58a10887f0804455942d0dad0c9608a820100a201a46c58423064a4b0c7cf91c7087e52ac870443f9e764bf436689fe864b04546c5842309421294100805100d240d499991c70d3210fc895910d064a0c7469690fd22ba050c92486cd0da21e4c31d87451d1e021437c85910b5949264ff91d58d4e1e4a21fc201206a46448b38235056e10fa8c8c71f1f9910fe08a90352666362c2118051238e01a44ff8793087d411e26d9114a06b0454100805111564384925946706724a7ca618eeb9cf63e7c77591c6a063075476a4d8b822a08040288069085e538c36b924922ce0aa4999863907b6471c7e68dcb1b1624ca7f5c14109e13f3617591909d8b4384760c16b12893ab627d8ec09d1f022476791c29c97419ca8c4df79c9637dc7478ec51d593ece1e98ec09e4b1bfc269c4d31e493cee32a84cd25b13ca62d481c69da33b447578ed329ba3b5a792c4d1006d2af655e8669157d38ae0208e2a9d9f0e6ca54499d859a48aa074c3db01d200da48ed1b30e864b1a14ecebb1d6641247584115840201a400b811521c20d04849942d11561b5caaa891f1f9a04c421594d8822b01a420f8017053a1e4c317871f0402251417c833902291e4e38f82010c7617ec8e1429d802e107c028820100d208d415b87932a02370c967829c8f273fac1008235056e3f3448e429d840208d415b8feb2a4a44347e69167053a4434849879302ee3fca14ec05121261b5c20f842b00d241ac8e5829901b2035430e8017123a00dc1c283b30539223e1a1837a853b3ecc1f88f29053a41a46d9899d0ba2066c2b481a5111e3c94077849b105e20c489c87c707a6549c0e98eb2911f3ecc92e882f105a20c489c881d0f8e0f4c79d888f03a6549a48ec41f14220354034906b085604c409090311239223e766888f1d9d40c64f49219033d3fae1008235056e3f6ea928f8c9f7b01fc0408fbc9f730d7489b4fb388d611bc234904696ff305c5bf937716410a767a090391da611bc077806303a60a747ec8fb923aa490a14ec1d300c603bc7e790311f660a74a3c4f299e521b0435c8feb0d821ae475d820b1fb53f3620f820102d6537a4cecdb3133a1742786d0a90682) (q (ReplayFast.packedGroup 6 0x1bdc37d8639241a1d0c2d184e70c260894010899c939f273c68189e18cca31ba4e7c6590c9a31aa4cec7d9089a122406c82630cf50d263b484f10a8a156c86f82ef0c72050c906821d006e267495383490e820d0c87e920d274a0e0c1bed0a102fd0d261a1814321be483410f84f10ab61bdc1a4837c933b437c0a1920d043e13c42ad86f7069226744e6817c933b050c1a190fd241a437c37b87690f2643844ce89cf0186031c9e49560939f050c1a190fd241a437c37b834909e2156c10f854523820df49d2817e86fb0df40be499d86860b3c15c837a8f271bec37b86fd0c824e6c5084769828635fa278c143068643f43b488b909e11da60348e0e89e3050c90690df0dfa13c402f834305de1bdc1a486390ed200dc1db879302f924ce02f8d6891570d5c1ac8a448fb319e433f82b324891e4e02f88a904491dc63318bae8ed3377452383b31c9518e617690de8c6b42d48a1462f87721564395873f0e82475a2c0c5ab09e9148e37986f50ab2433a1fbc5f7040218521cdcb1d0a6a2c62189c04f00ed09ce2a585e884a7102422c8a7e841b0c0403b417d82fa198c76c866d18d105f60be955318e105f632f8ed882b31214abc90b4822b00f4029841f071a045403b80c702ee05f41f4815907cd04561c6841f00a601a408a820d04a608c403b80bf02ba00da129c41f071a0454106825307ce035c0b481192a62511a129c41f022a0834029803d00d20f94129420d883e0e349f483e90a46146c06c8163041a08f208ac41f071a00f408a925506264fa4a3283e928b2036406b823d26be130c2a290e50a520dbc38c8f711fba39eca57827316622cd43278b328627107c029803d00d2498c129c38d078618e41f384c30a8a0564099820d002e00da0acc3c323b21d0c96283c4822b014c20f8077071a107c0298069017e031ca1983e907ce08c43188324807b0144100803d00ee05640629241022a1c7c05f806905d602748e141158402014401e815900ee03149208253022a18d2096c3f71b510456028803d00ee01a410090a101f6031c1cd80bf02b20314920862f05d60c9438f8f2504a64f5c061929f0dfe41b483383390626187406e91cd2a120cfc0bc911b214e0454aa893c90bd21cfc2c08613238e0994096866b19ee31e4368d04107fa40f2096c6d120b2412c82186c102591b4699d8c570cc64cda31ac05100ee47cc8c845818c6a3ada217d04b07fa4162189c03d00a201dc1cd80c5248218bc100831302b10c8619081631e4a56e2189c5310e3e03ec05f806905d60ce479283250dfe42a4189439b8402014401e815900ee031492080bf00d21e4a189d0670ed214ca129c051007a08047608158802327840088312839f16141b4412f80f60204702411581121bfc1cd911a81c716042439472807b00f40e780e3022a05dc0978f0d04a63d8c9c14253843e555201ec0e3040204540e790e102ee00f40a69467298604ec92588ab00a23baa0e7c0e3040201440348131039e094c06480d5006e4a1c1ed91d484a701443b891c7039e1a640718201022a04ec0988075025e01a4129803707b610bc2509323234e39ec149425381c601443b891c702ee073c45482f9019627fc943917d17c9073e02880e3040204c403a803d029a01a4129871f046646440e78363002e00dc06d83db24c1073e01e814d04020454129919104661c7c18380510ee2471c13280e305f204ec098861d02ee04bc786807507e201a44998f3b1b8600dc79283db24c21a54217863b1d1e036c8db8f93039e077c87987d9133a273c7998f311e5e382c3688ee2939f273c89181a90f5e38947168e2710324cc24e7cf051dfe3c04a9c90bb207d267679b8e2f03523c1a3ecc7d91e6e38bc8008045241d1f663ec8669156e16cc55647d9955616cc55a47cf831e4eca129c05101c6080408a8131028605dc0978075007a05340388069046a032c06c8f3b006e0f6c21784b31e1a459c886837b040208d415b822704a51dc608a869312551da69eb85e88c6b3f647e98fe91fbe3f9477d844f0ed104be0bc80e2825b082440891390f0a20bc6ae8afb1c8103a623c83d681c704bc071834301c6080408a95c1025a124417a803d029a014403480e90c6a08d406582b702fa0d1c79d86d7085e1dc431c86311e4a30a466a8bdd19fe4cec4ce44b7858a0b345a0411f8e061c1466040e981c605f425b8051023e471c3b88115025a1244217806900a2080407182f52256511c3e7909701d20f84a718265007a018c1f887d9038a0a1c14283391f7a171c11a9037053240e47a08fcf0d7203b4aed47d99cf61f647878e371c5639d23ecc0e501de384a3e7c01709a512de03480510402045409684910a6210bc07483e129c61dc439284b7038e1d0c3a085ab0da619a483440e9810a03a225bc0e30402045417a812d092214c42178051288e538c08f91c700d239ec3e784f520ce1d0c3a08087019612dc78e82928f9f39ec08a812d092214c421783e10402538c3b8872501c644ac0288069139e03a419c91670dae286a08fc725025a1244071811505ea44ac034892b2666087c3a194c7039a1f3c21784f50ee20f841ed94470fb2135408f8a1b91962af23ecce151d011f3e0be80e28ee304b424880e30402045417a805100d210bc2f494e30c7218c41ed83df288e160c3e787430e82) (ReplayFast.packedGroup 6 0x21fc443847b1cae1fc4402915b2ab60dcc15180ed14f528de2988343107b497c51b883c9c1f048c9064e05a5ea31624c6c98d1c0a2a02705c71310c645343f4889f0b5e0c241858749044e053434e94cc93332664a9a8c6886430c845404e058b3a16646204dfd8d621acc06d4df78b5239640e391cd03460602222d52f088937d602f89b093230ce44c84df38cae319a6f8c9b109dd36ae0a18daa9323050c87e406d89e601b426484c7043a085c01b46f193221bc45cd4ded85363d9a6f5c217136127e62d5814911c616047b2805f13f12b6e07a82e292ef25dc5cd835b15b537a617a89329bcb077c0e34dcf8b5647e409e85570bca160c0e34321951e14d4541401980320c82222c0190889373600c92989b97006479244d38032134a192c0190649371e00c8e8e9b8700647f54da980323cea1a4c0190691362e00c90f6828300640a04d7f80324f126bdc01924ed35d600c91c2946f006451b4d6d80323b1a445c019111534ce00c8dcc9a4700646914d2b80323a0263ec0191e2931e600c8dc697cb00647d64bcd8032370a5e1c019278d2c2600c8b0897030064a214b7f80323d123c8c0190f212dd600c9134848700641214b3380325402007c019001d2c7600c9454957b0064817474780321d1a556c0192a89291e00c8a4695570064a1e4aa1803251fa542c0192931295600c9440947700648c24137803204da51ac019287128ae00c942a94370064a144a11803250ca4ffc0192391247e00c891e93e700648aa42d180320b424f7c0191df1276e00c8fa093af006490349d1803246e24e0c01921a5225e00c8896936b006484340db8032036a24fc019093d00de00c80369363006483349a7803241aa4ccc68d0d0a2c12378c35506b229b2304c59d0b3629fa303c59d150d181638584bb05d2181c30286090de1265e21d9316931b1654542497b80624e824bbc35706aa2b9a4b6c0f70961029605288ef00ae03fa4b2c14309e5257662593d118d5256600c84d32a1600da3b1c6ff0bb700643b1436d80320514a1d40698eaa4c4200cc01900d20d14034836d0bb524ee1c383ac926b12ec82a4917843e1a6c42048bf86864492315d0071efe18ac80d47738d16535a035c759070501a603492ef0bb601ac03492b3117e1dca035c5db00320d0c035406980d2176a036c06d060523ce0a4900f0dfa55ba471c149201e1bf427748db86b247ba46ac3592785090634a867a83ef0ba4115830883e3090418140a983ee02a40f8406980d222fe1a1801880d31584034436d8ac601a2035c55700d301ac034818684831bf47b241bb8b421982069c75523a50346085806e819f11ac1e840c18ad21132037c569032501b637e84f280533e2c312902c804f05242c04019917e0ce445f8241005200641a389a6803300a400c94950482198c32b899728a2266200cc2410052245c06980d1019e01bc036806b00d2006401380c111e61ccc112865713324ae431f836d131a1a7483b945726ed0306014824100da01a4399821f0cc6265a014c029126a24ec0dd821f0182236c46a40c18182034416d86972366176a0ddc029117e238c0dd893b926a00a445f8019004e08941a3893b13b628ac4ac865f1475256634c8d7d0bb50a7614e8ed4927700a446d866313a106ee03780690ab606ea49ac93b01a20304036806912ed238e1a389da91b7156c4ac48d58cd2275a462c55b0c9f438c37e900e805300a409d806b00d225740c04029926a01bc035893b0052238c4b2896d11b623142a792c31a66193c46a496d92da14c445f80d1018201b4035806903020bec4bbc2e30e6525b6069835d15ee221c402837292cb176c014853511c624ec2b08f9701a2033c1b68fce91c700a449d8935117e034c035806911c60d744ae859d0302048c17d89650a6a49946c9496593de01bc0359203258616bc699914b2aae2586341861491c70b3446d4029927624d445f8029068e258406988e3117e090406880c100de01b4035806905c608b478c8ea11ede35b40f585db12ca05ec17d8f731e921404912954e92cb15840c0496194760b340694029927622fc06880c100da01a4171802905f61cca014c0290a623bca014c8bf00520d1c51a402989ae034c037806912ba10d41cf85db27b627047a6802911c628ec34385f106ba34cc9aa89f292bb15842ed493b8bb615844b049358bb615844ae893b12c219a449a496180de01a49f3495d868e22fa4acc06900d6050c0c046078c0e487a45fd3ff00da01a47318f750492363a3ecc1d503dd1dce6958123048201ac0348187027614c42a588bf131a16744d887731b2509c60a482712add15262ce941081a7176c3ec895901a625942a3854881a725642b089770fb2034c4bd87090e4e21fc41c895900de01a432d843512da0e7c1dc895d136a25824b8c29d1da5034e35b895901a60344037806d27b6157c4b886b50d3e41343128fa692ef27fc4bb897a93ff1f64298854912ca256403780690a6a258432d8435077225b24cec14311f925de3ec895927b6194c4b8454980de01ac96189770a9225ea4bbcd330c9e25c23ecc9770bb6256425280690ac24ee23b4c5a71ae918e61ab835914a513c684c867a89cf1a0c3ec434986921da486f82ef0dfa18e40a1920d0686139c279805f006e52846b444e7869213c40a190df0dfa))) (q (ReplayFast.packedGroup 6 0x26964d28663196d26963319314893f1c7c1f08163093e26923e8c35b15bd17ee17585fb02861f424ffca7513fd17ee53085fb0d3a2d6483b45fb85d61c7c5d38231175217ec04e863a9753005c6ba4ba785d61c7c00b863f0c7a02742fe8d7497371d543a185d50da52d8e00b85fb1ae92d7e1c6934296b736d40c04b598cda198c540cc4f0a6a311253fc35d148129ee1b681cc94c3298438f80171a6529d6ab584ee94c319b47244a578eaa0dcc15e8d8c948b1d0c3a086d49487362c2794a378d5a0f7c31f49b983ce036a4d2c54f0caa4b8c96184cb0c763e3c6e949978222068244ec48f055a036a178c6630e4a5554392860505e205f424fc163002e19541f086f925c652cc2e185c10466036c24f807529b50bc639282f12aa91db6347907c85e319a41788605067a2f843b68cd9253e2b0c392801702fa1d642b088fd19d616cc41cc35914850bc6392817d0cd230b466c929f1586181400b883905e233ac2d9889d17c120e65618cbf0a6a1674827887f1072364c4bbc123128924c6162917a91fb16842f585e50b7e127a3b6c36104661db41bd48ab8b321f3a44ec35d14850bc62b084c511fa45bc17887e7876605023eec59d0b2a2ac23b6c71f05560ab43b647db846252ca3ebc69d20ed1dc60ae81848ed70d8c06d46f18d1e326a304c6890592561a303c2eb128a0ce444b82fc8c0b19a467b457b8cd232fa266c35d2ac507262668bc2835b05f40c68b67035a31946358bb503920c862d3866083932a3c62581c9037631720e4c35905d21c0c389818f097a456c3f987f710d2214c2f781c91dd106b60c681ad18c907264cb8c6e835b06b40be8343039106b60c68c65031a31ac0be87550af62fe45da83550e062d9c38981ad0a62181c5478e2b18ba1684190859d0c09181e3aa8bb517f20d545b387130b520c847128dcf18950c86a5d914c835b0634635857b17f22ed41aa870316ce26944d481ad151e38ac1908c5d0c0b38dc625457b8d1630fa190c59d06aa1c0c3898e2b1f724224ac9876b229a07a40f5829f08f620ec9da93d1252906b6720817c831b06b41a4818c84d7169c135430d8a7e24c2135c53f0bc90636186817d035a25dc0c683210ee209ac62f85330c0e0ba4298870d0e0215ec3f4889f06160c2432490f10e9205341138c610b5e1a748569595242a4d4a2bdce472a0909ae19087710cc609aa281c5a11ded09ae1ac8701188a167429a8c4f04d6456c61c87f90e7a1a3c7b48b00864314c43808a81151229841908a8705d229fc304868b0c922a2c7058f6911550636186870d035a25dc0be86b7209e21fc43e87f10fce15ec3b882e914d20d6483b8e570612456caad818d0c0a317c28186078c0e310a281c1fd08f6076c38687011cbe53543fd87d70bde44cc43a850302a51816827887f0fe20d64aad825522b6063c0c582e910fa1f9c386830914d241dc23d8e5703b616bc83987010de218142d0858b097221d434886e48c0b0d64380898d1882397c30294d50b7621843ee46f186b2311470295630b421a0c77b457ba09e21fc5448a6120ee1a744e68a81115629143048ccc861b05f40d6897716c20d2452b8b5b0b3a1c245a189b916b614d47098b5d0c922d8c38e8dde835b25dc0be81ad1c920c3438686f10e02227429887db0a62198c2d38755151217942d7857b1486316426293348fb7169c3aa86f1175e29842f285af0fb62e9a44ec89b04b716bc12d430d8de22d8452b8b5f061a14c438487010eaa169c2f28b590b5e1f6e345859f22990c3644d85af16be096e2ab87550b4e17920d6c97702fa06b47278e490a621bc412d866305d231145fa8535189e09ac8ad87f30fe21fac881426b8316529c702425b8de22ebc5d48b9b14c216746f087550e02218c844914b113e0af42d792e10bca1a743a186d4835b25dc3788a370e1a1f6c393887f10fa221c3f888390fce201444d907708f62eb4174915b2ab6395c186830900fa075c08581fd054209ac12d902514f60dcc0d381ad1a62364c621425b8e1a1c9c43f870114ea2fb4666860504b6227494d47db946e1c34378904f113641dc43f887d110e11ec3f887e7100a3914174915b2ab6395c186830903ae07f4150826b17e2409453d837303d606b49218ccd0fb6096a5f8c18b0e0229b45f6818f0b3a2fc430294a717dd09ae8278887100a226c83b847b10fe31145448bf52ac640941b9826b03d64482722c6f1175e2ea453095631bc31a2c5d34a3796c22d0c52b8b5b0e1216744dcce451bc107262d4806b224a22a452781e703be26e40e48ffb230125de0be8977146e14c409d8343241a22a479a8188946f05f44bb8a370ee20ba472b814d02760d0c90688a91e6a05fa51bca3716bd397e1ab8ccc946f25dc7278771146e0ba472b814d02760d0c906837d00d5393e3318b609c97112c33c4c5798ae16cc626497792ee39263318c5e9c8f1a2c61b49778ee205f472389771c9129ee1748af714d229ec83a49778b521d5480489769c9316a43aa813b038e062c8ad87f30ff22204452904f21fe14c4a5d4e4782fa39045af4e458d162d62720c7550b52403271bc99d18c938be839914f21e216bc8ad8e2d8316399a6fbc5571bed38ae0c785991271389ea9294929c4b166c61f4e138a624d5c5ae85a1294e16f46c085271c220e542964a7ba04a) (q (ReplayFast.packedGroup 6 0x1c2c3868b7a94370624087818680db16ac0a4806d07760ecc50d821713623a4a74cc14306053a5e37e86f72436512a74ac63f255618f46dd93ec9d27156c277855b243a0502748c423007a18fa747c3431151324e0988302952b12a416c95208fcf324c3f3492f952a24ba745d315196d3a2637d82ed05de330e48f8f9e97bf198c32b8bde925f24bc54f4c5d98ba330c53b4a7f8cc629fa740c8ad05fd39d61ab8b9e9ce70eec1d98a3496d32da42cd8b709cc739ac1bf81e70a5d051617e8305028a28d21b6c36d0605397e1b68a3505fd395e0f381e30a59394e3928663152a43142cf8a9e952b16742cd8a9493c7050c4f14e4f8e021c2486a4e498cc62e1a4d3d375134d391e1a18e458eae0e0a375c13f14691836375860c9abf1c746af4e379802167c53b4e2594b6167c5b54bc38f26057c5e1431182be0c425b1cb630521384e2d391049c17086c4d848e38b560524a5088e309de13244da4e05987a167c5464d3d80320636392818c952f34f454b8597156934f62cf8599191910062008d9e8047008c69e4df39dce52146cb4deb81ee4c1a6d3c141113135b655885971529330e1af8af2991316646444ca78a6e14e46534c9386aa0d6c5704c6d8eaa1b5261dcbcd0c792c4e3928b098cda0632521c017131b1e4c1f18a3490db08c4196477180ae016c0e6453f8d121a1c589433da81a3842178cc930b3632e2119d379197500664c880190ee214fc11982f1002e374494f8561043e52ac4c68683067a19a432b8cc310da33746d38c9e931b1dc41788dd10446086c00c853f002e374c0198d748ee30bc434982f10be23744111821b06721c7c1198613131a15846e98c7702621dc24c6c66905e200641198a430be2184c1cf871f1ba2086c17580170446372c94f866d131a3124a088c529487374419c854b02c62c246e4433d8e861cfc19e85e780d60dfc2f289d70bd508ce11980190bcd248e34d941e8d5f195c59e42df81aa030c16f45e78cd2195c67d45df802e26d229fc66d0e4a3d4c32b8c6c89e7005c251c31d1ba108ce178869305e217c438f8017258a184c175909b0639059e23f84831eb9006617880191fae3d8c1da86ae803300641788697002e30ec2d394c50466059ca5781411ad9059e00c875505e21a5c0b386d30d3a30ec2d385e70bd616bc29885de87cb16fc2f34233803a0efc11985fa82cf0064178922309221a5c61d94c50b4e005c0b383e5073e184c37c85f7028213ca1f2c701124508cea6280170c261be43798a4282cf128c2558697298a005c38f933326ca17c402f823301b60f94261853f02cd30ee61d82f1043e30ec17886971bc3186c30a94270df601749084c3ba9060bc2491c66d0cae2c0c61d8923151531fe25584a31e2531e62f99422849f14d463f401998f20bc4127801892eb492c4ba4dd3802e374a127c697002e0ce46f082230436093c7cf83b5148d378619c86150602093a6e9c91f157a184a6e7c3b9268d364e354924c9b1b195c5ec4ccd8cae32e2127c017049e057455e4c7985e2006434b892b076a4d94357c017063908ce38f86af046618f263bc41f007a49e20c2d41303092a7697d8a9c80330064336948a96c74c1c1494b09807a061a127c6fb049d2a161a485668bf7005c30d8615077e2af2127c6f3049d0cd609889b4863b086c6ba424f8662093c19743118bea4652127c3f728cd006639282f10d2e4ccc9b2824f00be17c438f80170bf6017c2f8871f002e4d7c1e191e10ace0e3493c803d1f7e429c00c83110309093e38f82f10be24ccc9b2805f0d2e005c0b1824f298a130c2a29119150a28449ce81e70639093e0b1872505e2093c999936500be1a5c1e191e1267a0f8c11991cb283652e46e9431d82c61c7c8b98c790669093e999936500be17c438f8697002e093c18e85fba98a0f969a282310bf50c76999936500be1a5c00b91e121922dfa127d33326ca017c38f8697002e0cf45848231007a093ca6295af006d093e9b2833d0e3e005c999805f161217c41f287570d2e0f0c8f083e323ea0c748638ddb05b2429c127431d9eaa2d8c2e6831d1ca531761ad835d14991f9e579835717411ab62ad92190fce45ba24fc01719990bc61788c5d093e2ea42b084a518ee1a7435687090cc6195c6158bdf06aa1d24452880514ad333634c82d10db931de24f8ba905e23174348806895b3195c6744a7f8cae30aa520ca4114fe0d641af8ad8973700d40108224925f167c63b46ad925e0d8c62e82f1093e2ea419b84a527ca1ab46d9848f173531be99b8ce298bb127c62cc663188124be1788757125d311632b8c989883195c67a4bf1806a098a5d4c6630cda37ca5d3c183030e013c9754b63895e03f41bd46ad8eae005c4e083828c7713142d191310222163a1f2c6ad07ca18ea4f6d49f0d4e27b44e6908096b3030c9cc49a58d221a9c369449f9322127a47ec7a51bd51f5e26286fe8bf726c458e449f8bf60bc424f87d716b2079c00b88fd0d5a269247ecb5903ce23f41ef8b63146d23f600b88fd04662e9a5acc33905d61c7c00b8fcd065a07941198b5911fa1ab45b149a58d5e23f62e785d10eaa158447e47d785e217ec24f89a517520bc42fd849f134a1f5c5d34ba996b21f5c5b1c2310e3e2d8c31d4b5984620f6c5d444a1894212a406d49a5a64e2692530d1bd0659) (ReplayFast.packedGroup 6 0x94e72382d305b20b5409380db06922aac3ab8343013a3c7c0f381df04a656dc2d691d3004706b41e0802284a70d0c04e875705aa0b4c09382d901b655e473186f705fa016c09883c70046094a6e0ceff227d36bea4f88289557391c16c8343013a3d546d784af286211f41a485ad155656da6dbd211043e1becabd42a98552486a6d7d20b095936b61af8d99811a51326cbc38d2179353e6a78419081a104c6d64a859b6e37147cc4a298bf2072696681c9006d27b62fc8a28813b27b41a18efb068627b404e8a8500d64284a0e4a85813a2a1409d834313da542418282ff21420bbc1bd95c703053646a81836e8703114480a838093db02746c8875313d936466c8809d150a1d644f64d919b120272693cd270782255c7ee81490c9e37d42774d89868645fa6acc47f0969353e6d7840908223702693c5ab078127b609d8f0c813b0d2404e49218d4e4c5c713949e922f08543b6488f895a3b72441c9171add1a068a383828ccf3b740d6462592423662278d0b526861a02217c42f0c461894805442f9ef218847c1409d813a10bc3ab83431e7510be04e83431e4a3cd41a1926900a247043a08759017e03ec5ac85670a6605f47b1821b148e00cc1c68959111e10bc77586672675094ea4181ac813b13c404e91631e8a3f5c37b89ed139d02762788f41026204fc1a187570d2222a41c1837f05b2027412986a90d9a1a9c1f69233110602241e387911ec6008c1b181ac910736246aa86010449094e7a480871cf2176c9ca409d89e21d5c1a1837f0706451c16c8f4105f204c409f900d00360cfc77088b11d62382437988831e6e1b3404e879103be48cc6c483c71e7e36446ac8d4f1a4e365c0d482529e6f1a4436994b50cf1286e73c8f4889e313c450d8fd702f9286e2788f44922f3de41ff8f7c813b027491a488f98ae4062159c2b304c513c61a18f5309e2062450d818705f23d341c1888f06f61cfc193817d2b5a245c8f08f369ea713c42b3806b1e9b48cc7a685f30d2624946aa4f4d89e205f27a4c67b0cfa02242ed4a21804606b2278c345116222d419f86f30ea60d145108f491db63b8c919869509e13d261a28753070536be82084171b5d3d161a295b311613d063ab8f0d86863c341bf409da68618cc04e4f3f84923de478d8ea31f023df42838e3e9e7749a47924f3780b6081437f8d8b0bea0892704d5c71c1109b67a58e1704da3d9a79ac3431df53ace1ac8eb29e670d0c76e4f3186865424175951d02de0cc2758d167221a4742447c34300d6223c2b38eb09e5f0aaca99836e9e4b3edc78cc305009e3c5603b80c5018603e41b7888e9e1f027485b9116878f2ccc1c7821b078d3bee3a992691df53c3617f8ed302fd001601d803900093c1607381f49dff017402f83049df7462c0bc83049df312042f249a78df21bd44d34edd9dba105c2048d909de7336c2d98cec9dcf49cc77392bf1b2d36666cc8ffe9dc30d0c035875920e2158c8c490a11dc13bae66985b319c93b9e94b83f31b213b8e06c90829dc30d0c75888be9b3336641fc90069dbb365c2088ffc9db70e0c8d0837e9d03165c2cf8aae9963302429a8c128fbb1f746588599153d2a4e2cc8597152539d68088bcd1639150e872854288cb06c42324caba39a35ba555cd951d011f4610f8aaa8a17142c1aa87d0994f08b46744135827639640e38bc1026a565a624c5a90276396462481c68273050c09c4af18b4e050c9f78af09893531c9f84b0f995614dc6244a818b362c3a445cca7150104e644588c3043e04e490894a1077e28d209ac13b0b5207342b0813495e316a42ab858126a22d6a31bc63709ea085c0f84135830204d4a6345438b5204f42ab8543038e16045e083bf26a25292285ce7515e104d6461821f026a484437d82ed123e142a697c5a11a5d24ce13889329db30954aad4ed7946a0bf2590c2c516413a361638aec84e309c43c583b714a931f61db8a34926750940a4893304e12aae461869b0c2a1bec3d2d381155504e609c8c7d0a161bec3d24ba981be3a321f2c5a107c9233e1aa88ce939f2ea44e740f181e246a276ac0df25093b2e0778eca9c7f039c71f4a2b9456382e3c58e0a91c71e2c47146ad917a1ab2272c1df033d09ce2e1827287230e44272412f80fa04ba08fc701023d3b4e18f93a497171c445c54d338e3a34ca726c4691c9905b638c816c8f97167c3e541ab83be06aa4d5c48f13553a360228e8c9da30764a874ecd83aa4402153c1d5054d17863aa85e09d9711ac948476781021d9a763c2eb28d12bfe57f8b349117230c4454c7d918631f2556d5ad1559295652a814495ff2bfc58c4a2b8f1628aa762d09b1d8701741e44d51a4ae13d61dd83b3028226c46a844ed89da13d426381409d830d0c48b46af8cd21aba75fc66317c12b862a3931a93d326c44f44a6795720d7c5974a4d949a299c1af8ae0949b0d5c1ac8a4c9d773aec533835d17413aee1aa835914ed3a962a38ea49337266c2ad81430e86481275cc5af2635382e0a488f32ade088c7054eb783ce293a172c28705c93ad63318cd89d6712fc2d991ee9d63061c50d95c69d5f005c6b64dd78446375a6b6c79307b628d2563c669158d32266b6859f19113aa63ac85ea9d4b132c2de931a958f195c5634ea186b238aa74ec0190cc62e42749c663197f32fc29a8cd88e17)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a4a532ca65176d38c6353949f262e549463ed0970c7d25ee1e083a71eb11d8e4bd8c288da3047c1b382dd0da237947a89089042a2be226acf8d2286098c06c924c89a3023453e414b86061c8c26a814b1fae04fc3b184d118f925ee7ce9445148225ea63ec2fd0e463b140bd81771c62273a0a5c14b0bb61f5a4bdcb35058a397a26ac97b06061c8c74c9555027e176c26a497b86061c8c0a18c7c89ab1bfc26a897b23fa0a2263ec6930be631f2763c33102de2512758cabd1b9539b634b91b29cd715148294e6394a608545624e5f823e42246144de5896e30d425b8de484ef0d6c13b8e55a78251c2725c131027e00da13cc2c704f1391e2d281970f59382632f8cf291e7028492388f29beb4e2c09d8343241a0bbc1c1837f1eb640526f9cc950d0e3242479c05711e51fbe1aa87ee9bd31c145024de5858e2be25e9c22d17a5375e5f4865f17c535b66b68ab70b2e2a626b6c59f0b32323a30dcdd71ad90b5616a86990046087c92989231d56186a11cc23921c255f26f1ce732a313716572821517c536be10d8cc3957a330a6a7c2c70ed9286e6f18a1a962f353c58b868716811bc60e686f1038d35466a88a7d06b22e9263ecc7d0c3121ce43984e0837316640dc495d9592167c65043a7874e2572432c70310c9027604e8ca29b23014c5504d89963631ec0468aa2878f097c1e34d5186ba0d5453545ff8cf619f42ff844c9a9f1a3c3448ca29a47504c01b4c9599ee1a2c64a4c7f876e050263ed09b1cd92c3e3c8867a917b3d2404385db1c9600da12cc8bd243209640a04539961e14d429c8c529877123c8df46f180b21bc25b1c59b177d2ce615e933e962b1a2c39e4b118d4e14562fc936685cb0b9457c82e50a292aae38992a49487169482b4a2186aa218c39e87ff0ff24c0a368cb3b1a0a281461746678da2199a4d8cb750cf918ee01a863a91d706642c542d382960b4a0e4c6010391230ea1a92c091730efc63e48b18bf24f2c918867e8393176c0e480871e911efe3df888f89a6162a378c1cd0142030c1b446d186ae0d6c5d2466f81b24bc2333cae506aa2be2271c6230c423e121f1c2d907c6341226cc87909c6487c43384d88393176c339866f0196072231dc5ff05110b8615682e08c731c4c3a492671141179662f959b19f117063aa90d5229a1a742d78a450bc914561ae8a52825b40ec09686d087c71a143458ca2878f56ac14843a7878e33041d183a719390f1e1d283a718f50e0682e8c6486f7157427783778e821cba1b7d3e121a90b961af835b14f90b66343868519390b4e4d88d50859f40cc6d283ff20510a2634892e50cf10966225863a839317fc7a490b70d6902761d48cc6805b00b434486870d0a2c42016c02d0de22ce2016c68b0d1a2c52011c34300460274016950300a300f46e4402d804600b40288f14805b3c64011c023253e00b2011c02d06860274011854b1079008e0168343039222a4011821f2839008e04e90dd005a0d0c04e8349027636240bf8517095a008a129c145042e087472f41c9824e00b41a181c914aa0084019825906f60e0c3a0813b070237941294259824e00b41a181c914aa008409d941d02fe0b9480b41c9839200b41a1809d027650740bf837b070611440b0805704a70dbc06280a0839300b49c5825903922e6c093802d06861d5c17c8a3500ae094c771837e84a71d5c4e0837706fd0726016938b04b202740e490dd035907260e482f91bd21bdc129828885530d5c896945a85130d0c4588a2084b351f4016c259005a0d0c04e854b1ec10966016834300d6096416a812705b20b4c0168759068602741bf854b030e31fc78985c10bd10966016834300d60d0c04e802d04b20aa41e3821f0eb20a244b983c106fe06b47978edc855300b43ac8343070600b41e3834305fa027412c82cf055205f493f88c30a96370472b8d90878f0d0c016837d8eb23b6a154c8bf00590a3e4758a28851718e48a08a6a84a7094c6a741c9a69a518a016c02d2a060274a55809d005a0bac6ea95092a064efc6e481310402005c01b402d813a4374016834303920a2c17f88b9051e3704447940e851f0aa4a07428b851607240168349051e016c09889cf043e4d3484c837d078e450a1becf63139d0a3e1a1828e83930d0c0e482ff0f260624129c343013a145c0bf41c9851600b404e837d0be2094c02d82f90436087c92d81c884a70df41a48343013a0bf49b4825329a10df61a481ad078200b42568f32851f0bf44c082ed22d90a2e1a1828b060a0df41a1828b05fe0c141a4802d013a0a3c1118a42851f12b41e08666851700b41458343051e0df687093f8855312b46f9428f868605f49b9884085170d0c04e8131027e0a2c17c828f010e02fc093937316c50a3e5e681c904024fe2145c13f05fa0bb41458a47010e020c147812685170bf404e825387c61e4a016c09d21ba0d0c04e8e4705aa094ca818dd505d61c84154828b005a1c84a818f6122e2348c798402d805a08949998ec685531c8417584c31caa08142f9822484a71d5c1a1837f04a6035c5278e4684a7391c16a812705b20b4c1a180db1cd6094c1be830484a70d0c78f82531c8e0b4c16c82d5024e036c1a48aab0eae02740f381df1b5e56dc2d691d30d8e06b41e08d4f0a2a143409f8131055230ec4e74dafaaf20e546d790bd2a7d) (ReplayFast.packedGroup 6 0xe8c39282730e163c5c298870125aa005c0f5817d0af613441b781f10d3a3b9416943a38c2e3f5c331814b017a38dc00c870110c621fc609934f0cd214dc53f8c2d0bc62fd20f5d26d0d6e07ac34883a284e71c04431889f0ffe2dec0f5837325c21aec66c4259a6960c2a0a5cdd1029505ee21d82550cfd052e34380bd029609640bd861706ce3f5c331870b0e722e1c13987270a623a2c0a186a924321ff463792ca84e71ce444388050d5109663318fd702f61c2c34182730e4e14c41d18259197e050c0f842598a621a0c39c8d7d04b10e8e5bd8b910a6a35f45b942738d0621fc43e88870fe241cc402874b07464c0c5f0875504e50e8e5bd8b910b6634bc5c142738d061ce443e888720e620143a48b3906e5096644584a500d2295c34e8ae88297185c7eb86630d0e1a0c616814b1afa30920a5c6171fae198c3438c2d017a304c53b8683181232c42a490770746309434e806917e902f6520814b1ba2198c7eb825902f602f4709932a84b33f5c331892f02f602f630b8fd70cc61a5475d88e7057a02f41488e7b2a4a1cca0a5c2731b563f5c3318a410e72185c139814b1c260d9c24f86a90ffa41cc40087eb11021ffc3f88709166e37cc82787490a621a7477282591c622f7c8ad8a07031e188c674449f8cda195c54486d1158109ce6e882730e721c9452086630c2e3f5c24f83670d5220043fe888120e6413c38484cb0bca31643a486f926dd1aa61b982bd017a09341288e7b1acd132e39288010ffa2204839904f21fe14c42f28eb918b1127e3318fd7138109ce6e886870d061c9452086631fae2c24265817b04e633ac0be8b91177655540c7851528be1a74555427389961d5471889cf094a01a413986a9093d05ee00b817a8997132c2de890b0bf22b8445e490baaaa17dc4e7414b8e4a242c0a54bcd8cd22f8259bc6631fae2e1a584c6631fae2b0c33686571512178c5604a419ba2185c7eb86630e4a195c61585f913f319a46168b11117927b61d484e093c7023448844e784aa418a0f5c70d1e2e14c438088630ffe139c1b941e98e023ee484481e903d6393c8a5829f08f642aa158c69101aa0ac458749c199221a3c59749178d0a325245cc2c7122d17160b085c48f7f16943df462f8d2622e22fbc7550bed0f963ac83e48a47148c317497ba7e63a524b2c3551e55258607795da92b30e2472643118be20c4248ec8e313f123de30c895891df129448e48b981b242ba30bc6171fae1c94a8183430fda22a4aaa406b868601aa3f6c023241a458c09f8eae8ec71a544b94617aa06185a368c3e10f2627b22a3c3e10a8e472a322c29f27d517162e29202894f129ca904619810a02242c64617824e1c94906813b029517de25285a12b5104f609e8df68bc33be42f545c18d1e323225dc4c30a8a370a223c5f30d2619fc6c98f8c887303643f641478b56051c0e6436d871e450a181c59f08c50bb60af872285171bec2fa85f706d9066e3aa8a3282f71c940a5c14b1fae066c01186630cae19a4526828b02f60bb4177c349125d0bb6011870105da2c4428a8b9115861a74ac942edaaaa2b045c78cf50eae403471585a119d105ee0bd802c85172f7c5888be08337066c3368663031a32244f1892e8337066c3848a410e0222343369073031a1d2434e85150b8229fa0cdc02d0cda198c32b818d02f72c4459b868f1931052e0cd82ef0606052c0bd828b023e51147ce8893107e10e439e877500464f8417686fb0dee0b9c90683df1c962afc5c694072b260c2467e869d044e191221ccf9d17c62f145e78bbd075212ec70784e085ef16842c5417b9f3a0a2ca22811f27c2435434e914d0b5e0d9c368876302f63e74145811f288a1cf43fc82e707820e9c4bd8fed1cc60bdc7378dc5069a069c79c430385de066c0a582e70dfa0c0c6b6899d265d0c0ea2293e10516050ca6783030e0633e2181c73d229a2f743fc85af267638b41a642ef82960bbc17686fb0606008c48f86168607066c21c814b0df625841b386fb1f3a0c0c34b861911de17849f086fb0d2e186417682e7088d17863828d891a1d111e145873d21aa1fe434e8f8d09aa09540dd834b17b90c0e1b3828b014a0c0a21cc14b0df61bf445c86190e8625921efc343004601ac45f837d05133adc993419b89a2066c906813f02960bb472580231fae1bec7578343004655543ab8289201a112c2238e450b5a3c7c4e084a503ce36ca0cdc14b1fae13442f086fd0dee1bec21c8a41117a1e4c1ed83df1ca61c2438082ef0df61bf48a690d50b5e1a74a258e972a4a035433d922703361d0c2c548bd924205f22f1c6910d4e01a22f0c6fd0dee1bec21c8a410e12555c53f85c10b26198498445c1aaae1c0493688e70a623164273c2bd0b8110e62f084e7005a10e4a4f45e191ee195c622868f166d13467eb814b16121bf46f14439aa4a5712181c2dd1bca2c5c68f90891c3e2be42688c048297324c0a5417783b6178a0a5c3031d32052c8b18fd7288a3e7414586d127c2511408f83671f3a0a2c1b7914d0d3a16bc3b1817702f7158425285e082ef0f041d38fed02f605dc1e081ad074e408c20c8d9c82973a64181814b027e2f347eb8e5322c604fc7eb8e5f293e549498b86a70d223a4c71882fd117a112c0bd817726f63b0c21c93130e653a4e4908e5f948200b43848f170cd2)) (q (ReplayFast.packedGroup 6 0x14463458c3c89e3158c1a390c289531c642a88730894b1c4c184941721e10ade2f88717268a4a1c06c82b707ce4b4a02bc05718a212943268c4e894b12a4011805718a21294520823916ba08b41b38f74894b008c5f7805718a22bf41ad82c5094a2d7446c8baa894b015c628865318a6442425244a980ae31441a384a58cae31521c8c7171a950896175871f0be20cec7db872d0436088c7df873f1b96184c1c8938480af015c62a8717068e1cb43a88c4c80af015c3348c5280af1a9c02b802317de129457e8225036e313c346821504ee0954a4f84a8844b31542fc86691242314a02bc0570032315202bc2eb0e3e17e437f8023131e0cec884851118a62bf455582dd0d1206dc62782151e9e13c402b8224836f18d496940579a3a008c5f7805b20f2015c7308a831c3a2eac0db958689e317e401a9339040613c2288c33b0bf21c7c87e8ee50dd6466402d8d228953197c62944a58d2a17e4ac88e271cd1128e37e90e6800b0ffc002431d951230b41638af286330b1459542ed8b5e0bda16dc0890d2e056c1ce82ed089a3d8c7eb80d9018e035c244844711ce1b5c140875705b50bb634b815b05da1b5c33886150d4e242c34b815b05da1b5c33886151f3e017c1ce86a7218e1d3c04484a3063a0c642628e6704362e044da81410e461484a644319863a128c34b839d02b60bb436b867109121aac353831901121a5c30a8f9f00be0f0c863874f0e8234ac5c089b50b161c8c82885110a3a1d1c03a8436863b1a5c0ad82ed0dae19c430a8089073a0c72251c15b05da1b5c34b839d0ce2185425180890639128e18c815b05da431c3a0874f0946488c36b8697073a1a9c33886151f3e161c1028723124a355c2a285268947056c17686d70d2e0e743388089094606643c880751929128e34b89b50c2912861108219006d0016002807285db3f5c91982ed0afe1b1c7c642ed8d2e17cc30a85f305d90c6e54e8abe85db056c25086cb0d2e0e744d292a9124a1b1c2be8f9f00be0224251803117023a241768e4b29910bb608782ff06360d1c17644a3811226d2250c6970be6523a18cc15b0d2e1d5436984890ce23e7c0cd924c855f1a5c0cd415b81121a5c23e85f31ec63f5c157924d071e056c2528755095634dc2bc8e6716ea06644da415b9ec60e3c04484a3011211f42f98fd71ec649341c7805f02b634ac5c0415b863212a42f98f631fae11f492682af0dea1b2410d841b1cee1bd4213847d249a022459988eb0b161d042bc84a102b614b4a64872305f60cca475c199022e128429685790e9e1c8a364d167040241845998903293e1d04475932286331a5c7b18fd708fa493415785f31a6e2b8425784c51cce03ec10286c904022ccc0888117250e0c640bf46c98d2e11f47b1924d0be634dc2d189ef0d923e324f7c9ef0d2e3d8c044838f25b635d24f7c6971ec60e3c23e85f31fae493469b84c5055e399c10290bd1cee168c4f787230aba086c4ff49ef9fae086c34b85f31ec611f49268d37071e168c0448da6840b1bfc102811d16650abe7b18fd700be02241c785f3192627bca4b80e3055e14445c049ef8eaa15e44f742af88fa3d8c92686970be60abc69b92191ec61a5c2f982af1a6e261c3648f63011217cc34b867b25b631fa157cc93155a3d8c2f980890d2e10a425484a1161e0abc64a4c939ec6261c64986c98d92474a64acc9504a209247b64c959b0a091c6b84c9381aa3f5c2f986970cf6087c918445781de07bc24d849503ea0d74343845705864222648c067010211c489e46f186b64b9a1edc3db0f2516062d59219279a160426486f0988b377c38f8e308ce719cc73c805700b6114461c4c3b8cc64f3a339c6731876021c1018f63123e5184723908e8ce7080c91986730dad30ee61c874124461dc473c4c398406098c91986ab20091bb637684e70dc92f86382915097bf1c1499048719aa621c2146d573051a42525ddc469089e22525c3c3f322d526b6897880f0a0e11dc4d68d9a967300fc039959d01ce3c8259bc0d5166d0a76a2b829c966f030c1714b219b3e0fec6d14aab95563a3460b4277858a09da584c0d9233d2bc68fe844c95d3030c6ca4ae1818a3f12555c2cd16412a4e24186b4947f3de423b8f809417282c51f4a89858a43d2540cc3f14ff2a3c5838a57858a1db2520c21f1f6d279e3e78be28543121c2e641fd83fa0a8489049cd87725172354c2b50d51059639081649383167c64e49758d2646ba339c6730cea4a02485c20112e919560118dd50caa45c247bd3730525239e34887910da5222e2b2802286630bac1988fcc89b31c0c26c416585e6059243eca8116310e061c08cfe8e673a04399424f849e31d2399ca93190d19560b186551b5208c47d241478136051a375c6951d9e39a2368cecf262d0cc688383308d530dac4f345e58b36301a2bdc9cf0a9317e44904537a1ca2bc2268cc3b0cf1132e3ab8df4893f1d646fa43a38b4a4ff447b437fa23a0dfa1b7d1630dd64832169c807237509ce353949f0eae1a440f8d2330da907ae35389cc82973f5c33180bd19223f5c33180bd0cd2195c3368c9b1932178c61c40bd8032198c7eb81f103d64cac0a580bd0e0249b443185311d16227c0a18b8721e2486463741f18c2e3f5c3318eba83d700643318fd703d624bc4ce8c8883d73f5c33180bd0296) (q (ReplayFast.packedGroup 6 0x3df414f829b1eea3e0c7b387fb1c2e114c4e38f4b040613947bb805f04a235bc43582d51e3513966c38fd50ad215b40d284e51ddd21ae06380bf071a107c01b83e9217a18b4a0947fb81e64fda3ccc3fd01fa3df406e849508a6385c07a925d1ed5002e07e8f7d1f0211b40058e1701e603d47b586431ade3c6c07e8f7d07fa037439dc061105e20ac3be82a7000201ca321c3fd01fa49747be400b81fa3df47c0846d07fa0374063807b00163a8c03181db10361e644158861092a11642298f771ef6425c2b485bb09ee13f4221cedf1efd002e78d807b01fa3df47c0846d0c8613dc39d8807054e002c3fd8f7b08a6110a3fdc0611ade01d485a473b87fa03f47be80dd0ef220ac24a845908a63ddc7bd90b5083e54dc6b746439f02075403d80fd1efa11b41fe80dd0c86206c9da882b0ad2125422987fa8c870ff407e80611ade01d44c589930a2e17a21fec0fd1efa0ff42098f7e8a1b396c204c4471ef50ff61f880fd1efa031c05f83fd082e10246b78f7701f203cc029838d1dbe4a4c7b58e171e360fa427b85170a1a3e0436081d51d46018c321829f1f0618b458e873a8c8703f47be846d00f6037432193b508a615a43fdd0971ef51cee8878f748e6306c474d94e087fb03f47be83fd1ef11cae8c381d30dd305cc75145e59a8a05e472d44dda7ee3daa228c4e9071a5342223c1a503523bbc0888d7287ef22b477743839a7e3dd2190d3591add0bc62c281a281fb03ec6b780fd04a23daa16acd451cb509fe1fb936a84671c0c342888c84330d1c7e141cb8e9e142207fc0ff0396084c10a8fd7279d072e07f823304320b1413293090b261cdc39d929f16d20dcc13b87ff04aa1f843f8827f0116111c46c945f05e2062ca4f81cb05ba0d9c7a882fb1f8508ce19082330cd20b52190c2d50b2651d461d42d5a9124c243a98df484430d1445a40ff81fe21f42c982210ea63c8c9e795b1064103fe07f887d0443522498486630fa24f3a07fc87d26ba0b5407f42198bca2ffa07fc23306424f3c34d80ff1256194c17840ff81fe2da419093cf295e164c70a82330432247c33594b684331c4c984873b27fa16bc1c140ff86424f3c2c993091c2a0bac38d94af1e4613740cb82191d62026c07f805d08a1086610c82211d61137638d8fd704323f9c2f98dca888f2d8c5db4383a8061cdc39d8bff17c2301a190c65f04650b5643e85932b610a2e38b872a84f7111c7b1426797ce0b546198a3904ce084c13d8ac906422cfc10a8d0314560a2c66294870e0a341c4548a0486430e0c13d87d1159109ee0d2895d0e621ffc13d8b3f0642341c374943f1a0509ee39887fd20e61ffc3f081a512ba328413382d518660d5410a82c50d1e0234681950504f61b7c12a84dd0e911cc616a8c3306aa24c48af8b3f0642341a133c2d518660d541338ac90e622cfc49882c50ffe1f846cc8ca08e631cc4190c32119f91cc61338ac905aa30cc1aa8d0722be1ffc3748d0312ba50fa374c2d518660d54683915f0ffe04e466289072ac5099e16a8c3306aa099c67e83211a0e0b343748903027233149fd8ca08dd3099c1c1ccfd06425552133c2670d22508467e4267967e0b5461982c512621ffc3f087fd20e60d5451c8d0705ba21ac344825504fe022caaa85f31f1a355434e8dbd25164b841338cdf14762e5a190c755064233142d390088643135c19086990706340c10f8de087072784190cd3515920c84662859d0706340c69a8ac90e060b54619835d0d3246cc15e90890d1632821c1cd35159228e46bf8e6d057a0b54619835d07061a7416a8c3325161c4c66f8c79172d0e0e3aa869907061b521efcd1f2b0d0e0e16a8c3317ce0af43aa86990d6e09945198cf1070650845644383a2f61ff483987ff109a1fc41aa818f21d24abc37786e903fe4a2c83d87fa85ab2f9c1ef88b911d60e0c16a8d0687070f7c45c89030d3623ac564873106b20e0c5cb8713120e435439e869d0ff23b647c649078d0e3282481c70502723312475c3df0fa222e2473c9cd244522e6aaa84cb117233c41ef86951a061c0c1c18b9705d22b241ac818f11ce331425e871322b61fcc3fb87f910d2214c45285ed1dd210ec483867891cf0f7c3b18cfc91730f7c34a850319f922a62cd8ca08e8f1c0c45c43df99fa0f7c1c1d29f2a060e0c10f955507060cdc4544383aa06084ca84833719422b2459f957f011a34346a78d070eae1db415e83828e63166467e850319e119ce339949e8e47039c3af46eb9fee3fbc27d8ff48a870d9c167c2cf0a862c82365c77d26b10a7614e89708d9313ec1fa9331102a211c29e46c7835e041403e806708f20a7c3ca87b7018303040c946ab8712115482f93bb012119c606b84af1a6a54ca31ac481137115f603f919c8a87105420190268a733a1c52f45278d72125a290c7c30f661f14899810b2536064c27b851d8ad2171a288c56d1da1128e339948686f7008c1b3428f8286128c1bd41e98ea241ba0c6c4f118e200640c681e91346144429c940f1fae3d8c02f86930436263414741e989e231c400c818d0d2607a45468c63235e2fdc5b2870d0e4e221c402940b160a24c45d9451189e231c400c818d03d22a342a18c6283d313c4638802317ee0d740d289a1133e144432b8e0503d1144628e851118d11476a058b050d1e30f2278c4f118c5) (ReplayFast.packedGroup 6 0x3cc70b80071e36030c02181b3834a04660d48d951ddd010e07a8d6f01e6385c00381b51e36044c07e8f7d2a4e1f2441a811900860e341c78f791ef6114c76541199e36001c0da811301ea35bc0798e1701f23dac117920e8227074c7ba8ed31d45010e0798e17000e1bdc37e80bf008601047a58e5b02264c0207ac071023203d40c340e38362038a0d5d39f1ddd03d678d81191d46074c0388061000e03f47be80dd25263de423581b301ea3dac11f877d28f23d9c10781ab010201f47bd8eef023a090a0d5c00700e23c6c9498f79036603d47b5806102323a8c0e980fd1efa11ac06e823f0efa51e47b3820f036a1bf40618f75062a3e0c4d5811d23da06aa11fc071000e0ff406e8073047e00ec17c4119800e06d4061811905d605a2117c0070dee1bf4062826504d2098a0dac0fd1efa13dc1178f77036a35bcace8779101e44bc1ea8f790a3e3a8c26e8f74836b08bc7bb84f7000e037406180f3036a385c78d8f790a3e3a8c0e987311cb60c7c3c3878922661f1c94d91451dde06946ca431f81fa3df47ea81a5035238ec77741b5845e3ddc0798e17008a03f47be845909ee0f54408881d0f0a06d2117c22f1ee9098e9228f66801735bc1fe9359001508be07e8f7d04c611ac7bc851f1d464a4c7bf846f1f0613dc1fe80dd063e35bc26e8f1b0f5e44cc42487c50a7a3e5400c822e84c713dc07e8f7d1eea14347bf850f0a263a8c1318d6f05a63c6a131cf79000e1bdc1fe80fd01ba031c06180c501f23dac78d81d300220a7c14d8f831ece083c13190451bb65582286cf750a1a0c7e29880070dee1bf405f8053063e14ac1c68a11221d0c7e18f80068a1b3dd40038d6f0a1a3a8c18fc31f221d143607e8f7d1e3613dc1fe80dd1a36074c26e87af226620d442487c51cfa125429d81f52a4e1a1c2cd91dc89bb3c6c0e984f707fa03740ab8877060e000c1b3837104a1125e1ec8f7a85f30be472d44099c223a8a169c50f0a4e3de2128d1a32591002e1288e16800f02dc78d80071ade00e400583fd01fa3df4964877b0efe1e043c287c7106a261477782d31eee1024229849688130ff407e8f7d01ba030c6a28091092a396c234840885a7001c6b7803907fa4b243c088350ef61e1407e8f7d0016030c22c8fd51776351428640e3888e396a003c00b07fa03f47be80dd018603cc70b8f1b000e3ddc22c80e3034a06c40d48e5b1dde111c75381f39ef615a423482d31b0d038e0798e1701fa3df40038f7708b23c6c1fe80dd1faa1e243c687c7106a125405c9526800f001c7bc80f91ed6002c1fe80fd1efa031c1c6841f28ca0f9c28c85b10d821b5c0c6400781e6385c03d8f1b01f23dac0718f7f001603f47be80dd09ba3ddc00384531ef60e3caa083d90ad23bbc0d481d103e64ca40c98e5b0d8f042c32141f388d6019c3dc87b70f6220d43ca87c1203e0b0c0f9400781fa3df42358f1b01e6385c0718f7f00160ff4765882f105a44e440e87851a8a396c0da800707a21a8e280864382d63a8a0dac0f31c2e3c6c6a28e5b01ba030c04881b5034a17960d4856909cb3a9c77744dd9e3603cc70b80fd1efa1164765882f2272202ca7a94e71d4605ac72d40e381c63de426e8e1709ca190c7bb80fd1efa11642f2464389ca3c6c07c8f6b09ba385c03d80fd1efa038c7bc846b00ce002c06e80c700a610ac32184531ef60e3caa083d9078615a477784e903a2396c99486c70f6e3e0c3ca86751bd9190e27284dd1c2e038c7bc85e59e3603f47be846b07fa037424a882d0f0a1792272c00b01c63de426e8f1b0367385c6b780fd1efa11ac29883fd01ba13943c387c5105e06cc7bb8495130a114c319ceef092f550c7bd41b581ba030c6a28091255a14320d9d3590ef620243bc880f007211ac22c8ef11aba0f546a28497127606cc0da86891269137607980f509b9149e27b85131c7e3a8a22dc4f729e10c863608f7c81c7038c05bc0b71c2d094607a93f881c7031c00592931eee143c1fe80fd1efa037422c82511ed603e46b7879904de3e0c071951f1ef63c4457d426f88de149a071cf7701fa3df422c800b07fa03742d880e32b9a3dea128c00b01fa3df4063850f07fa0af43608251084a4fe2128cba3222e063431986d680173e040058f79016e385c78d807b00ce03f47be846d07fa03740ea825112c244f42728d6f01f21b047b5425184a203f47be846d07fa09bc6b780f91ed60a6c7b38643105e20b489c881d0cea3dec1c5845329e2417c22085071dde15a40d18ea284df0754128869d01fa3df423683fd01ba031c68d803909ca1e1c417885b092a114c22d845d08b23dec7bb924d0cea15a47b385bb0e22435413781b3011d09467c182511ed603e46b78f1b00ce0ff407e8f7d06421a8c448879989ca20ba365c569249913961fe86ca864335bc78d807b01fa3df41fe82a70ef24d62128c07b00ce03f47be83fd053e1af44b08f1a816f03d407993f880173e0400582511ef602dc70b80f5064102de7c0800b04a23dec05b8d6f01f20c867b5829f05363e0c16ac6751ecd02de1288f7b016e03f47be846d07fa037478d82d50ef21dfc3c088570f8e20d424d90970ad216ec27b86a32a3e3e0c2d8858729d606a477742d587fa4d62128c0fd1efa11b41fe8799105e20b43be881d0f0a09447b580f501f20c8470b425181fa)))) (q (q (ReplayFast.packedGroup 6 0x153c0bc816f1e3635bc75181c31ef210747bb959d0ef2201c11f8f8101f202ec777423fab3a1e0441a877f0f8e03bc2369145112a07b60d2811881f3122c55d81e11ef603e42e440bbab3a1de400b81d300c203bc003807d01760a9c40d8f8108de0e0205dd59d0f0220d43bf87c703a6346c05d845683873c6c0b78ea303a605e46b780611efa03bc00d854f07e2050c07f8d1b08d638fc28385051f02070c02e8017047e3bbc03e82f90f0e1ed41d88f6b05a6385c01c81a91112024422e81ed2a92484c1ad856e8763001c18a83819f060c4e4ed8f7485a705e416942f99ade1df49ac8e1727f20b4e7ad8980847f35bc030801b07e22aec0f08f7b047e1df49ac8e1727f226040df9146847f005c2358007105e324414c80db091e3e0c137857d053e114c7b38f6b2476385a0e1c179079a10cc00d413f81de26b43e091448233001c22c810d9cba385a00dcf1b023205e46b7801b1eee043409f8411186d04fe00d8f77000e397470b8459027e3df2086c11902f235bc00d8f77034a04347be81c31de2385a0e1c1a5037e3bbc0e8817901de35bc3d4959c836b0a6416182e31ed504360868119000e05e46b780e7036a08fc0e184ad0faa208a11fc01b1eee04640bc8d6f007e06940038e17027e02443c3877d26b247ec46f41b580363ddc08c81791ade00fc0d281bf1c2e04fc048878702af1df48c7413f800e11547aa8ae116ea3dea086c11900363ddc0a1856702f23c6c6b7810d0d6e04fc08c817900363ddc00381b505f2237a09fc03f01ce13dc00380730ef21e044078835027e3df48fd94311ef228fc741413f85a622447c0410d80363ddc08c814302f235bc01f8f1b01ce05bc751856709ee14c407f8123027e01cc3bc877b225e20240ab8877002a04340be86030762137c256883f1efa221457b8380827f046400d8f77000e06d446f8d591ef904667bf811900363ddc11f8d6f081e04fc0d6814302323dfc6e48532827f050c00d8119047e3ddc7bf8d6f081e03fc68d813f0262008c93f8caf15fe3dd45028951031a2af47cf411980363ddc003811907d613747be83130b8e15a46b7959d0ef2201c6c38f7b090e50d42e743eb82321c947bf801b1eee001c27b92590e9e428c7be8407047e35bc912959c82331c940038f8102320fac1898d6e87d73dfc27b801b1eee00fc2078f1b244a4b2208cc7251efe006c7bb800702321b248f3874f1ef20fac1f6872f0042035c38d80772581046600d8f77000e1b247bc90b51ef604646b7840f18ae15a494482f9a3f63df208cc01b1eee05ac8458ea31efa13f420380568037001c02e82f91ef20ff400d8f7f09c23e0427d811889c3006c0a183fd1efe0be47bc839f01fe048c2d784dd1efa0fec02b84ff09f2310c270883720e61d2a26ed49703ca2e9a00dc1791ade050c1fe8f1b02de3a8c2b382f91ef213747be88831c7e141c7c0801b09e21b0435c8f6b1f06284c52544dd800e50c47c084978a0e101402b43fd85f23de40a1800709ee0ff40bc8d6f29a20f041c78f7b02de3c6c7518e3f1efa12b49118e5d1c2e101406843fd89ee3dfc1fe8d6f05f23de42018143000e53441c78f7b01fa53c470b88151d5606fc3e38f1b034a3bbca7581d11f02549c221d4311ef90ff602e800700ed0c7e3d594f08233015c201811885f301740a18fe284c736d40c3424389ee13f41f3848b1f0108fe0038312845f05ac6b7420fa6b21dfc3c087c7106a083c27d8f811e3626147658eef08a6125a107c813108e14ea0dac40b02f235ba0d9c4231add047635b80171ef2001c06d879105323e0c21784792b45046603b8d6e81fb100c06840f5a5363bba068d1b126b102de0728d610121010e22c880c8017114c24a4007816e010c7c08f1b03aa03f47be846d07fa0374005849510621f1c0f780d11cb63c6c00380c3034a06a4272400b81fa3df422c800b1eed034607e8f7d00863e0478d846d07fa037402081b101e63ddc00593bd0121002e00380fd1efa031c229924d1ef5001e2b4800b01a23bbc0038e1701c706a478d40078086001c37e856901a21644777800b017e3c6c0d38e5b00aa112c51a40d1800e002c0d28ae880173c6c0058e1701fa3df40218f8108da001c1fe80dd03aa3dd40718ea301e63ddc06880431f02031c27b850709fa110c7bc40f388b24ef47ea400b81fa3df40218f8108da001c06e8f1b00163dd4071c1d51da613dc068c5bb10c21f240f7400b9e3603cc06e8ea3228a1f143be800a8087001c1fe80fd01ba06d478d811300863ddc0688d6f16721dfc3e381ef016e010c7bb83fd01fa03446b78b390ef2201c07a8f1b000e3df406181a901c63bbc7bd811d033a03e62b48d8681a303d478d8007018603cc70b811900863ddc07e8f7d01e6385c07a8007036a3c6c0898fd50f061ec47ba8ed326924f5c75180d11ddd03d60d280431eee03f47be80f51ade3bc405b40f5834a010c7bb83fd01fa3df407c80f31ed6385c22c8fd50f1a20d48da8f830a723dd2021c007036a3c6c08980fd1efa037407a8d6f01f203cc7b58e1700f6010c7bf92931ef2019c23581b3041e05e472d8041045e023c3c1881b1eea0a7c52f8f82841f3c6c07a8d6f01e6385c0218f7f036610ac94980070df61bdc1fe8641239e2a2c32b818d00362a3a0d9c007018606ca021c0f51ade) (ReplayFast.packedGroup 6 0x4747be800300223ddc00d800702f23dfc0d285e903663de41fd846b03e7190c0e7c1d3228a140409f87c08367107c3d08262823b00447bb800702f210a40b582628023004400dc0e11e3500460088f7f00363a8c0bc81a51ade3c6c8a280f582ae1f1200dc1f300230044751801b045e03ce777840f26b21dfc3e380b9930a3c6a00dc0111d46043c0d281dd1e36006c7bc83f5017211547bd816b1ade435c0e78f8081730114005822e80373c6c02281a5003602443c18789100e1f1c0f780b903aa3e0436d90911ef5006e22c84551efa03d47bd40118a62004427b85011ef201140d280f30122006c3c440f3829a116422a8f7d1ef642340c34011800614c441e8045034a03cc40a878900223f540488f791efa11547bd90970ad203d477781d7169503d684b847f034a000c00386db1f023c6c0dd90d7036612c2079c1a500371f1c8a28f1a80230e1c1fa804529ea0f44a788f7d017211e47bd8f831e36483c13283171ed609a416a400ba6b2037c72840038276001c72e800b000603cc7bb80f51ade05e40088f4b0c16006c9b18333029633e200dc47d000e12ca008c0070016000c23e84b30036002c07a8d6f08463de40bc8f7f02d63a8c28080111ed61b3408e8e91085e14b4668401181ea35bc0b58ea31e36385c070801b0016108c0bc8f7f07e204740e98f790a023e0451f89ad00221f0415f81f4823b03d46b78f1b001605e400d833308463de47bf816b1d46140470b800308fa03cc1f88f631cee047462c826703c2193477781a9158903d600d83f11c2e4d643bc880f00e2002c001847d000e4fe44c084b300b6000c04480f31eee002c7cd86cd0d9e3e0c8248f79072a225c50d4003800603d40f9c16f1efd03d60798f77000605ac6b7803f00360fc407a92c91e3503d607a8e17000e000c0b58d6f0efe1f1c0f981e51f023c6ca7581a51cb907ce07a8e17000e3974005800302d603cc298801b086a11fc6b78f77034a3c6c86b81f31f0103d600b800302d603cc298801b086a35bc7bb8f7b0712002c1f88ba926b2037c22a877910de4a7440382650c06182c7a5805b1cf23c6c7b381a904d2447c7778f6b1f060774156887a81a30a6406d40039d463dec06880031efd0346005801b07e205e42108d6f1ef208fc06894f11c2e20549fc8981217203d48a3423f8016006c2108f7908e205e46b780f31eee13dc2838f811e36056e7bc80e71c860e0c21740039d46002c00d8531000614047bc8423030d000e7518f7b01e63ddc005801b07e2056c2118f7929e2204440a878521724a6c7778003034a06fc78d8e17008a03843b7400380360fc400584231ef253c440a90b901e63ddc78d81d302a6000c11f84551cf6385a11fc01b07e253c440a8847102220240798f7707120ebc331853c82b714c40c340f38016006c213842901e6061a07ac1bf01e903ce005801700ba050c003810f01e60e3c23e85db09660f240ad82b11e2503ce00d800b1e36106c7bc84291ade109c7bf83f11ef608fc0ee8251034a06fc0798e171f02034424092b684a307749858e1701a213dc27d94971f0108fe7bd81430036002c78d841b1ef210a46b784271efe0fc4777823f2616385c06881a909ee13ec18d8f810682230a11fc0070036002c00b8f1b1dde074420d8f791ef611c42148d6f01ce109c7bf83f1034a03cc7c0848103ca036c14c92b70f1d03ce27d831f29d502ee2298e16801703cc7bb80bb1efe3df400d83f11e3603bc005841f02d63de4751850108d6082c0e98299027e1f044158f95203e49741b886b703db3c747b5413f901e44bc1e8801502a5002e7be8f1b01de04fc7c080f31eee02ec00d83f11ade04ec1698e1726b206d40c3878103ca20d42238f7b08d2002a0dac0ef26b21dec3bf87850f8e484c4c28632827f3df400d83f1036a069409f8ea302d635bc0758f1b29d61f143be93592a9e385c0e1cf4b1eb64fe209fc1b5034a3df405d8f7f00360fc40ed84fd027e35bc0e1912f02a63c6c001909e827f06d40d28f7d01e63ddc00d83f1083e3de409f8f1a836b06d478d41c389fa0fc4075846d1056210c24d86690a7906d67be80bb01e63ddc00d81b51efe3a8c27e83f1030e107c7bc89ad108614f44158669112106d60ea8f7d01de03cc7bb801b07e2001c0b58d6f00c2042c44886b71d56385c03d803926b209443bc8371036a0a9a085c1d501de20bc418873b0efa1f1c9ac954f1e0a385c15f8f4b228e3daa079c0bb1efe3df400d83f103863e042368f1b01e63a8c0b58d6f2b3a435c3c081a5106a046444a40f383aa03bc23684fd03da16ec2b480f31dde042c9ea91770f5e069441a8119092903ce08880f3033a077e0ef8f7481e706940df80f31c2d07b6077885d10c220c43e4849503da45120e1cf1b073e02ec00d81c31d4607940b58431091607ce28f85ce83873df4077801b07e208fc08c81c31dde04440f092a103e606720e1c23f0386261416fce1705a7001c72e41c39efa08fc08c801b038635bc0a680bb1efe03bc1f880070f8a1f0c3e4913922661e1441a94f5092a12747bc846f08d21adc7c18f7b01120e5436089db1ed60cac14b81e1166e0b7c77782652536357427b8e172b92451c3f6423f83a63df40d295270f861e147ea8e17037e148477741c3829a02ec07cc071030d02ee7be801b07e2)) (q (ReplayFast.packedGroup 6 0x15a485c929b0171011e00380111cba385c1e6801b1efe01547518501008e28fc78d805d2b123bba02ecf471309015600d8f7f00723ddc1fa801102d635bc9ac8779101e4cc47c094e901e5011e008801b1efe00e47bb83f50a023a0c40a90b910ba4a6c777811125423e040ed85bb0ad2068201cc01b000600e42d080471ef2017402a8f7b211e261c2f4405d808e3de400d8f7f07f6100c0f98f7c808f00e4275874300ba0e3402383c90bbe210202ac011000e00e47558e170006168400d8f7f08e201546b7816b1d463c6c07081cf035202e611f8eee80ab11c4008800700723aac70b801b1efe000c9ac80fd0f0213ec41a8f8100aa17547be403980363dfc00880391ef202ec7be930b1c2e02e47bd80d301c635bc9ac80fd0efe13ec28087c71f023a8c0f28f1b130a0fda071c0d300723de405c8f7b08e2004405d8f7d2616385c00d8f7f000610a40b58ea31e36140407081cf00ae06a46c0852d0b861392069c0391ef202ec7be801b1efe100c0f940b981763df401c8f7900363dfc8498d6f0806006c05d8f7d212635bc1c7808900224c2c70b80391ef201747bf93590ef21dfc89787c7108e02e426b83c91fae26d408781111d463bbc280929a8173006c7bf80112a7614ec75184fb021e02e47c040bb80723de400d8f7f0022001c23583fb017620bc415877d1cba385c9ac8d6f02d63a8c78d850103a604fa05dc0391ef2034c05d801b0922038c21b94d081c700e47bc801b1efe0fec2358491000605ac7518ea91e3617ac280820b03a603bc80f8755053204fc3e08f95058607b205dc01b1efe0044003838f1ef6038c4178f1b1d5602ec765405581d6015405d849481c7006c7bf83fb002244e43be94f10d4635bc06fd35905bd034e7bc801b1efe0fec2358011000e034c019838f1ef63aac70b80e508a6037c24a8d6f105e038c89c845a81a7135c7bc80d301c635bc00d8f7f07f601541078e1681c7135c7bc801b1efe0fec235849100061a8c02b853b10862114407882f24ba53c41eb8f6b1ef610bc14b93f50c95034e26b8f7900363dfc1fd8491000613dc29d8843101e53c47bd85e90b7a545201cc03901c635ba01cc0391efa106c23f805d0006001c89480d3096100e602a8e170072011c1c6801b1efe000c20a93590f0220d406f84531ef60224242909701ea359435b810d0d723e0a086c491000e49747b582ad01b60f9459b40f5800e11b42378f811f0616f42df8dfd07dd037e00d8f7f082a4d643c088350efe1f1c06f8011092a11b42348f811ef602e695080b91ddd038e02e8007083e01da023c011000e011c086404b9b6a35ba023c10f1d460444777838d008e107c20d8d6f1efa038c08e4047821e3a8c0888eef03ae040400d8f7f0486054c89987c50171006e025804701ea000c0bc8d6f00aa385c01c80df00363df42eb8f1b1f02070c7bd8473071211541178eef0496055c40f424b9ef600442208569047f077c753422f83521aaa0e1c0030096011c0e1401b808e012c0bc8d6f003611b42348f812b063dea0e1c54b216903d62288f7680ab001c0088e5c809705e46b78f79008e012c7be888308d6006c7bb84e900363ddc0758011000e3aaca688e17071e4d647bd878108a65742025c0471ef2000c0bc8d6f0bae3e040b7854b092e3a8a023c5610005006e00881192b3a465c44a4011834a004470b81bf1e363bbc0e8801b1eee011c7be80ef03de1f143be959d1ade012c0bc8f7e8097000c0088e1700363ddc0238f7d1e3606fc77781d1034a03bc0f787c50efa56746b787c9106a44e429884070bd201540258f790d460f52025c04b212e12542278f7a80ab006c7bb80471efa004470b8f1b037e3bbc0e881a501de07bc3e2877d2b3a35bc3e187b30ad25524321404b88de3e0c7438f74808f006c7bb80111c2e3c6c0df8eef03a206940238d6f01ce03d40f740478022385c02a8003000e011c23f8423014234d425840479ef2006c7bb838702f23dfc03380111c2e3c6c0df8eef03a201f402a81a50006001c05081c3008e0a1c91d90951e963d9c7c0804b03f64cc440886c70ec1070e7b580ed03de1f1489c93311f020a34ab2401b8022385c78d81bf1dde074402a81a50006001c00d823f038607ce8498d6e83873de407381ef0f8a1f1c3be81c31e96553c12584031ed63dfc0238db8838750dc8ba8285051a3dac7b38a3f2725006e0088e171e3606fc77781d100fa06947be80ef03de1f143e4877d106a006c7bc806708d61d7c0e18d6f1106553c24d82c11e963d6c7b541c39efa006c7bc846b1e36069407781791efe0fec0f9401b800e006c9148d6e8037004470b8f1b037e3bbc0e881a51efa03bc0f787c50efa01c400d954f0385006e1c68f7d07e210547bf84e929a100460d280111eee006c6b78f1b045e3bbc04282511efa06d41f88883082a0e347bf8a55127906d606f9359036a1dfc7c087c70fb109461178eef1e36006c6b780111eee017400182511efe13a42138db9078218444c04251810a0694003823f1ef2100c9ac877b0efe1e143e394eb1f023dd42408d7b13ae3d9c76a8f6a847f106c23f9129244612c2117c08b000616a497441b39efa35bc20a88830a2e3dfa08ec1d70072037c20b800b26b2114c3bc87811ef61ec441a95490ad2493432584671f061ae424d401b9e36) (q (ReplayFast.packedGroup 6 0x10422987650121010e7be80031cb601047bb8ef11faa35bc3c3879f0086101c08640439efa3ddc7ea87870f3e3bc46b780031cb60104021810d9efe04a40018e5b02061ba2021cfd50f0e1e7c07284db1b7e005402140b79efa03940018e5b008205647bf80b71eee101c26d8fd500861e1c00a8706816f05647bf86b71efa000c72d8041021a3dec2298469082602da086c193071a05647bf86b71efa000c72d8041021a3e042368d651ade425c029841f1a8d04360c9804b02b23df40018f1b036a35bc20f810d0305064e0ac8f7f0d6e3df40018e5b00823de41fd846b016e114c7bd838f029b3c6c23580031cb601041fd80b708a63dec072901f10621f1c0f7898503aa05320acc6b71efa03940018e5b008205640c984f703523de40d08f7702323c6c0b98f7b1d46114ca708e9f0121068623581a08353000c72d8041084a143c28b8f811d46054c08187a70f0a1f347ea812b1eee135c0298fe28327056435b8f7d01ca000c72d804103263de421290b51ef6114c23480910f1a20d424c41938d6e3df40018e5b008211ac0c98f77034311641f980b683270564003842b1b69056635b8f7d01ca000c72d80411ade3bc47bb815926b2002c3c08453106a3dec08c81771ef211ac24d4191aa823bbc2b493291e3505de20e90b482b33df420b8d6e82a7000c72d84f70a2e569c751411d800e3aac044838f04a6491a08cc11907e210ac2138d6f02a63df208cc38f09ee000c72d811d0096560c28b8f811d46076ca3b90b90efe4d6408c8d6e823b04747be813f81763c6a08ec11d1ade151409f411d823a054e78d80031cb606c40da414d9dde0f647c0413f871e04fa08ec38f09223de41f883fb11063dfc08cc0532561012e1f88007023a0464025411d87e2001c7c0814d1b6a04720a6c3f1071e121485e8829216a000c003909702b215a42bf85f9040a05347be95a1095e4d9492783c0829b13dc0018e5b092211b40a681771d4505361f880030a2e06cc8ec813f80a60f0a08ecd6f02320fc441490b50bf2425c73388d707821d0c492411987e242d400395831efe10547be908f0b0a529ca18410d8a3e42d2071cea301a6074c0018e5b01c63ddc22a83ce81c713dc75180031b76060c7bc932d124d034e0018e5b020606c402091f729c102ee7bc847d000e02ec0718d6f085a4cb425884af1f02034c70b804d014234d473d40e381763de40018e5b00e2039c07187790efe203c3e3810d034a06c470b90f92616161446f8f81021f26b4204410d800e04347bb90491f0603d40ef8b74821b0e3c1ec87d91f01038e07380031cb600ec7bc840500e502ee7bc80031cb63bbc08281a703a202ec6b7803b01ce04343e287c30efa1ecc039819301c6237a086cf79017635bc07380031cb63bbc0e88e8481773bbc23e8003000e10b499684af1f02177405d8e17009a071c04f40eb8006396c0d381051efe03ac6df8d6f01e63dda07cc00716ea03e47b582ab1ee903e60018e5b020a07443da81930ad2001c5ba80f51f0603e407ed0971ef103e60e8807d00ce11e418a40f585723dd2079c38f00a610a46b540eb8006396c0e895271efa037c07394eb0f3a3e047bb94ef211e3de42b48403273d038e2b4908e81bf000c298818281a73c6c03d847700ce000c72d800703aa03840d8875f03de0a643e28b7522660774751850728ed02ee0018e5b008201ec23b8067020a07640d78f1b01c22614907875f0f86099414c87b3032606442b4825722222fc47b340b9a6624e1c6df40559d46040c6cd401f89f6141c3748f7e8023001c008922900220e347be80031cb635bc01d80eb00aa0f9c06b8467082e358c00f405d88a60f0c02c8e1680ab3df46b780eb0006396c01d800707e21074039877f0f02005c3e3883500aa007c233846f01b63e0c15693f8803f005c003849b24ba1ae47b5801f1f0501562f480478006396c0f281e11d463c6c77781a7228900e6003840b2b3a03ac00d87811ef620d4044951f0072126a008c0111eee3df478d8055008e35ba02ac425216a1ba47bb8f7d1ef6113c07780031cb6074c1e78e171cf606948a287c3103a48ba023c01b1ef6158485a401bab3a465c5dd40118006396c7bb80491efa3dfc26d840700223a8c0818f1b0bd2074c245909d034e3bbc0f0801a80731ae46fe8f8280233ddc7be8f7f080e000c72d84db009217a424581e5002216a40e3801b8ba215a42c289191ef5004678d8f771efe000c72d84db031200448618aa30cc63d8c54f40118006396c00381b11aee385a001c01100063a8c01c8f7700363dfc0b58d6f081e0152022c6f703d1004600380111cba385c3bf87c700063a8c78d89851c223bba001c131029a000c77781d700ba35bc0278f1b008e3de401c8f770022001c03b84231efa04640778e5d1c2e01140d48fe080bb006c07c40558022037a001c055003605340238f790006001c2f48187009e4c9202ac085029a018c0238f7900723ddc00d8011000e122c0f092a11d4e036c7bd85690532020478d818703a6013c03b84231efa11a407793aa807f00fc964404780363dfc01c8f7707ea00440038e5d1c2e011c7bd845500aa3a8c0b58d6f17524d6407e877909f6201c7c092ad1e3607942f24055808e3dec23880070022397470b80391eee115400d8f7f07ea140474191ab102a) (ReplayFast.packedGroup 6 0x11e28e8d8680233ddc0048f7b1efa113c07783f11ef2004477781e1008e2e1c417882d227220741048d87085e15a49c84047802e001c36086b91ed622747c14011802e00247bd8f7d089e03bc0018e5b000e004413783808023069c082804928d900360048f7b000e4a4c7bb8389001a3df4077844f00220fc42128d6f2b3a4a743c088350cbe2bea008c00700060034287929309160f9c1cb804715c60042023c50f09160f9c0108003000e01dc8ac817e801b122c2eb8421095d0026023800d1c2e3c6c0018e5b0362001405d8008808f3c6c0068e170006396c0d8804b000900e603180611d4605cc6b7400d9e3600347bb806f1efa03bc01c8467090a121c2448f791f02027c7c183f303aa07bc0d28e7b1ade390c08595d4807301bc7be8f1b001a3ddc00480031cb600e402384f70a1e144c7bc8ea308d60fcc7418089a1765382023c03900de3df478d80090006396c04880471ef2425c85a86db0ad21094777939f1add011e01c8009008e35bca6380890bb2174c4104089808e35bc73d803900062aec0e385a50b9201360f38f74808f01bc7be800d1eee56743bf87c708d6019c01c8f1b01de02240018e5b000e011c06d8299009a19dc777404d80fa07440d3872280733c6c0378f7d01de00347bb80031cb63e0423681d5013e07bc0d281a71cf63bbc6b7840b2b3a1de401c810f1ef100e67be800d1eee56743bc804d03be00e204fc00d1eee00243e287c10efa0134ace8d6f013e3de421290b4813f00347bb87c50efa56746b791391f02007c1ea4091801a3ddc1f883f3216a3de2045ce7b1a6a531a037cf1b0012001c05d8421216a152c8fd404d89ee00347bb8009101e44bc1ea8f790a1e054c7c0404b81520022020cd9b0a0e1ebc40c8e82801b000c72d811d1c2e003400281b11e350036004811d1c2e04640bb813e8013000c0208e17004a013402580091eee107c05b400981d206940258395090a0024777800d1f0207640018e5b020a3dfc6df879b0f620302025c0411c2e00940268007013e00347c08f7f1ef2000c72d80091dde04140208e17034a02e408e8f76801b000c72d800d1eee121c0048eef0082385c7bf804b004201342268d6f0ad2103c9cf8f1a809700347bb80411c2e001c04f81a51e36000c72d8f7f00123bbc0828dbf0f3e074484e8f7d01f2079406f400d8082047470b400980123e042c281e1001a06940cf400d80de3df47bf80091f02121c2c2924d1eee000c72d800d1d46040c6df879b101e53d407e400d80120bc47c0400980de3df40208e171efe10ec0018e5b004a022c78d81d5015a03bc0f787c50f821f24899883529f23a8c0ee811700123ddc02588910122022400380e501b5002607781d503de1f2441a87c50f3e1f04044843b0006396c00384071b7e2244004800d0122034415340e9808203ac70b408b8082022c70b406f8082385c037808b834a03aa037c08b0b0e010470b806f1f023dfc07490c11cf64c2c78d8d6f21ae3dda074c0070082385c5ba80e901d739ec01240e98116010470b806f1f023dfc04493fd1e3602b401280e5809a531c01b80f51dc902b60018e5b070a0e3c1ca8f771ef2136c1fa84fb0159022e0378f8108fa3dfc0018e5b249a425c2268f771ef20e1426d83f5222901be2c281e107b200cc1b440419efe000c72d808b00823c6c07081b101ca00147c0806f1dde16148478f7709b603a49a58ea281d353a472c8d5680df3c6c0728f810006396c0d880051efe04140e880df03ca03e43cf8dbf01d63ddc3e1908f0f6601ba072c0250006396c7bf800701c207540d8800503de03cc3e28f7722724cc47bc8423090a425c25881bb095d02a62428007084242d42a584ae8123203c7bd848509123de47c184fb0d3e03a2021c0031cb607740d58f1a804b000c0c44015a36201ca005c00503e600140018e5b00824d6444487790ef61dfc40787cd0f8e002c00a92011ddd00567b5826500be005c0018e5b008602447c18f8d22523de40128385002a34ec7c84091800e1b34170837101523c6a021cf6b04ca017c0018e5b1cf2080c308860f0252000c72d810102062a84751867903ba003a005c26500be000c72d804104d23d9c73c82030c22183c09482b302022a8433c40058006396c00281031d460414777808b202e3842002c0431efa000c72d8041000a3dfc005804b012235bc8c193588123010c0039229012102de1c78d47212d02467be8043000a3dfc005804b0006396c0208f79012204ac3cd87a30f62212405b8f8109f614ea05bc38f0006396c1ec819081233df47bc8043000a3dfc005838f0112001c26b9013012213ec2808f811d46121c0f286930be6036ca488f6b0d820532048cf7d016e002c021838f00a6135c1e180030116024435c86c11f063dac3258297055a3c742e283e524ea2a92048cf7d1ef211ac02180051efe002c02580e50006396c020946e80970fec0258f78801700147bf80431efa000c72d8041000e3dec229800b1ade02441f88db48123000c72d80411efa3dec22980e501221e3441a95cc8017105400540059efa03940018e5b008204346b780051ef61d949094005821a35bc0218f7d01ca000c72d8041011604640bb8f7923060012086c0431efa03940018e5b00a610ac78d81731d4604347bd838f0082356c9a5410d81ca))))) (q (q (q (ReplayFast.packedGroup 6 0x396c26d8043108601041f880250a7501067bf80431086000c72d80091ef6002c0068f77002a3bbc040847303aa003c0098d6f09b60e24003804d00963b3429d885907ea20747bc844108fe1154020404b83ba16bc00484f709f62f047bc847f23fe0fb41cb9011067a52b2021c0091ef602040068f77001611cc0ea800f002635bc1c48007101e201c42b933108823b347bc8455004a11fc020d1fb0962022c70b4015820a069c2b68dbf1a9a4ca2007c00b000e005427b800f1ade009400f955f1ef1007e00f800a804b108c2168f7909f63dfa007c0ab0532000c72d800d1eee01240048f7b001611cc025804107e201cc3bc80431ef2390c4d68ea300c600947b58017001e10ba021c3f10006396c003842108fe3dfca7c80171d46009406d4041801a3ddc208800d00e2005427b829900063ddc005800700823de423f91ff005e036c012817e8083000c72d8049015601cc3bc829900123dec23983cd1c8626b430e8ea300c63dac21786cd152500960048f7b03ba53ec02140158156000c72d800d1eee01240048f7b00823a8c0338d6f010a00940478f7911be0052047c5170822015a042c0031cb600347bb804900123dec005847307e201cc3bc877f101e211c7418f790842449c7bf406780123dec0068f770712002c0018e5b00ce0fc4211842d1ef2411c7bf406780823a8c0318f6b053200347bb800b0b5e00240018e5b00ce0414777808503ba21ec0d18e111ef2360c02b83f50111019e0208ea300c63dac8508f4b016a02ac0068f77001607540048f7b0006396c00380671ece0a8c0fd8f751f061d9c8f287c7010a020c6fd81ee80cf010475180631ed60a640068f770016000c72d80871eea078c43d8f7900ce02e4044c1731efd019e0018e5b034a06c41418e1680c7001c14d829f1eea3d9c7c1808723c901060068f770006396c00594e1009635bc0698e17239a000c72d810300123dec23983f1084601047bc404ba1721dfc055800d231e3dda006c003001a424c0bf400d801a424c6b78419080a3dfc7bc85171b750036006800b03aa000c72d81f3002300ec9649153254500360018e5b034a06c49858e16801700247bd80031cb63e040068f7f001611c42348f791efa012c0088d6f00764b243bc912f00c63ddc20d87a1071a3a8c12194e080c73e0400680091ef6002c2388f7908ea3e0c0258f7f0006396c0088d6f00764b243bd880908ce001c26d8389075a115421e8e17273e020c77781e101ea036a008cf81001a00247bd800b08e23de42348f7d00963dfc0018e5b084600447bb84db009a079428f8f2723fe42a40199271189600640b4404d8006060a025cf7f00060fc4008840d1eed002e0058f74808f0694755403fab3e461a009c061081e039c889803e8017003400181890006396c0068f7f00163ddc26d8f8100123dec00380131f063a1c4ed8e17010a115439481051ddd004e0018e5b00163ddc0248f8103ce001c023848113e63d9c00680091ef60a8c00989d7010a020c77781c511fe385c453845514a1004e7b58f670546002434e8f7f1eee103435d80131ef2108c937818c8027412431088168017011c0f9800d1efe106407380031cb600ec7c081e7000e011c24089f325921dec3c280131c2e06c4047800b04d9004e3bd87cd0ef21f4c0018e5b0076079c003848113e63d9c04194372616276c13281a51f06466c0098128808f00347bf8f8100123dec0018e5b000e3df40028e170106276c7c180471ade00ec00d8415259235947bb87790d7a01643e98f6b014248ec7ad82651ece3d2c0fd919a808f00347bf8f7d000e3e040028e170106276c7c1804701de012c7bc80091ef60e2c35c8fb5227220bc80f404b800e020c4ed8f8303ce00247bd848b01b60a641558f6b01e21af4419895910be3ddc352838d083e42c2023cf7f00060fc420383fb1eee3de4008c7a1030500367c0800d0022011c02680050096220a026cf810022001c93e404ba39a385a023cf810022001c93e80031cb63e040318d6f0076039c03987790efa011c0068f79000a385c02c804b1d46074c026808880973e0402380051c2e016404180110096015c0068f7900123dec238838b0006396c0318d6f0076039c0398779101e0f4c38a877d00ce14c404080071a36079404481d102263bbc7ba81171782276c1938f832136189c01b81f90eba041c08491ad0981022604180091ef611c40338081000e206c14c83b101b63dac2478f830afa01be91d8f6680c7011c00880071b6900160018e5b03620012023c007008e1204008806f095d011e0048f7b001a3de4238838b0022012c7bb806f008e20b43bd806307a6019c0408f7d167203bc57d8d6f0e561adc30e82990d4227ac7c1406f9eee00247bd800d1ef211c40018e5b0bae3df4077844f003612546b7882d10621e143e38d451c2e39ec0d28173228a3a8a031c04b002200247bd800d1ef211c44089139105e011c2eb8f7d01de113c24a404780123dec0038443103a011a025c00d1ef200247bd800300c6396a008c00d1ef200247bd80031cb60fc402585610022018e27b851329e20224751404b87e200247bd800d1ef20e2c23880031cb6001c213842b1efa35bc077803b00e6005c3bc880f07a60c4c217401180123dec0068f7908e23ddc008842d02b635ba008c00d0021) (ReplayFast.packedGroup 6 0x4abc87485b503fe4482047c6910be6128c941827a811751c41ad922d0ffd004ea489312800f023c5ee80070cc62f5a003c08f17ba3f5c111808b173e004c4a58343000e36bc3348bda811f022c5cf822117b20d1419f8b47004b08e4012408b813e02845eb808f17ba19340458bd8811f02845eb809f06e21c94047864917b1028604f837101422f740478d8c8143502c56f80a1058a0dc428580a90026148c00580ad8e0a4222054c01301fe373c532409f813e00645ee40a18d1e2eda04fc0130676027c9a08bd706761c6c4868bdb0c8e2f6204fc01306761c6c4868bdb12963524112865317b1004e05480a1015a027c5ec9109002502d63a9888b13f902b65ed866b175902ae1a3941c81532f743368bac81432f5c3328bac813f19645d640918e9e1a443538bb908be1b52047cbdd06ce023c5eb940b1fae1a4c458866905b62f6a047c66317b902261a3828e80271d3c8f38697266648fc20e838d011249ac009408b8e2e022c6a58bda81172d1c69c8565175a022c32e8bd6811734e42ae800b0aa22f1c2b28bad01fe0d1c284873f12560e7c865883720e64b8434e81b681130adc96240138d2e004a042c041096101ce2f9899480e323140a5406f85661352033c2cd2b0d018ea488ada80c336941248f8880bb523430a40558cb2099a026d3130da5012e3798d4080931c3c9454041a93a0102021cc3f160e2a3c5fc808d058a342c53f404180821a5c3aa86dd095617cc3098e6d0cc216a42d085a71d564bfc02183c2808f10642004043924618ea020c0410be61a5c309804300d20abc325404380821a5c2f986130eaa26f469b40418be61a5c33f92331fad00fe34881f11f1900ee09d941d0b521dc46b44039873e3d8a012c22d0005004638d937c801f1d3c92c400b8022003c8848cbb00162c6400780110676290432f8cb680371a74945400f96e2006ca3d800f00220d1400fc2390005006e0088221001d004e49592c5247e017c7f1400f803632ec00883911972007c65b800b1632004c007401f80162c6410f801b19760044a4386f31a95006e0058b19003e32dc34d821f258a006a00fc0ff180e0b3434287032b0e2efa00dc6531971004e0088b7121c251ec1a380028023004400d8cb68023002ca058b188017002c65d80110cd232f2008c00b197600446038653044232e2005c00b196e004c00dc6631979004e0058cb70022301c110864d1971002e0088c070eae1a5c009833f16e20884a3d958b0015004e0099365002209cc6034013999a32f2008c0ff002232dc38180130de10046162801116e22efc1ad871325161ddc34e8ad2802b03fc844401180222efa009c68f18e90046008801319760b241b8826501fe0cec16e8d1d0c11004e8848011803232f2007cc0701fe2efc1aa800f197608cc83992bc801f003c32b8cbc801f46646038b710d321c0c07f800f14422efa007c68b18e900361ad82c52515002e1a2800280130d0c003c033005600c45234005820a06bc28840039e36000c72d8007001607540068f7d000a03bc70b80131eee3aac0d281ef0f8a44cc0048f79003e0152004c00b001a3df407780051c2e004c7bb8007001e3aac0d280110b5e00247bd80031cb60e3402e84d70b560b5c0e381a31d464d2c01d8caa801f00340028e170022003c0308caa801f002c0068f7d01de00247bd847303aa0204007875f034a00340028e1700263ddc0038eaa801f00340028e1700263ddc02c801101060054751800f003e006c7c1829f00723daa00fc00d1efa3de400f888307f6022200fc0091ef60e2c3be9139001a3df407780031cb6033c00f944f1add006e1c691eb26861c74316851b1701003e00680051c2e004c7bb800b1efa03bc0ea8007001d005614c800d00163df407781d5000e00547b580250d6e00e47c1801b22661f148c681f48037000c72d810300263ddc008801b001500e600680051c2e004c7bb8059054601ba012c0031cb6040c0098f77001a002c7be80ef00123dec23981d5093220bc41891330f8e53840a894f91b3607d427b83071efe3de41b88edf0cde3dd200ac0031cb6040c0098f770022002c0068f7d01de00247bd847303aa02043228f83002a12644179133003753846cd84f716be3de200ac00d0641004e008800d000a385c7be80091ef6006c6554011801600347be80ef00123dec23980031cb60fc40098f7900223ddc0248389089e006c24a8d6f105e109440594091efd00460098f7907e200340028e17001607540018e5b000e107c6b780470021004e1f8800d000a385c0058f7d03aa00247bd8007071600547bb80131efe13ec06788150f8e011ca93401580123dec1c5800b001a3df40778473089e006c24a8d6f105e007c89c80ce80270fc400680051c2e002c7be80ef03aa001c21582f9001f1f1402381ee801b002c0ea80091ef6000c72d800d1eee01240078013002a0fc421684211ade3de407380730efa324200ac00f001a3ddc0048f7b001611cc0ea8081004a385c01c80151ade01840ab913c8073039c65540258026003c0068f7700123dec005847303aa02040018e5b01c2115401c803e802b004c0048f7b239a385c0b980e2802700247bd800d1eee002c0018e5b1efe005477780130ad2068c026401380123dec040800d1eee002c23981d5001e3dfc0098d6f0006)) (q (ReplayFast.packedGroup 6 0x35c242836b0256068c07840b1815e028404d80b10e321c6c38b83672a3e04ac0d180b28257026c03e807b1c0102c605780a10136425c2268af1006602c40d1948101e304fc059c07b1c7238cc6f7850713c902c604d807d00f638041878dfe815f028404d807d00f642cc05780c301ae07840f2812f038a37e46f390971c06171c27b93ad0a9a05e4a5a8d251c7e381a057c0a101360a84859812f06d2415c2c180310dfe173403d808101b2123c24585f9079638f411b8e1881431694ad880a112d603fc03e807f136e001c0058a150d0e0d5487487052259028626293a88137026c34c95170e9e0e8404fc07d010201fc4b589f7000e002c96e90e88137099405380af016202cc03e808100fe026c50a896b136e27dc00386870b2e43a404f87f70dc23e1a04dc0a1013626dc50a86870b4a03c44b5807900fa01fc003835521d21fe445292bd0796112c2fc812b0f7e134c2d78b1d21e224a2095c69500fa01fc12f937b1a2a3bd4a5c873d1cce03fa078c96b00fa020468b858f0b1a13142d780ff12ca001a050c12b0e7e1d3c0508145032a065c04c809b01e219e433f825f1b9a0e8a0a2c0a102561d3c0df8265034a068c0a24147a1d225220a2c0a7000202bc05880b300fa02044b589b7142a27dc00386870b2e027c3828d191a264d2c688413f8346425c38c83790a5e2bc406b8d78814304ac6ab874f037e026c03c807d00fe502c4b589b701422824003870306aa43a43fa87f9104a1cf407f8597010e485c4fb956f0ab23f741d141338ff243a44a1412b83822082090d52b01de04cc2b194150d062474090812b028a531c2d4813f23ce2a14a949181004202520a2c13b1cb104fe2d487512a5217844b6412b82560f02099c13b0b5207342af85a92a5201e48c0957300420d1c0a2412b8ea218441a395b30e59048603d807f12b623d44c4898306b60b146d88bde81df04ac09080ef141d048609088e50266243c4e1813f0d221a4c51e8747145904fe099890f0256270c347812111ca167c1af807d01023bdc28185a7140627747748705210904d60208a2c826704ac3b1869513ba04cc3fb89550242239403e807f06b20d3a099c12b0eb201f404088531dd228cc5014121825625d451685a90eb24034090412b816a2872090c65f14790336198816f21f902f6347853f1679021e26484c5098e01d40a3803681070d5400340618292156c2c04059aa4a512c9cb40538cc62cbc347932b18ba02f410987010e7a2014029947114ed014e380876d058a3092023c3610ed50016872830d249e4c3400283b7026656b434d84a1078e00da002c1430a8a493c02c90e5005626442619053243254bc02980cd033a001429680610105001601590532a5e439490c84c3132201649278053019a06742778fdd008e018496b8087000a36440c44087835a031c3a181710a8652d4241867880c319bc1c683c500be052c4658abe808f00ac82984c3132201649278053019a3f744ab812102e2011c1c683c5010e0b440be40479fba4b7c1b381ad0a862b8411e804700c104868299219249a00ac261805900a60334002c02b20a654bc8729219033a264427b812b1dfa3fdc7f88e651c4611cc00240cd81ae0584041c52d1b2e14a2029d21920a6493c01590bf00a607945ad4053a432493c2e6848b132219bc8ab90bf0056414ca1884c309de261c3a18083078a014c16781ac81070e4c33c40598286439473d8083005626442a28e6b2a5e3f749858059006e0e3473f81ac819300ac791816c810f1514261802114ea12ec3a192ba8057130c015951880eb00d409a402b898637744c883b30d2a44142d184eb026a00ac04380752a2a150426192510302107c96184d0810f057c1b2803680eb130c2a0931b005644142d18695076642b49018129212e0f7412e86b50cf100ae88285a30b4e1a541d984c31bba26445888075010e00ac06480cd1b423d242e686f306ca459203ac3b3220a168c09a84eb0e821a542618ddd0a8200dc0af81811ce610a420f807502421b4c29681e10f2104d634a860104be04a2095d10f1dc60d9c5278eab13e623da094c67b27be19fa08ec4cf05e6511c0b241198d0e1a2c5c8411799b6279c67641139a3a4222087c18d058e4e3a086c355226d00fe3a7803e8217169c27a84ec821300fc8a1875706ce0b6a07cd29f01f1041e2a9863680271a9c009400d8e260032082c59b13d9028e47980a281eb0d6c07a4103a53e14da080c5fd0fb503f62ca94bc81f316a409a40f7a53e312207ac689200503ce1118dae81e317e40e440ef8abe008a075c5511fe903a61a3827081cf0d1c8c440e58fe2139a069cbaf01a631ac00c81ac81a7034c1c8802317ea039c072836716c2034c34c874f06aa319ca0388d90fd21dd43f582bd0fe222944009065246e4c0c12a869d21c20a4c36c82bb01ee37ac33889b081cf008c5fa8b0112621ffc40087f10fd6039c0728b6081cf034c1749065280a0954a4f8c6681cb41c462f40d381ca034c62f40e598be06b40c680e30e2e194c63340e38ea2350206fc6530319034e00c907118d503461b38218807f00fc7eb40cfa8022e32060c6df251502ee0c78a1721d1004e2fc874f0d22269400986d4807300e405b40b98d2e239a05bc5b902f61f2a054c3b51255028648b8df2813f0d5439e87f912ca) (q (ReplayFast.packedGroup 6 0x2852022c87f008a020404d809f8cc6000204dc7f1011700044a6808b003224b2048c0010cc6289a039c04100e616b2040c00110fe0064a0587f10fc202044a98041000d02067eb82130102022c474408180fa01ec03f835706a209f4174868f12350116009804510fe000433187f1010224b44a6808b80fa01fc7764081a8160004331808b12120244480808100fa21fc4268ee911f625cc482408b90fe1f84344809b0426022a04dc617000102462818904811701ec03f8278808b00640004013802625e401fc6690001004e000803f002622ec03c85f31fae502c911821b0446128c6618e4704f5004e00988f10002502c01fc66312dd004e00081a50296084c4af870100fe16e2000c01301de022c48a803f11e201f400087bb229e516c49f4001800203bc01f801311e20d7c03e807b12d601140918143037a16744b14045808a026a045c0ef0026026c838896a802700fc009809b068e275448240138116084c1628013013601fc04f80910eee001a048c09b0116084c048409f925202463a8856301cd022e00082c506ba01ec03f8e5504e9004e000835d00f601fc00982c901ea1f8c40183728027026c0489071142900060778001117600fc457807b00fe0b14009873701150246884809a8027000407788bb007e22bc04888c10e0a004c46e82c506b601ec03f947121121ffc34687e111a209d41098f42812302442ae809a8123026c000809111ba1d3c07788bb007e22bc162835b23ce43ec1e588b311b222da048c00101de22ec01f88af058a01ec03f8689011501161a3804521cd00fe01f80910166027c00589f70b3203bc4b5809b00fa020403f855d000e43a405d93b30fe612e437386ef13ca1fac8bc8719132216bc29491491251027e07784d7013d00fe059809101de01f404080b10082035c4b489790b3200fc77488531146514495e83ca807f01040778979012225a404d875100fa258c064855522c20a2c01f40d7813602c402080b300fa020403d807f06ba04ac2cc80d7025e43a405d87f70fe212e43de87ff037a048c910915f13b104be04d87511042169c4a340d7825616641ae804101de01f4040807f0e0a3ba425e8855109602ec3fc894321da035a095c35d0082024403e807f140204ac4e587050b3a26cc876914f028d04ae04880411402026c3a885550516194c1e540b18166024405889fb01de02444b4835d01361d4441085a7136604bc4e540b181361d44059808100fe16640588133025604d441085a713a612f405d894c826b0d742cc807d010201ec381868b025e2234449884b104e15cc2308463104216bc24883a50b4e36cc4c4412b81de01f4040807b12de03243458ee9075204ac42841338b32026c3a880ef00fa020403d857710a2209441085a7026625bc8ed8962826701f4040857710a6228c2d984bf0b3201fc05d90f120e2244a058c0b100fa01fc09a813310a904d603e80811dd2026c3a888210b4e26ba064c09b0ea203bc4b180c912cd02ce00088cd0166026c3a880910002232403e80811dd215dc46088c70193169c06440b390aa1fe4059412f810201ec34583a917be04ae412830282431c0c58a40918d2a026c0778091014e25aa048c695013602440538006812301f403f90e9012201f403f90e90fe21ffc078c35522bd029e3a88a3281231fdc3de83550d2a026c000807d00f6029c0788d2f119a40242c981bd02464e144948091119e0f2a078ca331429035e03e807f12a643a44bc40b3800203bc03e807f116e43a445d40b181de257a053c74f0ea2285204dc09b147a03bc4be800111ca0d744aa80a70fe202be3ff915e81372874077897d0136280c0208a2d00fe34bc48782150d1a09da04dc755013621543fc80a712a9026e00088e50b3201f40408ee90ae615d44ee85af097e09ac4fa400181361f7c8a780ef000225f403e807f21d2255204dc001015e243c04d80ef12fa01ec03f80f5147a01044888a2c815f00044aa89c301de00044be809b014e453c1aa80af13ea00144ee87050b362234876868b026a28f2057c0ef000225f405387f710a602bc50187f31076453c1aa807900fa01fc38891790b5e4ff405889dd0e0a166c9b8888d13521a2c6bf8a2c8163000404d80a70fee214c05794a3140502be04d800101de01f40408ee913ba00142bb89f4814f03bc4be80a180fa01fc874401386b601ec03f801281372874000c0ef02420002009c68924f50006000833b0002004c03e808100f638a40508f008003001c04d801312d60d9c03e808100f601fc7858faf1c6a34840e081bf1ce23cf4494807d00fe43a43fc88a50fea1f8c3f987eb034a1c4c970869d120a0ba41aa80a7000201ec03f80f5015e03fc26b8258815f1cf4341868d104608443178a26814306fc9c2403f8d3e0f2a009c0130cea026c05880af007e282438180a081631d3c057c07d00f601fc0584013813601f403d807f002602bc058c96b000e241450a90e91f7603d2057c09b0e9e1a44a8b930f0bfd028603e807b00fe25ac2858007120a2824874868d0fea1fe43f1873d01ea164c8068a1480271a7404d807d00f601fc4b58007120a5064874870f0fea0f2c3f1801301ea285204dc0af01360284097807b010201fc70d8e3523e635ea057c09b014201ec04080d9025e4bb471a40a1815e028404d80b101b2) (ReplayFast.packedGroup 6 0x4401180d10093012469e80f8809303e4334818d281600440118549009103e60118bf901f20d545da40f9802206b407c818d00462fe40088b6722be1ffc3f88713059a4a2c34e8f8d04aa41945da40f9802206b40208c6481eb093c64b40ef894609ea026d4af043e36dc30a85f51c950126020869700921d0402680f501de1c243938887100a51c207acfd70446086cad6853126b653140a08df0809b488c7eb8f630be61a5c1cf82130e0219b45738a6d016e2faa024c04d00923d8c1cf8fd70426195c38085f324461a5c57a80cd94f202dc601404d80921a5c2f98579009a1a74066800d01df195c3368b02819b004402086571711012634b85f30af2013434e804b04ce0334911804b05ca010459a82c500910336025865917f1032e14e805b0053138c014409586ce0b6ca30404b809602241a38b0b2905021630c888e80971d3c025920880b7021466b940b00b50216042868b1905021632f8cdd010a2df402d865f19ba1a643818cd11a6a066c5548ccb1d422f2a042c0192212099a02dc05b19ae021432f8cdc810b025458f805b19ae1a343818085182a0d6c8848b7d058a4a3484485af0cca015c641859b19a223e46544095a38a016e0428c15163e0d6c668804119ba0b24344805b05ba158c0428c15068e022407c8d1d19522aa42ce9088810b02d413380850cc6335a042ccd10082337402dc66904cd015602d8bed00aa19ac606407b8ea20d1c284405f8be23f6c31e405b80be016c607405f80aa19a4606405b8aca016c69c8c0a80b701543298c0c80ab016c60780550cae302a02dc055181644240458b4e80ab0e4402a8c0926ca084c999839f181e502c57585f10d2e1c043398a6f016e2fea02ac663181d013602686d480a31a1c78b404380220ce4009400180021d7a01ac0011a610086000879680273d8c01083b5002e0ef4508871f0be204047db86110026374a010c71f1f6e31dc1da8017077a28447df85f1083a26d408d81848027504c17f401185d60ce417e803500420044109929f0672004c011801902fa290416e9319008500d601a8339132200840088213253e004c0118019139e2fe46258a410e0a2a0201ac0210022084c94f80130046264400c8bf918961c14540802f802e1b443034021806a00840288201005e371c98b4035804200d4028c33905d63b1a01ac33900420bac01182ff026205bc197895102aa004c0c68f630cbe034a017c02106720332010c02106720bac17f871f0e361c8419c802302f2050c9fc8567005e0b7410f8244805f1c7c38d802e8043004c390871f0e360ce401e83290042159ca07802f8082273a010c14302fd004e19c8021005e004c02886251dce3edc4a2803502de04c40a1805b05d6032c06280d9056a12d473a91092956159a01ac16f0286016c011803512a247cc31a836b260a4424a0d85671f4a08045f24035865646449204021928a00bc00980510c4a3b9c8388fb700b636e401080410d321b148e3863f139d00868388fb700b604c4017801300a218940b780551dce00840be81670069015601180bf018600843548b7e80a300bc00980ef21fa05e4096402f9ba200bc175805f128a050c7e5871b0e3e273a017c2eb00a213cc017909a80a30bac38f909b09e500d604284ae805f1c6c010c01900a9004e0118021071a3d7c009802f006a0ce47e689511c9605fa01ac02f00420e347af82eb02c60574787805f060100be010802f071a3d7c17580230672058c0a793e9087221b2009c38d1ebe0bac0118013022a47cc530402f871a00bc1c68f5f004610e47e6402f87d20f9c1188dc8804301441cc802105d600bc01a832500660e5c73a83ed018e004cab383391db9014619c805101ea3d7c04a91ff00f60bac318832321b22e9a07acf5f012a47fc03d802312a20474175931f0a3603d46c582fc81eb008c7e340ef81f6004a028cf5f1dba004c06383e907ce01ec0288d0880f70bac8f1807b0659039eac7826681930b7470692b501920db493f40d781864574521949a8193032476b8217148d032610e923c817719bc69640b38e061c145b940898112050c4a7407380e6474a00ec5b316f1002600e8008816303cc111800881430c64610409f9fae3d8c10983b927a641fa04dd3db19c5024616382cd15dd022e1168081868e007a03fc3450442007a03ecfc105b901ee28d944680f33e241238fce80bb050c08340458e0a3ea201fc24d10c9004e8e0820c8003000400c804500ba01f403f801300021c24a0c869d007e1ffc8bd82bd0d7624dc494869118d9017603f801300021c2401f87e9140e091c3bb4045800201143498691129a196c4a94045800e00fc44f891321e216bc970869d000201e40228663129901162f991431f1a3d8c02e839d25b6011203cc03f0002004c489889f25c21ffc33188b7129a0d7402083730d76254a022c03f10fe000457b853100f204dc1d18947211e4c744a08db3000d00fe3f88001007e502c331808a807f01143f8808b0fc2004c03d803f122223b2022c7e1002601ec03f8fd7042600fca2488ec807f1fc405080138026011401f8090808b000400c8001008a00fc0098657079617c4040893715ee19b47b18693031a0ee41da89d9025214d4a928d5f13e1020604080138002004c30b865704e60f2a040c09f002600fc51386930a06)))) (q (q (ReplayFast.packedGroup 6 0x1c5c006869d00bd03260398d4900e601fc03d805701d202440259451164a03fc9bb8eeb1bd23292048c0ad00e601fc03d80df01225144568868916de03fc3828067168901fe05680df00e60d1c00f807f194e2e0a03fc073068e015c1b880ad06ce02ac02580c9043e01fc7e140df81a2197c3328107002a01cc38b93d919c9034602b807301a21bdc51840d19a9601ce073807300ae043c089826501be2b64039810f01de02b4089826500ae039c06f8b8317a20ba49d18691293e1a9c73485f904aa42041a580d12925044e02b80e7022634d4087940b19c5044e08780e700ae037c59340e780e619a407380ad01de30845c2940b1656003434e8fd7043613547b140e780e6039c3318cea81df03bc087c66300e5023e3ab808e81df03bca0585f30d263d8c7eb8023076a042e094806f04c248c2077c05701ce132c67540e78cd201ca04fc3a50ed2005204dc1490aae1602039c057253e026c133807319da38c4704409b80e61934676407380ae1f4402b8ce700e61c1465a899b027901ce5ea805719ce25d46118b2d00e633cc16483570ca2323c04d8493002a027c133869f0e1e4f8a04fc5f30d2602a40948255013d026e596807319e6015c673897518460b245ea865110e20b2434986c301363d8c96d806e81bf17cc07740ada53e015a04dc69d0d3e039a048cb8300962e12034c3a90c1a041202bc057012201a405680df1706026c0458ce881bf026c8848ceb0ca633a2056c0ad01be041e32f864d19dd037e02b809101be0d1c85240df80ae1d3c80680890b5902b602b839100ae02449ed8733190e024402b870327b61a2c0568aaf23ba3392056c2210cbe308202bc05700d233b40488e090c9a099c2f18ce68123005402b809100d2199467640a18cca0052048c0150cca0d1c03489d519c501fe04880a080d3502c02b807f020e01a45968ab719e6266c1638cb50e0a323c3b682131fad01a6083852300fe042c9bf80690682037a034c10700d2194c6a18c1e80d302440838523021601a40878b0d0d1202b2087c091020e01a434380ad8a4602b4329800b27b632ca085ca9118e6167c54d410780fe041c07d8a96820f008c008801500fe19ac06fc2dd1656308418c80df0de204061b38d1e81f719ac00a407f80ae012c039c04119cd015e02b814b042601fc38086630cd233ac5958c8d156a1a4c0394057803238c402b40738be600e202bc6630cae19b4674801500ae01ca06fc5c1165501fe00c940b0cc601fa068c2e90fe61fe444087eb114a413c8788531171616bc2928cc880ff195c67486691c6233aa039cfd70426502c62287010cae2ca45598c1f14ae322a034cccf00e60d645ce806917aa0cfc03f822117a62d12034c07306b201a43318bd080e7333c0348a73156201cc3318ab680e70cfc03f822114b208b45594069a81601a4524835915b901a61ab835f14c5015e3ab807280a3198c0108e37180229dc75d8ba1060e1c9432b8c2b0bf201444fc8c1280a31c3427b87cf184a30744ce8cb100a249b4616868f1a5e2bca010c657060e198c39280d306ba037c15e802121e2226c44f87f100d2555418e86050bf21a54068958f0d66015a068c25520ca2f32034c06901a215ea034ccf50bf21a9ca4f85490dae2914a92936712f60122010c3070cc6195c06f82bd0e4a03ec01086910daa1b5c522875519ea17e4a4f8549048e54949b3897b25560d9c0248f88804303ec18386630cae037c06980692a2603b41ae870d0e4a555418e85f92b2209743028101144a3afc12382bf05d20082080c6bb00ae41da07dc3070cc6195c06985af01be0af41ae87250d3a41dc07d9555063a17e4359860500af1c940be95550a62005c183866302964a1c9b08217021632fc497805681f71a9c4e788ef19e901a638687fd271a01a206fc30701a60d743868373251a4a2c34e80699002220457b86630e4a19a407d869101be273c0348cf481bf0c1c06f854881f716bc29887252aaa05f429280f99d6a33dc65f85b3133a33aa06fc5af1002220457b85310a4a198c3928691293e01a463780490d5a080c0a540d38cc61c9456085f90cd222f456185e31571034634891b2804318e41ba84a508f61a940ea885f0041029e4cd801080bb5494ac740578d761afc72740499d1633e200dcc29003625fc024805d15f101264cd8c2f180a29f43a387691869006e4bf806d00c1005602480d101be00543a88563068e1cbc38b801b014e316a00dc0df009200543a883470ac61cbc38b8089188e006c545859d22d2015c3e78bb08167085452b401b802a0344a0a8048802b00440118bf300362a1c1ae80150e2604040688115031a0b348af928b0ffe1a743f8958f04aa556c003401b8202012407d80b30036034c033800681a703e407f40b380921c0c38280d301d2002a00ac107031a006c080810f02260b340249451011202cc00a411386aa2d0a087c107031a2b34164835b00360dc402482dd01120d1c07f8112820f01241c8810080370404024801b01f61a1434480d328a22b3200dc73906e2040402487170e26041c08a8999021e006c02f411587220122083c10128a2012438b80d30d0a352c0c6410198c2037e024864d01a6012c06f40fb87220632068c0d10d36034c02487432b62197c0c640d18d22034207cc0890091034601182dd021e) (q (ReplayFast.packedGroup 6 0x4e9c01d402d806e0064589802d00a60122016d3970059012601b80191626010c01080490059016601b802100322c4c02180498ac203da016c0370cc60064010803505de052c01b866300322c4c02185e3004200b43808a4d10c619a444f805324da03e487f40358296084c331870100a200d456a8b6b14ae296a021c03700322c4c021804900a70f842fc851526c21e4c4d382a4809300dc00c8b1300860f840a58793272d010e01b80191626010c0388021006e0064029805c80870084331803700321c9407f804900b2014c016926d01ce008401b801900b2014c01680df0cc61c9402480ff0e16010a029c66304e619cc028805316d5016601b866300321c9402480ff0e16052c02f949f0d4e016202fc617004200dc331802d00871f9c78b4021804207ac34a80430a06017601b86630c09010e01b8019162617e403a805f26c200dc02b802103d6017402180790b6602b400c80370c3a20e406940798cc61c0466c8bc9154e320475040438042127c01b801914462c4c043804280bb198c01b8019004207ac3348b90804300dc33180190e02008402b8075188a017c02e80791912014475d8b6b16f604649794079804200dc00c8b13188a01d402f8a2300f21a7483b806d011501e634a85f918fa19e202fc5f92a4a08d4359824080bb00dc00c80811625010e33187251c9231bc0248a68804300dc00c8a230d2a2c4c39280430d3a1a9c83b86691f6201740108e9c80bb198c39292830eb63a9405b8cbe808700dc00c8b13008601742f18e4906a6014202ec019006e010c37a86630e020174028803516922e445b58e250d0e019a02ec5f90d2a19e4224844b048209747728a230e4a1694941875b1c42036c04c8a7a808717e400c82412a4a18f201bc69300e63f5ca0580a9125601fc06895ad0d2601cc0548fd7043600dc51a940b1452010c02e80f50566355435986b11c8e02942fc8dcb12560e7c10994e501de01f402f8091001200dc16e8a4706ce0beca64817500f1017ead68693015200dc2d0850300be0b7425380da80fb01cc08881990afe0bfc06d874500fa129c39280090eb503d603980d12b5a1a4c0548fd7043600dc021805d125603bc7c6863f083e00247eb821b28160b748688c9481df1a9c021810881d3002448f40e78cc6299a071cdd11a6652aa06fcdf5271651f43a086fd0dee1dc47e840d184463f5a031c6950522018c14a40cb8d2206ec09440c98b12015a05bc553004d02b63348ebe80df0ed42f995ad0d26086c4da8e4700de04a204ac0951fad021e2d5855b010e01d453a89e881231c94380831b01ea02dc1cd408b8cda005433186692aae32fc040c5f926c100d6331805116a900160028c2f145e008c01a83430caa2e4c01283e119f2008c2a783430eb222fc72b837e806b00146178081172654240918337006a3bcc66d805717c628bc1a4929f19822b144cb87dd031e3c1c2b885c727ae213c45f806b1cba20ec1b0836313a232746ff887308b23c0a040c0351de6336c02b8005185e2f8c1a48cc10b2a23545628df502761d040e3818b276500d60028c2f068633e40028c2f004628bc3ac85a10ac2179a012c307004a099a002ccf9000a2b1401a805717c60d547208d0522be201404089bb011633042ca83e30e7902065f18cf9000a2b147208d05059a00d466d8ef32455001667c81a506e200d4040800517c5020659d803500ae16645f181171262384c3ff811f288a541a01acbe3006a336c67c80ad158a03240408b3b0ffe0b1491585af0122131466094450999024604087ff0fe220140568ac506ba0bdc0c592af0dc62704a22873c806b2f8c0658b3b19f2529c0c580810ffe00d43f885f728b60242065cbe319f2032669780c8815b33e40568be3185e3904064c035010102b624f8cf8806300c4222409180222e4a045c9bb023d009e0a480270c9e4f342c08d271ce623f2040d17b059a24c46828d2f167500d66828355145e1ffc3fe88050fe241cc95e82670bf200d42258c9d07c6011466084c51c5e2e4c38f8b1d0fae4c341738cdb069a1c440c582ed0e9500d66c08cdb0e221d2c3a485af0d3a0b5ca608c9d008a3302002c057145e2b142cc8117000a1c4c97c8d331725001602b8ac50b32045c0028cc1097a063c01a85af276100d602b8ac50b32045c6178005198200d40c7811f0102341416c91dc81034c9c00883a707820d9c78489971cdd00d60c785990f9e0d540918125128a2e4c38982e928be23543f787f30fe216d43f587ff03ee0c2c01a837280f7022c03d8c17012201ec60b808b01020e4402d4081845a18741838081011502468848b5080f701ec32f8c1280f7022c0258c170ca6016c03d8c10811730640458aed0cc6304c7eb82130e021a4c2f986691ec6195c5fe8c17073e016c05b867314e1022ea05843e810b0d9c065407f8d2617cc08540738cda0052006c00d28d609da02fc5bf0332021202ec69304fe017202bc08b00e601fc02b804b1842017c07d408b80fe015c04580d11841022e03f8057183a01fc02b80730c8e307c38b80e3183501fe011805f80e6017c9ed80570abe283c60f875121f6022c5a9405f80ae306c9bf807280af01cc03f8d43002a037c02b807f00e619ac1c88cea80af01fc039804b28a2032400a80570cd62caa02bc05700e603a404880ad00fe) (ReplayFast.packedGroup 6 0x47c043808f017a01f402483a90c9a058c3e5408f80e2047c02c812b022a00ac43187ff011e02544988042811f00ac02c812b022a01c408f8005011e193409b80a10bc601fa047c73d0fca218c3ff8931028a2442043c0d3010e0154059803480e301040058059005601c402080de80e30104095870500fe045443187ff1262001a02cc02b0106047402c80710d2e0104ad6922301fe3a243d280f30f5a062c00587051272001a038c11f00560164389811d01da218c39e87e90ffe1fe40479471211201c41238a06811f047407394072ab64f7409b405980b21c1408f8109011d016608e805901db020c33080fe80b3016494f805e80b300ac43187ff00b224c4090402b805604a408b8041026a1a3c03f408f8be6488c0479487022603cc04180ec827b010403f4135805604a408b80410161044e2f984a3290e51847cf8f8d09121b2a076c0ed0f59013608995ad027900ae026802b027e3f5c09a413f809a00ac10f8135800a1a2c05881410cc10136341804c805700ac0be807280571a0c0ba84bd005604fc026c135009a049209fc71305d21cd4341873902fe43c43a485b30d3a04fc12a955b0fe61fac43483090bda089c3148679026e574ca2992f7000a1a2c066413f8e261d2434e90f10b6616bc17482410cfa1b947c686f90de6574c2b58869000a1fa409f830b247203320bfc71305d2227c45087f110ea1facaad830904aa527c30f813682eb05f4069402b82ea05fc092802b00a105fe0be80d10162004402080050bc605c20bec68b02f7502c0024177843e4c0c6e8805082eb1adc0948685000a194ca28813682e7041400241578b66016a015c21f1ba1005e0158089002e051e0508004802f051c00b81431cd6183c1db83bf005602242618157026e1c745c04147828622643a185450056185418885fa8057266c0a184c30a8200ac928899106ca051a015c0890a8243bc0158173069204aa0b9c1730426005c6948e731d3105ce2a090ef0112001409b85ef0056045c2618173073e54620b9c11510c9051e2a090530776264426183e117864942090d29f01210436058800b17c21c1425e80670e1e15bc0b180788107020c2d485ab0b26037c058800700161c1409086f100fe1f44002810d02e10486345868f000a1f4403f40838b52020a087c7d10009020e04180de821b051c25e868b0b520694381859302422234402907302e600062db85b5021e037c086917b057e0b2c00041738b261d0c2b7874d0d3a56120b8c64d026d05be08d908880b34a7c02c416d816e0b3405e41699d8255520b3c051280e01ba0a2c071011a01ca035c023024654242b0806b117e0d0c52781e3030503260a280c882cb00640a284ee82c710ec98b8136820f0fc4083401587f200520b0c3ff0029057e205801482bb105c00a415b880a00520acc40f0029055e32c801482ab105400a41538cba00520a8c5690b99053e2b4836880af162c02b414d8b1a015a0a5c59100ad051e2d28056828b168c02b41418b42015a013c8e3004d01a63458068827f1c0c3b9412f8f1601b208cc50300ad04560978119133a0452067c02301f601e40088697021601d406f80a5009a1c4c1ae807f28e20b143ff88010fc21fac08a80b110c636b4371821306124d94067413d8d160012076c19700ad0096174871306aa218c446914d2b0e04343f4914f0b6e16d4076830903fa4192006c00d0049001600680048037003400d40cf801a033a09bc00d04cd04d60068a0a8267003425b4131801a375a097c00d1ad904b60068d5082570034172409d801a0272094c00d162d049600683e2823b0034333411b801a379208cc00d1f39045e0069444822b00349974113801a2712088c00d11c1043e0068a188217003450f4109801a277a083c00d0a7903e60068cac81ef003467040f5801a2f3a077c00d19a9039e0068ba481bf003461440db801a30d2069c00d18f503460068b6c819b003464240bd801a301205bc00d194502c60068c96815b003454c40a5801a2afa04cc00d159502560068a52812300345ab408b801a2dda043c00d163502060068b4080ff003459a407d801a2be203cc00d19fd01d60068b8c80e700345de4071801a2b92037c00d17d1017e0068b4c80bb00345e24059801a2b5a028c00d173101260068a7c80870034535403b801a2c8a01bc00d14b900d60068aa2804300346634019898a015a006c0192816006400680210cc6195c67a8d352aad00663348019001a008433186571a021a44a108cf4803300347eb807300de3d8a006c019001900ce01980f31735003632b800d006a3f5cad680730162008401b8669193d00de01b80351fae084c2f986930e0200e40108ac6806f00d4a0580210d5d003601a940b0042195c01d800d0cd22cf2006c03b006e00d4a0580210cae3f5c10987010086003453c876d180500362f986930042003405e8689193d010e0108669172900ee01a940b012900de32b80351fae084ca0585f30d260084380803700823e7c1cf8b31058a033201bc037167a0b3457a4037858a0b1c61840358cae198c0108b8f00a200d47479556806b198c01a8021188100d60398035005b1d641a188bf00d60a2476d4021806e006458980210086178c016803b029600d417a837c807700dc01080191626010c01686fd0b52016475285470346))) (q (ReplayFast.packedGroup 6 0x54c4a8f814a803b016c3298cd2803712a4000401781b203140038005096a363c0aa8ff28027057c7f9400b8002036406a800702a2004c00580111fee006c25480168037007c005c0010016036406280072682072c00284b506ce00666c7815d1fe5005e11681568027000425480d501b2001c0a8801d1fee00461b3800b816a0002004c3410021001e4ea8000800b001400091cd000e02ac09d91c101ae0712003c0010022008c4ea84a9000e002c37b86fb1a961cb439f8305007a470405f80c50186031c5ac8d950012370430980fb014233da004c0010dee1cb43a086fd137e5584004400ba1ce0002004c36700ae00a40ab8ff6800f000425489d5004600440b5804f02f201dc19990a9018e2d649db823907da0212002c347000300040028139001600040028007008200244cd80b10d1e033a005c005027a001e0098129000e0024095811510c6002c3ff80db28e20202009c0050002001c16e811b014e0402005c001000a266c07d4009800200144cd80072b5a16ac05c8a2b1c16040c30891de800b0014004800b000b008400d8147000a1c0c0038001002e009408a812d00264bcc066876900310096000812f028d008600d8147000a000400b868b022e01340668073115601b4056401b828e00042ad814302c9002600d80011266005c04d81490f1616ac0138f57039a028c0618b59012e52c40189193029e3f7455080088037018400040198002005c077855b02864ebc0b240138026001c0968125022a006400287030002005c97980f700ce03d200cc1310002006409280050e060454a69806700f1004e00380050002036c00d81528017002c0098117000e04ac08a80050e06000400b8879104a008403d8049017a1c44979808d229a037c2d7809f001210ec1814021822a045c00287030de1004e08b80070256045400287030002005c01d8711229a096c03f400b822e001c0958115000a1c0c005816f00f9002e381811510f21f8c003800b016e036c4f18098801704543818007140a01243a380bc80130064064400786920006004800100460cdc0038013004204da004c009000f00dc0034009804204dc000800b000e1adc01181270c360d0c00482fd136a02a439f8eda8043194c003400d81aa43aa005c0070016514401b400b826e002c0028647000d002e7608000800f001c005800d0002008c7479503024e0bf4744800502e20f6c1b7400d800e002c01080011d1e00943ab8075001a30e4a4f40258002008c3ab8e8f2a12042c019929f066a1a04002951d1e3e2a540238a3702e10086003800100463a3c0168001000e3a3c02095031736375473c950921b6081c0654007800e008404c835900dd0086000849f00f1002e1a18000800f008405b859b0e0a00ac449883f000e1a5403c80b70042000403581690232514425e8172800f02040108705005602dc2cd873d0eea00040058025026e00bc1098006805f008405b87050102002c34985f3005e00e404c402f8102002c000897500f10096349802311a64b14495821b01d1002e000802300421c1401580b70b36224c41f887910ce001404e821509b25554034812300d6542483480532419001ea81816680030004005802b000e045401080db01320d74012806f099a1ffc44f870521121cf43fc86950dda05dc002809d007d00960158001000e045400580210132036c1ae870502664222005c007022a00ac0128055059a0174005806722f61a74371811f0ffe03947c64025800e04540158705004a01240338042804b001c08a80010056009409680e7005e001c08a870500561cf43fc8653026e00d410f80378cbe001201ac5f90002018c12a955b1ba20242017c07d0236194c09b802f042608540028693258900be382873d0fca36b405e402586ba00ac26680ae80170154003803506ba0454015805d059a03040334007a53e00040158007001601740378705059a009408e90890b3601ca012c001000e0094037400b81ce001e04180010056001c06d805501221c14005802500fa0aa40c5813b038d009632f810e801701542cd80bc800f0004015800700a2022c38280670b360342003c00701fe0d54000813b1e52062ca2f87f10ffe0dcc0b6859b01e20082003c3670002020c0158007027600ac00587d1023d002e1aa936d1271001e08d82dd07bd000602c942f000a047c000805d01ce002c08a812d0086001c1d48072800f00ac449883f10f22094431889f0ffe0174012805f12ee03f40388006804b1a64844951325c2001c15e869d0eaa01c436c80fd09221194039400b80b2000469a80068003000494f800100220164a17811f0d3200ac08a812d10c61ffc005804922f60af48d980a480170164a17811f005e0004096802b022a3acc01281090016038c07c40259d66063c449883f0f7a0044a17800504ca12f44bb81b901fa04140de905501c20eac0498787108a041a000c059285e00bc000811f005600141328045004a022c7508034804b12f4012803711b616bc99380a0804b0454750804902220092022c0751d420292000c059005e50bc08f8d3501be03fc01581a506aa218c3ff8001021900be02c8071001600bc02c8071016100be02c817b00b201c4015808706aa01143fc864d026e527c12a802f20ca01d2043c05901be01c63aa81412011016602c8071000a) (q (ReplayFast.packedGroup 4 0x140038b89045208ac9bf800719f6309c1668fc325a24ad459b8b0905c60b741408ff31ff2173c06e8f2d04ca3eac23791e91fed004e0028acf0001003e0009341000b003c1bd80010396001c25680050031003e000837b000a363c0078fef002600547f6815901d50056000837b000a363c0078fef0026172c7f9815501d5003e1bd800502b6363a006c00b0c3a08ec006800506f6363c007956900274fa4ab380131fd9003e006837b0016187411d8003002e000430e9569091a469435a400d80022b3c000861d001600540078a0f0666003435a866f091e1234375400d8002003c507800b0c3a08ec00180070036000430e8015001e0034a8f8a0f001600745e089c91dfa3fc47fb856d0296053437a8376803b0054007800b0c3a08ec00186231d92407427e901a801b0004507800b0c3a08ec0018007141a272405d800c803702ec00bc6231ff10056000861d000e003c199801c801f1594000400b8002002c1bd937f06cd0036001862b251e13f4756400b8002022406c80c5000e002c0028d8f001a3fd42a8800f096a3fcc0af81611fda3b7c7f7400f800200146c7804b07220fb47f7801507823fb2006c001000a03542988017030e003c7d1400b80022c2c2b293411fea006c00580d5000e00347fb801d09fa13ec75e8fef1782) (ReplayFast.packedGroup 1 0x1068e000400480110002001400185651bb1000e000800516160004007800d0026002c11d800300ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37100 : (runProg 6 (evenMask 217) (s37100,get4 s37100 0) p37100).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h48 h52 h63 h64 h76 h80 h84 h90 h93 h94 h102 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u116 := (R u52 Z2666 52)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37100 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,(R Z7745 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),Z4639,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u52 Z1826 52),(R Z5602 u102 102),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6923 u31 31),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3860,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,Z4992,Z1103,Z1103⟩,⟨(R u71 Z2012 71),(R Z5719 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7158,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z387,Z4223,Z387,Z387⟩,⟨(R (R u90 Z1338 90) u122 122),Z5252,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2198,Z5854,Z2198,Z2198⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7356 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4470 u102 102),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5479,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2332,Z6823,Z2332,Z2332⟩,⟨Z3359,(R Z7594 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3671,(R Z7771 u31 31),(R u65 Z23 65)⟩,⟨Z909,Z4675,Z909,Z909⟩,⟨Z1849,Z5629,Z1849,Z1849⟩,⟨(R u52 Z2619 52),Z6986,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R Z296 u102 102),Z3883,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1141 7),Z5018,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2062,(R Z5745 u102 102),Z2062,Z2062⟩,⟨Z2832,Z7216,Z2832,Z2832⟩⟩,⟨⟨Z436,Z4334,Z436,Z436⟩,⟨Z1381,Z5282,Z1381,Z1381⟩,⟨Z2234,(R Z6577 u31 31),Z2234,Z2234⟩,⟨(R u121 Z3060 121),(R Z7418 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z650 u93 93),Z4503,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1717,(R Z5515 u93 93),Z1717,Z1717⟩,⟨(R u126 Z2377 126),(R Z6850 u31 31),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3417,Z7622,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3722,Z7808,(R u1 Z40 1)⟩,⟨(R u20 Z973 20),(R Z4923 u93 93),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1893,Z5664,Z1893,Z1893⟩,⟨(R Z2663 u116 116),Z7024,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4083,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u20 Z1189 20),Z5042,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u57 Z2099 57),Z5777,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u52 Z2897 52),(R Z7250 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4375 u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u76 Z1430 76),Z5310,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2270,Z6745,Z2270,Z2270⟩,⟨(R u126 Z3202 126),(R (R Z7457 u31 31) u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z687,(R Z4546 u102 102),Z687,Z687⟩,⟨(R Z1759 u102 102),(R Z5546 u93 93),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2432,Z6874,Z2432,Z2432⟩,⟨Z3469,Z7677,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3757,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1062 117),(R Z4967 u93 93),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1948,(R Z5688 u48 48),Z1948,Z1948⟩,⟨(R u52 Z2680 52),(R Z7118 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u7 Z336 7),Z4113,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1232,(R Z5229 u93 93),Z1232,Z1232⟩,⟨Z2161,Z5814,Z2161,Z2161⟩,⟨(R u57 Z2936 57),Z7280,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u76 Z526 76),Z4430,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1584,Z5448,Z1584,Z1584⟩,⟨(R u76 Z2286 76),Z6793,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3319,Z7548,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z746 71),Z4590,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1799,(R Z5574 u93 93),Z1799,Z1799⟩,⟨Z2501,Z6897,Z2501,Z2501⟩,⟨Z3528,Z7720,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3633,(R Z7751 u28 28),(R u1 Z9 1)⟩,⟨(R u65 Z849 65),(R Z4651 u48 48),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u52 Z1830 52),Z5611,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2572 52),Z6928,(R u52 Z2572 52),(R u52 Z2572 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3866,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1115,Z4996,Z1115,Z1115⟩,⟨(R u71 Z2019 71),(R Z5726 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2787 62),(R Z7178 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u1 Z396 1),Z4231,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5258 u102 102),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2210,Z6029,Z2210,Z2210⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7362 u31 31),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4475,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u1 Z1666 1),(R Z5489 u48 48),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2342 u125 125),Z6833,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3376,(R Z7601 u31 31),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3679,(R Z7778 u31 31),(R u65 Z27 65)⟩,⟨(R u20 Z919 20),Z4684,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1857,(R Z5636 u48 48),Z1857,Z1857⟩,⟨Z2626,(R Z6995 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R u7 Z304 7),Z3914,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),Z5024,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2075,Z5756,Z2075,Z2075⟩,⟨(R u117 Z2854 117),(R Z7229 u31 31),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4343 u48 48),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1387,Z5287,Z1387,Z1387⟩,⟨Z2238,(R Z6722 u31 31),Z2238,Z2238⟩,⟨Z3107,(R Z7439 u80 80),Z3107,Z3107⟩⟩,⟨⟨Z654,Z4507,Z654,Z654⟩,⟨Z1729,(R Z5522 u93 93),Z1729,Z1729⟩,⟨(R u126 Z2390 126),Z6856,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3425,Z7637,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3732,Z7823,(R u1 Z44 1)⟩,⟨(R u52 (R u20 Z980 20) 52),Z4929,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R u117 Z1911 117),Z5669,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u52 Z2668 52),Z7045,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 Z324 71),Z4091,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1197,Z5049,Z1197,Z1197⟩,⟨(R u121 Z2119 121),Z5790,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2912,(R Z7256 u28 28),Z2912,Z2912⟩⟩,⟨⟨(R u90 Z485 90),(R Z4391 u93 93),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u76 Z1439 76),(R Z5425 u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2274,Z6758,Z2274,Z2274⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z7490,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4558,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R Z1763 u102 102),(R Z5553 u93 93),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2449,Z6885,Z2449,Z2449⟩,⟨Z3475,(R Z7698 u31 31),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3823,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,(R Z4974 u93 93),Z1079,Z1079⟩,⟨(R u7 Z1981 7),Z5695,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u52 (R u20 Z2684 20) 52),(R Z7131 u28 28),(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩⟩,⟨⟨(R u7 Z340 7),Z4195,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),(R Z5236 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2177,Z5823,Z2177,Z2177⟩,⟨(R u57 Z2941 57),(R Z7301 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z545,Z4439,Z545,Z545⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5457 u48 48) u102 102),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2295,Z6800,Z2295,Z2295⟩,⟨Z3324,Z7572,Z3324,Z3324⟩⟩,⟨⟨Z761,Z4602,Z761,Z761⟩,⟨Z1814,(R Z5584 u93 93),Z1814,Z1814⟩,⟨(R Z2505 u80 80),(R Z6902 u80 80),(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3574,Z7727,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3644,(R Z7756 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),(R Z4656 u48 48),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u52 Z1834 52),(R Z5618 u48 48),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2605,(R Z6940 u80 80),Z2605,Z2605⟩⟩,⟨⟨Z269,Z3875,Z269,Z269⟩,⟨(R Z1124 u94 94),(R Z5004 u102 102),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2030,(R (R Z5732 u48 48) u102 102),Z2030,Z2030⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7190 u80 80),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4248,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1369,(R Z5262 u102 102),Z1369,Z1369⟩,⟨Z2221,Z6145,Z2221,Z2221⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7383,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z620,Z4482,Z620,Z620⟩,⟨(R u65 Z1694 65),Z5496,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2347 u125 125),(R Z6840 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3384,Z7609,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3692,(R Z7783 u31 31),(R u65 Z31 65)⟩,⟨Z958,Z4699,Z958,Z958⟩,⟨Z1866,Z5644,Z1866,Z1866⟩,⟨Z2655,(R Z7001 u31 31),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z308 7),Z4056,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1169 71),Z5030,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2079 u102 102),Z5762,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u117 Z2863 117),Z7240,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4351,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1391,(R Z5293 u48 48),Z1391,Z1391⟩,⟨Z2242,Z6731,Z2242,Z2242⟩,⟨(R (R Z3121 u116 116) u122 122),(R (R Z7446 u28 28) u80 80),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z663,(R Z4518 u102 102),Z663,Z663⟩,⟨Z1736,(R Z5527 u93 93),Z1736,Z1736⟩,⟨Z2412,Z6862,Z2412,Z2412⟩,⟨Z3441,(R Z7655 u31 31),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3738,Z7834,(R u65 Z64 65)⟩,⟨(R u52 (R u20 Z989 20) 52),Z4934,(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z1927,Z5675,Z1927,Z1927⟩,⟨(R u52 Z2672 52),Z7062,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u71 Z328 71),Z4099,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1212,Z5214,Z1212,Z1212⟩,⟨(R u121 Z2126 121),(R Z5797 u48 48),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2924,(R Z7260 u31 31),Z2924,Z2924⟩⟩,⟨⟨(R Z514 u12 12),(R Z4404 u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1472 u61 61),Z5434,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u76 Z2278 76),(R Z6770 u31 31),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 Z3302 126),(R Z7513 u31 31),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4566,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1787,(R Z5560 u93 93),Z1787,Z1787⟩,⟨(R Z2453 u127 127),Z6889,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3510,Z7706,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z141,Z3832,Z141,Z141⟩,⟨Z1086,Z4982,Z1086,Z1086⟩,⟨(R u7 Z1990 7),Z5705,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2757 117),(R Z7139 u31 31),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z344 7),Z4203,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),(R Z5240 u48 48),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2186 u122 122),Z5830,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7326,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u76 Z580 76),Z4450,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1606,(R Z5466 u48 48),Z1606,Z1606⟩,⟨(R Z2318 u61 61),(R Z6809 u31 31),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3333,Z7582,Z3333,Z3333⟩⟩,⟨⟨(R (R Z781 u12 12) u48 48),Z4611,(R (R Z781 u12 12) u48 48),(R (R Z781 u12 12) u48 48)⟩,⟨Z1818,Z5590,Z1818,Z1818⟩,⟨(R u121 Z2535 121),Z6909,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3591,(R (R Z7735 u28 28) u31 31),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R Z7763 u28 28),(R u65 Z19 65)⟩,⟨Z897,(R Z4665 u48 48),Z897,Z897⟩,⟨(R u52 Z1838 52),Z5623,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R Z2611 u122 122),Z6965,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z287,Z3879,Z287,Z287⟩,⟨Z1129,(R Z5010 u102 102),Z1129,Z1129⟩,⟨(R Z2054 u48 48),(R Z5738 u102 102),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u126 Z2813 126),(R Z7195 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4324,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1376,(R Z5270 u48 48),Z1376,Z1376⟩,⟨Z2226,(R Z6325 u80 80),Z2226,Z2226⟩,⟨(R u121 Z3047 121),(R Z7412 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z638,Z4494,Z638,Z638⟩,⟨(R u65 Z1701 65),Z5506,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2358 62),(R Z6844 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3390,Z7615,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3708,(R Z7793 u31 31),(R u1 Z36 1)⟩,⟨(R Z967 u84 84),Z4704,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1870 u116 116),(R Z5657 u102 102),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2659,(R Z7006 u31 31),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z315 7),(R Z4068 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),(R Z5036 u48 48),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,(R Z5769 u48 48),Z2083,Z2083⟩,⟨(R u52 Z2884 52),Z7245,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u90 Z476 90),Z4360,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5300,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2256,Z6741,Z2256,Z2256⟩,⟨(R u62 Z3192 62),(R (R Z7453 u31 31) u80 80),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z675,(R (R Z4528 u48 48) u102 102),Z675,Z675⟩,⟨Z1752,(R (R Z5537 u93 93) u102 102),Z1752,Z1752⟩,⟨(R u63 Z2418 63),Z6866,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3449,Z7669,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3752,Z7843,(R u65 Z68 65)⟩,⟨Z1028,Z4958,Z1028,Z1028⟩,⟨Z1937,Z5681,Z1937,Z1937⟩,⟨(R u52 (R u20 Z2676 20) 52),(R Z7076 u80 80),(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩⟩,⟨⟨(R u71 Z332 71),Z4104,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1228,(R Z5222 u93 93),Z1228,Z1228⟩,⟨Z2145,Z5804,Z2145,Z2145⟩,⟨Z2928,Z7267,Z2928,Z2928⟩⟩,⟨⟨Z519,Z4422,Z519,Z519⟩,⟨(R u62 Z1510 62),(R Z5443 u102 102),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2282,(R (R Z6783 u28 28) u80 80),Z2282,Z2282⟩,⟨(R u126 Z3306 126),(R Z7531 u31 31),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4579,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1791,(R (R Z5567 u48 48) u93 93),Z1791,Z1791⟩,⟨Z2486,Z6893,Z2486,Z2486⟩,⟨Z3522,Z7714,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z194,Z3840,Z194,Z194⟩,⟨Z1099,Z4986,Z1099,Z1099⟩,⟨(R u7 Z1996 7),(R Z5714 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7148,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4212 u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z1322 90),Z5245,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2191,(R Z5841 u48 48),Z2191,Z2191⟩,⟨(R u121 Z2961 121),Z7347,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z587 76),Z4459,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1650,(R Z5474 u48 48),Z1650,Z1650⟩,⟨Z2323,Z6813,Z2323,Z2323⟩,⟨Z3351,(R Z7590 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z811,(R Z4624 u48 48),Z811,Z811⟩,⟨Z1822,Z5596,Z1822,Z1822⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6917 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3596,(R (R Z7740 u28 28) u31 31),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3617,(R Z7748 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),Z4643,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1827,(R Z5603 u102 102),Z1827,Z1827⟩,⟨Z2560,Z6925,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3861,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,Z4993,Z1105,Z1105⟩,⟨(R u71 Z2013 71),(R Z5720 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2772,Z7160,Z2772,Z2772⟩⟩,⟨⟨(R u1 Z389 1),Z4224,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5253,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2202,Z5855,Z2202,Z2202⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7357 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4471 u102 102),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5482,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2334,(R Z6829 u28 28),Z2334,Z2334⟩,⟨Z3372,(R Z7596 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3674,(R Z7772 u31 31),(R u65 Z24 65)⟩,⟨(R u90 Z910 90),Z4676,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1851,Z5630,Z1851,Z1851⟩,⟨(R u52 Z2620 52),(R (R Z6992 u28 28) u31 31),(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R Z297 u102 102),Z3885,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1145 7),Z5019,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2064,(R Z5750 u102 102),Z2064,Z2064⟩,⟨(R u63 Z2834 63),(R Z7217 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z440,Z4336,Z440,Z440⟩,⟨Z1384,Z5283,Z1384,Z1384⟩,⟨Z2235,Z6713,Z2235,Z2235⟩,⟨(R Z3069 u127 127),(R Z7428 u80 80),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z651 u93 93),Z4504,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1723,(R Z5516 u93 93),Z1723,Z1723⟩,⟨(R u126 Z2380 126),(R Z6851 u31 31),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3420,Z7623,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3725,Z7812,(R u1 Z41 1)⟩,⟨(R u52 (R u20 Z974 20) 52),Z4924,(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨(R Z1894 u53 53),(R Z5665 u48 48),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2664 u116 116),Z7026,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4084,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1191,Z5044,Z1191,Z1191⟩,⟨(R u121 Z2112 121),Z5780,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2902 u64 64),(R Z7251 u28 28),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z4379 u93 93) u102 102),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5419 u93 93),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2271,(R Z6755 u31 31),Z2271,Z2271⟩,⟨(R u126 Z3207 126),(R Z7462 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z696,(R Z4547 u102 102),Z696,Z696⟩,⟨(R Z1760 u102 102),(R Z5548 u93 93),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2434,Z6875,Z2434,Z2434⟩,⟨Z3470,(R (R Z7688 u28 28) u31 31),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3763,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1070 u93 93),(R Z4971 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1949,(R Z5690 u48 48),Z1949,Z1949⟩,⟨(R u52 (R u20 Z2681 20) 52),Z7122,(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩⟩,⟨⟨(R u7 Z337 7),Z4114,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1233 u84 84),(R Z5230 u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2162,(R Z5817 u48 48),Z2162,Z2162⟩,⟨(R u57 Z2937 57),(R (R Z7297 u28 28) u80 80),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u76 Z529 76),Z4431,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1585,Z5449,Z1585,Z1585⟩,⟨(R u76 Z2287 76),Z6795,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3321,Z7554,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z748 71),(R Z4594 u48 48),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1805,(R Z5575 u93 93),Z1805,Z1805⟩,⟨(R Z2502 u80 80),Z6898,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3531,Z7722,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3635,(R Z7753 u28 28),(R u1 Z11 1)⟩,⟨(R u65 Z851 65),(R Z4652 u48 48),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1831,Z5612,Z1831,Z1831⟩,⟨(R u52 Z2576 52),(R (R Z6936 u28 28) u80 80),(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z247,Z3868,Z247,Z247⟩,⟨Z1118,Z4997,Z1118,Z1118⟩,⟨(R u71 Z2021 71),(R Z5727 u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2789 62),(R Z7179 u31 31),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4232,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5259 u102 102),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2212,Z6057,Z2212,Z2212⟩,⟨(R u57 Z3021 57),(R Z7364 u31 31),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z599,Z4477,Z599,Z599⟩,⟨(R u1 Z1672 1),(R Z5491 u48 48),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2344 u125 125),Z6834,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3378,(R Z7604 u31 31),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3689,(R Z7779 u31 31),(R u65 Z28 65)⟩,⟨(R u20 Z922 20),Z4686,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1859,Z5638,Z1859,Z1859⟩,⟨Z2632,(R Z6996 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z305 7),Z3939,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1163 71),Z5026,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2076,Z5758,Z2076,Z2076⟩,⟨(R u117 Z2855 117),Z7232,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4344 u48 48),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1388,Z5289,Z1388,Z1388⟩,⟨Z2239,Z6724,Z2239,Z2239⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7443 u80 80),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z655,Z4508,Z655,Z655⟩,⟨Z1732,(R Z5523 u93 93),Z1732,Z1732⟩,⟨(R u126 Z2393 126),Z6857,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3427,(R (R Z7643 u28 28) u31 31),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,Z7827,(R u1 Z45 1)⟩,⟨(R u20 Z982 20),(R Z4930 u48 48),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u117 Z1914 117),Z5670,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u52 Z2669 52),Z7052,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u71 Z325 71),Z4092,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u20 Z1199 20),Z5054,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u121 Z2121 121),Z5791,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2913,(R Z7257 u31 31),Z2913,Z2913⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4396 u48 48) u93 93),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5426 u93 93),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u76 Z2275 76),Z6759,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z7491 u28 28),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z703 u94 94),Z4559,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1764 u102 102),(R Z5554 u93 93),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2450 u127 127),(R Z6886 u80 80),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3503,(R Z7699 u31 31),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3824,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1080,(R Z4977 u93 93),Z1080,Z1080⟩,⟨(R u7 Z1984 7),Z5696,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u52 (R u20 Z2685 20) 52),(R Z7132 u28 28),(R u52 (R u20 Z2685 20) 52),(R u52 (R u20 Z2685 20) 52)⟩⟩,⟨⟨(R u7 Z341 7),Z4196,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5237,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2180,Z5825,Z2180,Z2180⟩,⟨(R u57 Z2945 57),(R Z7303 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4443 u48 48),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5458 u102 102),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2308,Z6802,Z2308,Z2308⟩,⟨Z3325,(R Z7578 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z772,Z4603,Z772,Z772⟩,⟨Z1815,(R Z5587 u102 102),Z1815,Z1815⟩,⟨(R Z2506 u80 80),Z6905,(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3575,Z7729,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R Z7759 u28 28),(R u1 Z15 1)⟩,⟨Z864,(R Z4662 u48 48),Z864,Z864⟩,⟨(R u52 Z1835 52),Z5619,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6942 u80 80),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨Z270,Z3876,Z270,Z270⟩,⟨(R Z1126 u94 94),(R (R Z5005 u48 48) u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2042,(R (R Z5733 u48 48) u102 102),Z2042,Z2042⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7191 u80 80),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4315 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1372,(R Z5263 u102 102),Z1372,Z1372⟩,⟨Z2222,Z6209,Z2222,Z2222⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7385,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z621,(R Z4485 u48 48),Z621,Z621⟩,⟨(R u65 Z1695 65),Z5497,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2348,(R Z6841 u28 28),Z2348,Z2348⟩,⟨Z3385,Z7612,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3694,(R Z7787 u31 31),(R u65 Z32 65)⟩,⟨Z961,Z4700,Z961,Z961⟩,⟨(R Z1867 u116 116),Z5645,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2656,(R Z7002 u31 31),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z309 7),Z4063,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1171 71),Z5031,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2080 u102 102),Z5763,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u117 Z2864 117),Z7241,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u76 Z470 76),Z4352,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1392,(R Z5295 u48 48),Z1392,Z1392⟩,⟨Z2244,Z6735,Z2244,Z2244⟩,⟨(R (R Z3123 u116 116) u122 122),(R (R Z7447 u28 28) u80 80),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z666,(R Z4523 u102 102),Z666,Z666⟩,⟨Z1740,(R Z5529 u93 93),Z1740,Z1740⟩,⟨(R u63 Z2413 63),Z6863,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3443,(R Z7656 u31 31),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3739,Z7836,(R u65 Z65 65)⟩,⟨(R (R u20 Z991 20) u28 28),Z4935,(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨Z1928,Z5677,Z1928,Z1928⟩,⟨(R u52 (R u20 Z2673 20) 52),Z7064,(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩⟩,⟨⟨(R u71 Z329 71),Z4100,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1217,(R Z5215 u48 48),Z1217,Z1217⟩,⟨(R u121 Z2128 121),(R Z5799 u48 48),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2925 u116 116),(R Z7261 u31 31),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4411 u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5435,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2279,Z6772,Z2279,Z2279⟩,⟨(R u126 Z3303 126),Z7516,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4567,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1788,(R Z5561 u93 93),Z1788,Z1788⟩,⟨Z2481,Z6890,Z2481,Z2481⟩,⟨Z3517,Z7708,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3833,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1088,Z4983,Z1088,Z1088⟩,⟨(R u7 Z1992 7),(R Z5709 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2758 117),(R Z7140 u31 31),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z361 71),Z4206,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),Z5241,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2187 u122 122),Z5835,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z2955 121),(R Z7333 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z581 76),Z4451,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5467,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R Z2319 u61 61),Z6810,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3337,Z7584,Z3337,Z3337⟩⟩,⟨⟨(R Z782 u48 48),Z4614,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1819,(R Z5591 u48 48),Z1819,Z1819⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6911,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3593,(R (R Z7736 u28 28) u31 31),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3661,(R Z7765 u28 28),(R u65 Z20 65)⟩,⟨(R u90 Z899 90),(R Z4666 u48 48),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1845,(R Z5625 u48 48),Z1845,Z1845⟩,⟨(R (R Z2612 u116 116) u122 122),Z6976,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨Z290,Z3880,Z290,Z290⟩,⟨(R u7 Z1132 7),Z5013,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2055 u48 48),(R Z5740 u102 102),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u126 Z2816 126),(R Z7196 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4327 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1377,Z5275,Z1377,Z1377⟩,⟨Z2230,(R Z6409 u28 28),Z2230,Z2230⟩,⟨(R u121 Z3048 121),(R (R Z7413 u28 28) u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z646 u93 93),Z4495,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1703 65),(R Z5509 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2365 62),(R Z6845 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3412,Z7618,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3710,Z7798,(R u1 Z37 1)⟩,⟨(R Z968 u84 84),Z4722,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1871,(R Z5658 u102 102),Z1871,Z1871⟩,⟨(R Z2660 u116 116),Z7009,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4071,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1177,(R Z5037 u48 48),Z1177,Z1177⟩,⟨(R u57 Z2086 57),(R Z5771 u48 48),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u52 Z2885 52),Z7247,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4362,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u90 Z1424 90),Z5301,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2264 u12 12) u48 48),Z6742,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R u62 Z3193 62),(R (R Z7454 u31 31) u80 80),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z676,(R Z4530 u102 102),Z676,Z676⟩,⟨Z1753,(R (R Z5539 u93 93) u102 102),Z1753,Z1753⟩,⟨(R Z2423 u48 48),Z6869,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3451,Z7673,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3753,Z7847,(R u65 Z69 65)⟩,⟨(R Z1046 u53 53),Z4960,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1939,Z5682,Z1939,Z1939⟩,⟨(R u52 Z2677 52),(R Z7097 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u71 Z333 71),Z4110,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1229 u84 84),(R Z5223 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2151,Z5805,Z2151,Z2151⟩,⟨(R Z2929 u116 116),Z7272,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u76 Z520 76),Z4423,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u62 Z1515 62),Z5444,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u76 Z2283 76),(R Z6786 u80 80),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R Z3315 u127 127),(R Z7533 u31 31),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u7 Z723 7),Z4582,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1794,(R (R Z5569 u48 48) u93 93),Z1794,Z1794⟩,⟨Z2488,Z6894,Z2488,Z2488⟩,⟨Z3524,Z7717,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3854,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1100,Z4988,Z1100,Z1100⟩,⟨(R u7 Z1997 7),(R Z5715 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7153,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),Z4215,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u90 Z1328 90),(R Z5247 u102 102),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2194,(R Z5844 u48 48),Z2194,Z2194⟩,⟨(R u121 Z2962 121),Z7349,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z588 76),Z4462,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5475,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2325,Z6814,Z2325,Z2325⟩,⟨Z3352,(R Z7591 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z817 1),Z4627,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1823,(R Z5598 u102 102),Z1823,Z1823⟩,⟨(R u121 Z2547 121),Z6919,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3613,(R Z7741 u28 28),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3619,(R Z7749 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),Z4644,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u52 Z1828 52),(R Z5606 u102 102),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2561 52),Z6926,(R u52 Z2561 52),(R u52 Z2561 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3863,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,Z4994,Z1108,Z1108⟩,⟨(R u71 Z2016 71),(R Z5723 u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2783 62),Z7162,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4227 u48 48),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5255,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2204,Z5860,Z2204,Z2204⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7358 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4472 u102 102),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1659,Z5485,Z1659,Z1659⟩,⟨Z2336,(R Z6830 u31 31),Z2336,Z2336⟩,⟨Z3373,(R Z7598 u31 31),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3675,(R Z7776 u31 31),(R u65 Z25 65)⟩,⟨(R Z913 u84 84),Z4681,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1853,(R Z5632 u48 48),Z1853,Z1853⟩,⟨(R u52 Z2623 52),(R Z6993 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R Z298 u102 102),Z3886,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1148 7),(R Z5022 u48 48),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2073,(R Z5754 u48 48),Z2073,Z2073⟩,⟨(R Z2848 u53 53),(R Z7218 u31 31),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z447,Z4340,Z447,Z447⟩,⟨Z1385,(R Z5285 u48 48),Z1385,Z1385⟩,⟨Z2236,Z6715,Z2236,Z2236⟩,⟨Z3071,(R (R Z7435 u31 31) u80 80),Z3071,Z3071⟩⟩,⟨⟨Z652,Z4505,Z652,Z652⟩,⟨Z1724,(R Z5519 u93 93),Z1724,Z1724⟩,⟨(R u126 Z2384 126),(R Z6852 u31 31),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3422,Z7627,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3727,Z7818,(R u1 Z42 1)⟩,⟨(R u20 Z976 20),Z4925,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1897 u53 53),Z5666,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2665,Z7042,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z321 71),Z4086,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u20 Z1193 20),Z5045,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 Z2115 121),Z5781,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2907,(R Z7252 u28 28),Z2907,Z2907⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4380 u93 93) u102 102),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u90 Z1433 90),(R Z5423 u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u76 Z2272 76),Z6756,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7474 u80 80),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4548 u102 102),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R Z1761 u102 102),(R Z5549 u93 93),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2440,Z6878,Z2440,Z2440⟩,⟨Z3471,(R Z7691 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3778,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,(R (R Z4972 u48 48) u93 93),Z1076,Z1076⟩,⟨Z1950,(R Z5691 u48 48),Z1950,Z1950⟩,⟨(R u52 (R u20 Z2682 20) 52),(R (R Z7128 u28 28) u31 31),(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩⟩,⟨⟨(R u7 Z338 7),Z4115,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1234 u84 84),(R Z5233 u93 93),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2171,(R Z5820 u48 48),Z2171,Z2171⟩,⟨(R u57 Z2939 57),(R (R Z7298 u31 31) u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z535,Z4434,Z535,Z535⟩,⟨(R Z1600 u93 93),Z5451,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u76 Z2288 76),(R Z6796 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3322,Z7557,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z749 71),(R Z4595 u48 48),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1808,(R Z5578 u93 93),Z1808,Z1808⟩,⟨(R Z2503 u80 80),Z6900,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3534,Z7723,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R Z7754 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R Z4654 u48 48),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u52 Z1832 52),Z5614,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2585,(R (R Z6937 u31 31) u80 80),Z2585,Z2585⟩⟩,⟨⟨Z267,Z3873,Z267,Z267⟩,⟨Z1121,Z4999,Z1121,Z1121⟩,⟨(R u71 Z2022 71),(R Z5729 u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2790 62),Z7182,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u1 Z402 1),Z4235,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1365 u28 28),(R Z5260 u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2217,(R Z6061 u28 28),Z2217,Z2217⟩,⟨(R u57 Z3022 57),(R Z7365 u31 31),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z605,Z4478,Z605,Z605⟩,⟨(R u65 Z1689 65),(R Z5492 u48 48),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2345 u125 125),Z6835,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3380,Z7606,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3690,(R Z7781 u31 31),(R u65 Z29 65)⟩,⟨(R u20 Z926 20),Z4687,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1862,Z5640,Z1862,Z1862⟩,⟨Z2651,(R Z6997 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z306 7),Z3955,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),Z5027,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2077 u102 102),Z5759,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z2857,Z7237,Z2857,Z2857⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4347,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1389,Z5290,Z1389,Z1389⟩,⟨Z2240,Z6725,Z2240,Z2240⟩,⟨(R (R Z3119 u116 116) u122 122),(R (R (R Z7444 u28 28) u31 31) u80 80),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z656,(R Z4514 u102 102),Z656,Z656⟩,⟨Z1734,(R (R Z5525 u48 48) u93 93),Z1734,Z1734⟩,⟨(R Z2396 u102 102),Z6858,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3428,(R Z7646 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,Z7829,(R u65 Z62 65)⟩,⟨(R u52 (R u20 Z983 20) 52),Z4931,(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R Z1919 u102 102),(R Z5673 u48 48),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u52 (R u20 Z2670 20) 52),(R Z7058 u28 28),(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4095 u48 48),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u20 Z1200 20),Z5210,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u121 Z2123 121),Z5794,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2914,(R Z7258 u31 31),Z2914,Z2914⟩⟩,⟨⟨Z493,(R Z4399 u93 93),Z493,Z493⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5429 u93 93),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2276,Z6760,Z2276,Z2276⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z7495,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4562 u48 48),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1765,(R Z5556 u93 93),Z1765,Z1765⟩,⟨(R Z2451 u127 127),Z6887,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3505,(R Z7700 u31 31),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3825,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,Z4979,Z1082,Z1082⟩,⟨(R u7 Z1986 7),Z5699,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u52 (R u20 Z2686 20) 52),(R Z7133 u28 28),(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4199 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5238,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2183 u122 122),Z5826,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z2946 57),Z7314,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z575 76),Z4446,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1604 u127 127),(R Z5462 u102 102),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2310,Z6807,Z2310,Z2310⟩,⟨Z3326,(R Z7579 u31 31),Z3326,Z3326⟩⟩,⟨⟨(R Z779 u12 12),Z4604,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1816,Z5588,Z1816,Z1816⟩,⟨Z2507,Z6906,Z2507,Z2507⟩,⟨Z3579,(R (R Z7733 u28 28) u31 31),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3647,(R Z7760 u28 28),(R u1 Z16 1)⟩,⟨(R u20 Z877 20),(R Z4663 u48 48),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1836,Z5620,Z1836,Z1836⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6950 u31 31),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨Z272,Z3877,Z272,Z272⟩,⟨(R Z1127 u94 94),(R Z5006 u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2052 u48 48),(R (R Z5735 u48 48) u102 102),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R (R Z7193 u31 31) u80 80),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4319,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1373,(R Z5265 u102 102),Z1373,Z1373⟩,⟨Z2223,Z6245,Z2223,Z2223⟩,⟨(R u57 Z3032 57),Z7387,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z629,(R Z4486 u48 48),Z629,Z629⟩,⟨(R u65 Z1698 65),Z5500,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2354 62),(R Z6842 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3386,Z7613,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3696,(R Z7790 u31 31),(R u65 Z33 65)⟩,⟨(R Z964 u84 84),Z4702,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1868 u116 116),Z5650,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2657,(R Z7003 u31 31),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z312 7),Z4064,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1172 71),Z5033,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2081,Z5766,Z2081,Z2081⟩,⟨(R Z2876 u127 127),Z7242,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u90 Z472 90),Z4358,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1393,(R Z5296 u48 48),Z1393,Z1393⟩,⟨Z2245,(R Z6738 u28 28),Z2245,Z2245⟩,⟨(R u62 Z3188 62),(R (R Z7448 u28 28) u80 80),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z667,(R (R Z4526 u48 48) u102 102),Z667,Z667⟩,⟨Z1741,(R Z5530 u93 93),Z1741,Z1741⟩,⟨(R u63 Z2415 63),Z6864,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3445,Z7661,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3741,Z7839,(R u65 Z66 65)⟩,⟨Z1023,(R Z4952 u93 93),Z1023,Z1023⟩,⟨Z1931,Z5678,Z1931,Z1931⟩,⟨(R u52 Z2674 52),(R (R Z7072 u28 28) u80 80),(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u71 Z330 71),Z4102,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1223,Z5216,Z1223,Z1223⟩,⟨Z2131,(R Z5800 u48 48),Z2131,Z2131⟩,⟨(R Z2926 u116 116),(R Z7262 u31 31),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4415 u93 93),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u62 Z1504 62),Z5437,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2280,Z6773,Z2280,Z2280⟩,⟨(R u126 Z3304 126),(R (R Z7522 u28 28) u31 31),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4571,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1789,(R Z5564 u93 93),Z1789,Z1789⟩,⟨Z2482,(R Z6891 u28 28),Z2482,Z2482⟩,⟨Z3519,Z7712,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3835,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1097,(R Z4984 u48 48),Z1097,Z1097⟩,⟨(R u7 Z1993 7),(R (R Z5710 u48 48) u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2761 117),(R Z7141 u31 31),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z363 71),Z4207,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 Z1316 90),Z5242,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2188 u122 122),(R Z5838 u48 48),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z2956 121),(R Z7334 u31 31),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z582 76),Z4452,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5470,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R Z2320 u61 61),Z6811,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3339,(R (R Z7588 u28 28) u31 31),Z3339,Z3339⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z4615,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1820,Z5592,Z1820,Z1820⟩,⟨(R u121 Z2541 121),Z6914,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3594,(R (R Z7737 u28 28) u31 31),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R Z7767 u28 28),(R u65 Z21 65)⟩,⟨(R u90 Z907 90),(R Z4667 u48 48),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1846,Z5626,Z1846,Z1846⟩,⟨Z2613,(R Z6982 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z294,Z3881,Z294,Z294⟩,⟨(R u7 Z1135 7),(R Z5014 u48 48),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2056 u48 48),(R Z5741 u102 102),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2825,(R Z7201 u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z430 65),(R Z4328 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1378,(R Z5278 u48 48),Z1378,Z1378⟩,⟨Z2232,(R Z6493 u28 28),Z2232,Z2232⟩,⟨(R u121 Z3058 121),(R Z7416 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z647,Z4496,Z647,Z647⟩,⟨(R u65 Z1704 65),(R Z5513 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2367 62),(R Z6848 u31 31),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3413,Z7619,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3712,Z7799,(R u1 Z38 1)⟩,⟨Z969,Z4723,Z969,Z969⟩,⟨Z1873,(R Z5660 u102 102),Z1873,Z1873⟩,⟨(R Z2661 u116 116),Z7016,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4072,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,(R Z5039 u48 48),Z1182,Z1182⟩,⟨(R u57 Z2089 57),(R Z5772 u48 48),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2888,(R (R Z7248 u28 28) u31 31),Z2888,Z2888⟩⟩,⟨⟨(R u76 Z479 76),Z4364,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u76 Z1426 76),Z5304,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2267 u12 12) u48 48),Z6743,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z7455 u31 31) u80 80),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z677,(R Z4535 u102 102),Z677,Z677⟩,⟨Z1754,(R (R Z5540 u93 93) u102 102),Z1754,Z1754⟩,⟨Z2428,Z6871,Z2428,Z2428⟩,⟨Z3456,Z7674,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3754,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u117 Z1053 117),Z4964,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1940,Z5685,Z1940,Z1940⟩,⟨(R u52 Z2678 52),Z7101,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨Z334,Z4111,Z334,Z334⟩,⟨(R Z1230 u84 84),(R Z5227 u93 93),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2157,Z5808,Z2157,Z2157⟩,⟨(R Z2930 u116 116),Z7275,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4426 u102 102),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u62 Z1516 62),Z5445,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u76 Z2284 76),(R Z6787 u80 80),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3317,Z7542,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z742 71),Z4583,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1796,(R (R Z5570 u48 48) u93 93),Z1796,Z1796⟩,⟨Z2491,Z6895,Z2491,Z2491⟩,⟨Z3525,Z7718,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3858,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1101,Z4989,Z1101,Z1101⟩,⟨(R u71 Z2007 71),(R Z5717 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7154,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z4216,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5249,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2196,(R Z5845 u48 48),Z2196,Z2196⟩,⟨(R u121 Z2963 121),(R (R Z7353 u28 28) u31 31),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z592 76),Z4463,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1654 u94 94),Z5476,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2326,(R Z6820 u31 31),Z2326,Z2326⟩,⟨Z3353,(R Z7592 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z823 1),Z4631,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u52 Z1824 52),(R Z5599 u102 102),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u121 Z2548 121),Z6920,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3614,(R Z7743 u28 28),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3620,(R Z7750 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R Z4650 u48 48),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1829,(R Z5610 u48 48),Z1829,Z1829⟩,⟨(R u52 Z2563 52),Z6927,(R u52 Z2563 52),(R u52 Z2563 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3864,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,(R Z4995 u48 48),Z1114,Z1114⟩,⟨(R u71 Z2018 71),(R (R Z5725 u48 48) u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2786 62),Z7163,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4228 u48 48),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1341,Z5256,Z1341,Z1341⟩,⟨Z2207,Z5866,Z2207,Z2207⟩,⟨Z3018,(R Z7359 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4474,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u1 Z1663 1),(R Z5488 u48 48),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2339,Z6831,Z2339,Z2339⟩,⟨Z3375,(R Z7599 u31 31),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3677,(R Z7777 u31 31),(R u65 Z26 65)⟩,⟨Z917,Z4683,Z917,Z917⟩,⟨Z1855,(R Z5633 u48 48),Z1855,Z1855⟩,⟨Z2625,(R Z6994 u28 28),Z2625,Z2625⟩⟩,⟨⟨(R u7 Z302 7),Z3898,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1158 71),Z5023,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2074,Z5755,Z2074,Z2074⟩,⟨(R u117 Z2852 117),Z7221,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z458,(R Z4342 u48 48),Z458,Z458⟩,⟨Z1386,Z5286,Z1386,Z1386⟩,⟨Z2237,(R Z6721 u28 28),Z2237,Z2237⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7438 u80 80),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z653,Z4506,Z653,Z653⟩,⟨Z1726,(R (R Z5521 u93 93) u102 102),Z1726,Z1726⟩,⟨(R u126 Z2386 126),(R Z6853 u31 31),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3424,Z7629,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3729,Z7822,(R u1 Z43 1)⟩,⟨(R u52 (R u20 Z977 20) 52),(R Z4926 u102 102),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R u117 Z1909 117),Z5667,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u52 Z2667 52),(R Z7044 u31 31),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 Z322 71),Z4087,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u20 Z1195 20),Z5048,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u121 Z2117 121),Z5786,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2908,(R Z7254 u28 28),Z2908,Z2908⟩⟩,⟨⟨Z484,(R Z4383 u93 93),Z484,Z484⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R Z5424 u48 48) u93 93),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2273,Z6757,Z2273,Z2273⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7482 u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4554,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1762,(R (R Z5552 u48 48) u93 93),Z1762,Z1762⟩,⟨(R Z2448 u127 127),Z6884,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3472,(R Z7692 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3780,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,(R Z4973 u93 93),Z1077,Z1077⟩,⟨Z1977,Z5693,Z1977,Z1977⟩,⟨(R u52 Z2683 52),(R Z7130 u28 28),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u7 Z339 7),Z4116,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,Z5235,Z1235,Z1235⟩,⟨Z2173,(R Z5821 u48 48),Z2173,Z2173⟩,⟨(R u57 Z2940 57),(R Z7300 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z538,Z4435,Z538,Z538⟩,⟨(R (R Z1601 u93 93) u127 127),Z5452,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2289,(R Z6797 u31 31),Z2289,Z2289⟩,⟨Z3323,(R Z7568 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z751 71),(R Z4596 u48 48),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1813,(R Z5579 u93 93),Z1813,Z1813⟩,⟨(R Z2504 u80 80),Z6901,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3572,Z7724,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3642,(R Z7755 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R Z4655 u48 48),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1833,Z5615,Z1833,Z1833⟩,⟨Z2596,(R Z6939 u80 80),Z2596,Z2596⟩⟩,⟨⟨Z268,Z3874,Z268,Z268⟩,⟨(R Z1123 u94 94),Z5000,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2023 71),(R Z5730 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2792 62),Z7187,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4247,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1368,(R (R Z5261 u48 48) u102 102),Z1368,Z1368⟩,⟨Z2220,(R Z6065 u31 31),Z2220,Z2220⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7366 u31 31),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z609,Z4480,Z609,Z609⟩,⟨(R u65 Z1692 65),Z5494,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2346 u125 125),(R (R Z6839 u28 28) u31 31),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3382,Z7608,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3691,(R Z7782 u31 31),(R u65 Z30 65)⟩,⟨Z943,Z4688,Z943,Z943⟩,⟨(R Z1865 u116 116),Z5641,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2652,(R Z6998 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z307 7),Z4055,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u71 Z1167 71),(R Z5029 u48 48),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2078 u102 102),(R Z5761 u48 48),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z2858,(R Z7239 u31 31),Z2858,Z2858⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4348,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1390,(R Z5292 u48 48),Z1390,Z1390⟩,⟨Z2241,Z6726,Z2241,Z2241⟩,⟨(R Z3120 u122 122),(R (R Z7445 u28 28) u80 80),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z657,(R Z4515 u102 102),Z657,Z657⟩,⟨Z1735,(R Z5526 u93 93),Z1735,Z1735⟩,⟨Z2401,Z6859,Z2401,Z2401⟩,⟨Z3430,(R Z7654 u31 31),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3737,Z7833,(R u65 Z63 65)⟩,⟨(R u52 (R u20 Z986 20) 52),Z4932,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z1925,Z5674,Z1925,Z1925⟩,⟨(R u52 Z2671 52),(R Z7059 u31 31),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4096 u48 48),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1210,(R Z5211 u102 102),Z1210,Z1210⟩,⟨(R u121 Z2125 121),(R Z5796 u48 48),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2920,(R Z7259 u31 31),Z2920,Z2920⟩⟩,⟨⟨Z506,(R Z4403 u93 93),Z506,Z506⟩,⟨(R (R Z1471 u31 31) u61 61),Z5433,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u76 Z2277 76),(R Z6769 u28 28),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u126 Z3301 126),(R Z7512 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z705,(R Z4564 u48 48),Z705,Z705⟩,⟨Z1773,(R Z5557 u93 93),Z1773,Z1773⟩,⟨(R Z2452 u127 127),Z6888,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3508,(R Z7701 u31 31),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3830,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1084,Z4981,Z1084,Z1084⟩,⟨(R u7 Z1987 7),Z5700,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2746 117),(R Z7137 u31 31),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4200 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5239,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2185 u122 122),Z5829,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z2947 57),(R Z7322 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z576 76),Z4447,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5465,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2316 u61 61),(R Z6808 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3328,Z7581,Z3328,Z3328⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z4610,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1817,Z5589,Z1817,Z1817⟩,⟨(R u57 Z2509 57),(R Z6908 u31 31),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3589,(R (R Z7734 u28 28) u31 31),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R Z7762 u28 28),(R u1 Z18 1)⟩,⟨(R u90 Z895 90),(R Z4664 u48 48),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u52 Z1837 52),Z5622,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6961 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨Z284,Z3878,Z284,Z284⟩,⟨(R Z1128 u94 94),(R Z5009 u102 102),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2053,(R (R Z5736 u48 48) u102 102),Z2053,Z2053⟩,⟨(R u126 Z2809 126),(R Z7194 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4322,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1375,(R Z5266 u102 102),Z1375,Z1375⟩,⟨Z2224,Z6269,Z2224,Z2224⟩,⟨(R u121 Z3046 121),(R Z7405 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z632,Z4490,Z632,Z632⟩,⟨(R u65 Z1700 65),Z5501,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2356 62),(R Z6843 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3388,Z7614,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,(R Z7791 u31 31),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),Z4703,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1869 u116 116),(R (R Z5656 u48 48) u102 102),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2658,(R Z7005 u31 31),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z314 7),(R Z4067 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1174 71),Z5034,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2082 u102 102),(R Z5768 u48 48),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2878,Z7244,Z2878,Z2878⟩⟩,⟨⟨Z473,Z4359,Z473,Z473⟩,⟨(R u90 Z1421 90),Z5298,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2250,Z6740,Z2250,Z2250⟩,⟨(R u62 Z3191 62),(R (R Z7450 u28 28) u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z670,(R (R Z4527 u48 48) u102 102),Z670,Z670⟩,⟨Z1746,(R (R (R Z5535 u48 48) u93 93) u102 102),Z1746,Z1746⟩,⟨(R u63 Z2417 63),Z6865,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3446,Z7667,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3750,Z7841,(R u65 Z67 65)⟩,⟨Z1025,Z4954,Z1025,Z1025⟩,⟨Z1935,(R Z5680 u48 48),Z1935,Z1935⟩,⟨(R u52 (R u20 Z2675 20) 52),(R (R Z7073 u31 31) u80 80),(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩⟩,⟨⟨(R u71 Z331 71),Z4103,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1224,Z5220,Z1224,Z1224⟩,⟨Z2136,Z5802,Z2136,Z2136⟩,⟨(R Z2927 u116 116),(R Z7264 u31 31),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4416 u93 93),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u62 Z1509 62),Z5441,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u76 Z2281 76),Z6774,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3305 126),(R Z7525 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4578,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1790,(R (R Z5566 u48 48) u93 93),Z1790,Z1790⟩,⟨Z2485,(R Z6892 u31 31),Z2485,Z2485⟩,⟨Z3521,Z7713,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3837,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1098,Z4985,Z1098,Z1098⟩,⟨(R u7 Z1995 7),(R Z5711 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2764 117),Z7145,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4210 u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u90 Z1317 90),Z5244,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2189,(R Z5840 u48 48),Z2189,Z2189⟩,⟨(R u121 Z2957 121),Z7337,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z586 76),Z4458,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1637,Z5471,Z1637,Z1637⟩,⟨(R Z2321 u61 61),Z6812,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3341,(R Z7589 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),(R Z4623 u48 48),(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨(R u52 Z1821 52),Z5595,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u121 Z2542 121),Z6916,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3595,(R (R Z7738 u28 28) u31 31),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R Z7770 u31 31),(R u65 Z22 65)⟩,⟨(R u90 Z908 90),(R Z4668 u48 48),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1848,Z5627,Z1848,Z1848⟩,⟨(R u52 Z2617 52),(R Z6983 u31 31),(R u52 Z2617 52),(R u52 Z2617 52)⟩⟩,⟨⟨(R Z295 u102 102),Z3882,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1139 7),Z5015,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2061,(R Z5744 u102 102),Z2061,Z2061⟩,⟨(R u63 Z2830 63),Z7209,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u65 Z431 65),Z4332,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1379,Z5280,Z1379,Z1379⟩,⟨Z2233,(R Z6497 u31 31),Z2233,Z2233⟩,⟨(R u121 Z3059 121),(R Z7417 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z649 u93 93),Z4501,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1712,(R (R Z5514 u48 48) u93 93),Z1712,Z1712⟩,⟨(R u62 Z2368 62),(R Z6849 u31 31),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3415,Z7620,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3713,Z7800,(R u1 Z39 1)⟩,⟨(R u20 Z971 20),Z4724,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1876,(R Z5661 u102 102),Z1876,Z1876⟩,⟨(R Z2662 u116 116),Z7022,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4074,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u20 Z1187 20),(R Z5040 u48 48),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u57 Z2095 57),Z5776,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u52 Z2891 52),(R Z7249 u28 28),(R u52 Z2891 52),(R u52 Z2891 52)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4371 u93 93),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1427,Z5305,Z1427,Z1427⟩,⟨Z2269,Z6744,Z2269,Z2269⟩,⟨(R u126 Z3201 126),(R (R Z7456 u31 31) u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z683,(R Z4536 u102 102),Z683,Z683⟩,⟨Z1758,(R (R Z5544 u48 48) u93 93),Z1758,Z1758⟩,⟨Z2431,Z6873,Z2431,Z2431⟩,⟨Z3458,Z7675,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u117 Z1056 117),(R Z4966 u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1945,(R Z5687 u48 48),Z1945,Z1945⟩,⟨(R u52 (R u20 Z2679 20) 52),Z7112,(R u52 (R u20 Z2679 20) 52),(R u52 (R u20 Z2679 20) 52)⟩⟩,⟨⟨(R u7 Z335 7),Z4112,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1231 u84 84),(R (R Z5228 u48 48) u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2159,Z5809,Z2159,Z2159⟩,⟨(R u57 Z2933 57),Z7278,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4427 u102 102),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u62 Z1520 62),(R Z5447 u48 48),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2285,(R Z6788 u80 80),Z2285,Z2285⟩,⟨Z3318,Z7547,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z745 71),Z4584,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1797,(R Z5572 u93 93),Z1797,Z1797⟩,⟨Z2497,Z6896,Z2497,Z2497⟩,⟨Z3527,Z7719,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3859,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1102,(R Z4991 u102 102),Z1102,Z1102⟩,⟨(R u71 Z2010 71),(R (R Z5718 u48 48) u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7155,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R Z386 u80 80),Z4220,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5251 u48 48),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2197,(R Z5850 u48 48),Z2197,Z2197⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7355 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4464,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5478,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2330,Z6821,Z2330,Z2330⟩,⟨Z3355,(R Z7593 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z828 1),Z4632,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1825,(R (R Z5601 u48 48) u102 102),Z1825,Z1825⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6922 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3615,(R Z7744 u28 28),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37100 ok37100)
