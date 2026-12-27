import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s12971 : Store4 := (node (node (node (node (node (lf 155653) (lf 11437512784544503578662) (lf 1974445) (lf 1026940574693621824)) (node (lf 1302667) (lf 117111478853765) (lf 3211529) (lf 7305541231908302716936)) (node (lf 101165137297544) (lf 13893198023) (lf 900814492534374444) (lf 127555698081814)) (node (lf 26940786663433) (lf 14967070935) (lf 14631469096) (lf 26940786663433))) (node (node (lf 1335443) (lf 1414164371814629402) (lf 24696987728) (lf 128657089200234)) (node (lf 9731940489) (lf 127008023060679) (lf 3391789) (lf 7305649318299359805448)) (node (lf 2214846487) (lf 8855446076609906966728) (lf 116561118552128) (lf 1044928583178731558)) (node (lf 97318390243469) (lf 15772475619) (lf 123159933452332) (lf 97318390243469))) (node (node (lf 1105927) (lf 12819325103) (lf 1859795) (lf 1053959974776815702)) (node (lf 14161207443) (lf 5436416009) (lf 3318163) (lf 7453376393276635529224)) (node (lf 15100813457) (lf 117112149942421) (lf 136353133158520) (lf 127557308973136)) (node (lf 35737416605737) (lf 1612353544697692198) (lf 8486466144289054965814) (lf 35737416605737))) (node (node (lf 1155211) (lf 13624713411) (lf 16577781975) (lf 123159933796438)) (node (lf 10256777044239291965446) (lf 8634004080183119200394) (lf 3408249) (lf 7305658332095684329492)) (node (lf 11611185315) (lf 1108007568553853078) (lf 125359359058020) (lf 11611185315)) (node (lf 1532083) (lf 1080992019110461640) (lf 123159933567034) (lf 1532083)))) (node (node (node (lf 286739) (lf 9076626847213796245654) (lf 1080992568731861164) (lf 119860996145224)) (node (lf 1433735) (lf 125908377182341) (lf 3162383) (lf 7674512142180183867400)) (node (lf 120409073901723) (lf 1827023) (lf 123156846141484) (lf 7674737329858134196246)) (node (lf 129205167038635) (lf 15101313232) (lf 136354072559656) (lf 129205167038635))) (node (node (lf 1409359877) (lf 102816351084699) (lf 16175145137) (lf 123159665279062)) (node (lf 11879456905) (lf 8486430125394151096454) (lf 3391803) (lf 7305676339897124077576)) (node (lf 10805829783) (lf 8855446076609906933904) (lf 119859653468224) (lf 127555698212902)) (node (lf 3288719403) (lf 15772442787) (lf 981894682143948854) (lf 3288719403))) (node (node (lf 581639) (lf 7084410014100092207262) (lf 2023543) (lf 126458468663398)) (node (lf 1220629) (lf 1044949476249747652) (lf 3457383) (lf 8191291192222633558024)) (node (lf 2617548835) (lf 117112082825364) (lf 15034122375) (lf 8191246189211708604484)) (node (lf 106114751783085) (lf 15638257831) (lf 1117012566570106934) (lf 106114751783085))) (node (node (lf 9887652990688889487364) (lf 14161600707) (lf 16712122600) (lf 1080983771698561110)) (node (lf 14429905047) (lf 13758980237) (lf 3539321) (lf 8191246162823429537812)) (node (lf 15369281669) (lf 122060489244874) (lf 136354475335800) (lf 15369281669)) (node (lf 12282388643) (lf 199018786078794) (lf 116561924325440) (lf 12282388643)))) (node (node (node (lf 1204357) (lf 16711622839) (lf 1974479) (lf 1080980472224153672)) (node (lf 7600842271574581133446) (lf 8412670170696942895236) (lf 3195157) (lf 7305586267904576503816)) (node (lf 981886983952621706) (lf 132506252353743) (lf 116560447463478) (lf 1044928582373425178)) (node (lf 8633913991695749628042) (lf 15101198496) (lf 116561924161580) (lf 8633913991695749628042))) (node (node (lf 10000343173) (lf 102816283967642) (lf 16174948529) (lf 128657491853418)) (node (lf 14027202705) (lf 4899528773) (lf 3440961) (lf 882806691161735176)) (node (lf 12819095707) (lf 14295916739) (lf 1116998270033264704) (lf 127555698294832)) (node (lf 1450159) (lf 195719848296484) (lf 123158994010166) (lf 1450159))) (node (node (lf 1630343) (lf 106115691323553) (lf 7986798647) (lf 126458871316582)) (node (lf 14295408787) (lf 1044949476249747592) (lf 3285391) (lf 7305586270103599759372)) (node (lf 15235063971) (lf 5839052823) (lf 136353670029432) (lf 1044949476047454278)) (node (lf 132504104607889) (lf 15503777959) (lf 963886880972783674) (lf 132504104607889))) (node (node (lf 918828891447050372) (lf 8338874188302428700867) (lf 16577716415) (lf 126458871365734)) (node (lf 12416376981) (lf 936861435992506508) (lf 3383707) (lf 7305649325995941199894)) (node (lf 88859811084653856798556166) (lf 999919527894007962) (lf 1117024658043895920) (lf 88859811084653856798556166)) (node (lf 12416491669) (lf 15772246187) (lf 119860996079680) (lf 12416491669)))) (node (node (node (lf 1597575) (lf 2039993) (lf 1925295) (lf 1117012567778066504)) (node (lf 2214731785) (lf 98531217821735768226848774) (lf 3293463) (lf 7231844327605877866504)) (node (lf 270363) (lf 123709085556881) (lf 900822189115768890) (lf 7305793446681575456800)) (node (lf 26941055082509) (lf 15504023779) (lf 123159530799148) (lf 26941055082509))) (node (node (lf 11074117765) (lf 12953575607) (lf 811059) (lf 136354475901048)) (node (lf 10134659219) (lf 4899528713) (lf 3211591) (lf 7305793433487435923464)) (node (lf 1318945) (lf 14430134419) (lf 1117002667811340360) (lf 891820490707484740)) (node (lf 12819226791) (lf 15638241445) (lf 1080980471016194102) (lf 12819226791))) (node (node (lf 106507) (lf 106115624272032) (lf 16712130743) (lf 1053967671358210148)) (node (lf 14295408773) (lf 120410282221763) (lf 3482023) (lf 127555697999884)) (node (lf 12013887651) (lf 1108007568553951430) (lf 1117010364392734806) (lf 12013887651)) (node (lf 1080969475564880016) (lf 136904835915977) (lf 1080980471284629562) (lf 1080969475564880016))) (node (node (lf 1187975) (lf 125908377182403) (lf 3449251) (lf 1053967671760863332)) (node (lf 12416360585) (lf 14027448523) (lf 14228217896) (lf 1044931880639922198)) (node (lf 1035923583015338118) (lf 15101321435) (lf 116561117970472) (lf 1035923583015338118)) (node (lf 11946721428) (lf 1925325) (lf 1117009268706312256) (lf 11946721428))))) (node (node (node (node (lf 286725) (lf 7010591510958326464662) (lf 1876173) (lf 116561924390984)) (node (lf 1433739) (lf 125907571875973) (lf 3293449) (lf 7674476113383164837896)) (node (lf 101165808402568) (lf 1695947) (lf 116559776374828) (lf 7305766419586253045782)) (node (lf 26940786647049) (lf 14967038159) (lf 15034122280) (lf 26940786647049))) (node (node (lf 1597587) (lf 105015911276715) (lf 24696987696) (lf 131955624083568)) (node (lf 10805715085) (lf 118211393151171) (lf 3522861) (lf 828753600028393480)) (node (lf 2080595991) (lf 8265082710607389065360) (lf 116561118584896) (lf 828759099599880230)) (node (lf 11879686309) (lf 15504007363) (lf 1053962171115716652) (lf 11879686309))) (node (node (lf 73735) (lf 12819325087) (lf 1859763) (lf 1080981572541087830)) (node (lf 12013756563) (lf 110514274869385) (lf 3391845) (lf 7674737322161552801800)) (node (lf 15101075617) (lf 14295908548) (lf 136353133191288) (lf 127558248497246)) (node (lf 62125695672361) (lf 15638257891) (lf 8855401025763917086774) (lf 62125695672361))) (node (node (lf 1269899) (lf 14161584323) (lf 16577781943) (lf 1026940576170016854)) (node (lf 12282159251) (lf 8634058124478159274122) (lf 3424633) (lf 7305703368091958116372)) (node (lf 15369281699) (lf 9076798001593970114710) (lf 126458870685798) (lf 15369281699)) (node (lf 1466531) (lf 1117020816129425608) (lf 1117012566838542394) (lf 1466531)))) (node (node (node (lf 548883) (lf 9076653869361651826838) (lf 1974507) (lf 123159531028552)) (node (lf 1695879) (lf 8412670172896167502018) (lf 3244303) (lf 8191020976244990836744)) (node (lf 120409073868947) (lf 1712209) (lf 1116987274916986924) (lf 1044943975268007958)) (node (lf 129205167022243) (lf 15101313184) (lf 954868685662060588) (lf 129205167022243))) (node (node (lf 1409392645) (lf 104466155454634) (lf 16174948529) (lf 15034171596)) (node (lf 14026940553) (lf 8486466157489704943750) (lf 3473723) (lf 828759097586614280)) (node (lf 12819112095) (lf 8855446076609772716176) (lf 123158188318784) (lf 7305793449980110340134)) (node (lf 3288719399) (lf 8634112179769926238370) (lf 1008916279908171830) (lf 3288719399))) (node (node (lf 1122439) (lf 175926223028272) (lf 8121147495) (lf 131956026802288)) (node (lf 151734014066692) (lf 936859236700815496) (lf 3359083) (lf 1044949471886704648)) (node (lf 11208532131) (lf 14295793812) (lf 15034122379) (lf 1044943978355015748)) (node (lf 132504104607919) (lf 15504007335) (lf 954873084648161338) (lf 132504104607919))) (node (node (lf 112711552868493) (lf 15235342531) (lf 16712122552) (lf 1026943874704900182)) (node (lf 7896026205551422750854) (lf 14027432133) (lf 3187075) (lf 1044943975133790228)) (node (lf 1026915284114751620) (lf 122060489244826) (lf 1117018061242564708) (lf 1026915284114751620)) (node (lf 12282388627) (lf 199018786078762) (lf 123158994092096) (lf 12282388627)))) (node (node (node (lf 1597573) (lf 12953526455) (lf 1974447) (lf 1117009269243183176)) (node (lf 2214731789) (lf 8412670172895966150788) (lf 3162391) (lf 7674521149379438624776)) (node (lf 981886983751221386) (lf 123709085556937) (lf 963870384875814966) (lf 127555698114586)) (node (lf 1417261) (lf 6913040483) (lf 119860459044908) (lf 1417261))) (node (node (lf 11074084997) (lf 1564735) (lf 132506789224625) (lf 131956026736752)) (node (lf 7674638256168252833928) (lf 40136939708425) (lf 3473729) (lf 891813890416492552)) (node (lf 14966579355) (lf 14295916691) (lf 116561655423048) (lf 7305793455477668479024)) (node (lf 11745452199) (lf 128108474425509) (lf 963886880704348214) (lf 11745452199))) (node (node (lf 9740061023700435124228) (lf 106115288670369) (lf 2040055) (lf 128657894572138)) (node (lf 1220741) (lf 1044949476249731208) (lf 3408241) (lf 1044917586317459468)) (node (lf 11476983971) (lf 52232641372183) (lf 119861129830486) (lf 1044957172628963398)) (node (lf 864788446912544912) (lf 135805189808295) (lf 119860996030522) (lf 864788446912544912))) (node (node (lf 647215) (lf 1613893) (lf 1827007) (lf 128657894621290)) (node (lf 12416376969) (lf 5436465227) (lf 94567060045864) (lf 6494001593950499291158)) (node (lf 127005875298467) (lf 1826911) (lf 1117024658312331376) (lf 127005875298467)) (node (lf 12349489316) (lf 129207851638955) (lf 123159530963008) (lf 12349489316)))) (node (node (node (lf 1204363) (lf 16711688377) (lf 1892559) (lf 14631469260)) (node (lf 3288473609) (lf 118210990497987) (lf 3326231) (lf 6272631650169745866760)) (node (lf 1812111373) (lf 132506252353737) (lf 116560715898938) (lf 828753601907441700)) (node (lf 1351106279510458404) (lf 15772459235) (lf 1053958872580833324) (lf 1351106279510458404))) (node (node (lf 11074183301) (lf 12953575599) (lf 2023651) (lf 1117024662674407536)) (node (lf 10403094675) (lf 5436416069) (lf 3227975) (lf 7453367386077380771848)) (node (lf 12953329823) (lf 14698569923) (lf 15034056839) (lf 127556503666756)) (node (lf 1433767) (lf 128108474179749) (lf 1117009268035223606) (lf 1433767))) (node (node (lf 221195) (lf 106115221553312) (lf 2023655) (lf 1117018066141511780)) (node (lf 1237015) (lf 129207314784459) (lf 3539313) (lf 1044943974596919308)) (node (lf 15235113123) (lf 999917328870719638) (lf 15034171531) (lf 15235113123)) (node (lf 1080969475564863632) (lf 132506789388489) (lf 1117009268303659066) (lf 1080969475564863632))) (node (node (lf 1302673) (lf 117111747322053) (lf 3482023) (lf 1117019166055792742)) (node (lf 12416458889) (lf 14027448519) (lf 117656804573224) (lf 855785094336987158)) (node (lf 1035927981061849222) (lf 15101321431) (lf 119860189790248) (lf 1035927981061849222)) (node (lf 12349374612) (lf 1925293) (lf 981902379396546624) (lf 12349374612))))) (node (node (node (node (lf 155659) (lf 9076653869361651925158) (lf 1876141) (lf 119860459274312)) (node (lf 1695883) (lf 125908377247941) (lf 3178765) (lf 7231790284410349322248)) (node (lf 101165808386184) (lf 14966972615) (lf 116559776407596) (lf 7305793441184017317910)) (node (lf 1400875) (lf 14967038111) (lf 128657088397352) (lf 1400875))) (node (node (lf 1597603) (lf 105015911276699) (lf 202317723467824) (lf 136353670594680)) (node (lf 11879456909) (lf 127008023044291) (lf 3359031) (lf 7231871349203642138632)) (node (lf 6375596059) (lf 8855378520966094717072) (lf 963875882433953856) (lf 7305703377987562766374)) (node (lf 792728653582860428) (lf 15504007331) (lf 1117012565899018284) (lf 792728653582860428))) (node (node (lf 188423) (lf 12819292335) (lf 1728691) (lf 15034171604)) (node (lf 14161240211) (lf 114912455598217) (lf 3424613) (lf 8191246156226359771144)) (node (lf 123708011454609) (lf 14295908500) (lf 117661972357206) (lf 7305793463174249873470)) (node (lf 62126769446957) (lf 16577798375) (lf 123159933534262) (lf 62126769446957))) (node (node (lf 1400971) (lf 15235326147) (lf 16577650871) (lf 1035947775424774230)) (node (lf 14429642899) (lf 14027432139) (lf 3449251) (lf 891813891221798932)) (node (lf 11611185285) (lf 8120885321) (lf 128657893941354) (lf 11611185285)) (node (lf 1466515) (lf 1117024664621465800) (lf 954873085050814528) (lf 1466515)))) (node (node (node (lf 1106053) (lf 12953526455) (lf 1974503) (lf 1026937276695609416)) (node (lf 1433759) (lf 7822338331541218279556) (lf 3260687) (lf 1044916486537379848)) (node (lf 837756402512576650) (lf 123709085573325) (lf 900819990092513334) (lf 1044946174291296278)) (node (lf 8633859947400709554314) (lf 123709957996704) (lf 954873083708637228) (lf 8633859947400709554314))) (node (node (lf 4630618117) (lf 104466155454618) (lf 16175145169) (lf 125358956970084)) (node (lf 11879587985) (lf 1646665) (lf 3350935) (lf 7231916385199915925512)) (node (lf 14966595743) (lf 14430150867) (lf 1026926277217255488) (lf 7674737338654227218470)) (node (lf 11879702699) (lf 195719848542276) (lf 116561924243510) (lf 11879702699))) (node (node (lf 1237127) (lf 175926223028256) (lf 8121147479) (lf 136354073313400)) (node (lf 1220755) (lf 8560226109437932765320) (lf 3391851) (lf 1044957168468213768)) (node (lf 11476967587) (lf 6376054855) (lf 131955623518320) (lf 1044949475913236548)) (node (lf 106114751766673) (lf 127008828350631) (lf 119860459159610) (lf 106114751766673))) (node (node (lf 774698310208405636) (lf 14161633475) (lf 136905708339384) (lf 8855473100950141190230)) (node (lf 10805764245) (lf 14027432077) (lf 3219847) (lf 1044919786011836438)) (node (lf 56628540153895) (lf 122060489179290) (lf 1117019160485757030) (lf 56628540153895)) (node (lf 12550824083) (lf 15772442827) (lf 1053954475876499520) (lf 12550824083)))) (node (node (node (lf 1204359) (lf 1581241) (lf 1925351) (lf 123159933681736)) (node (lf 3288473613) (lf 8412670172896167501956) (lf 3227927) (lf 7305604282303086018568)) (node (lf 2214813717) (lf 132505178579145) (lf 119858982346806) (lf 1044943975536443418)) (node (lf 26941055131685) (lf 7181475939) (lf 963886880033259564) (lf 26941055131685))) (node (node (lf 13221568645) (lf 35738356244535) (lf 974947) (lf 136354073247864)) (node (lf 1204243) (lf 5436416071) (lf 3522881) (lf 936849886690279432)) (node (lf 12819095703) (lf 14698602707) (lf 123158725189704) (lf 7674737344151785357360)) (node (lf 12819226795) (lf 125909316706469) (lf 119860995997750) (lf 12819226795))) (node (node (lf 13490069641) (lf 869299194036617376) (lf 16712130791) (lf 131956429455472)) (node (lf 14295408773) (lf 1663051) (lf 3441009) (lf 828747003226963980)) (node (lf 12013854883) (lf 118211661586583) (lf 119861129863254) (lf 1044949476315889738)) (node (lf 1080969475564880044) (lf 9076843046387410583718) (lf 123159530913850) (lf 1080969475564880044))) (node (node (lf 81605370723245044590002182) (lf 117111478853827) (lf 16510599358) (lf 131956429504624)) (node (lf 10805747849) (lf 5436465223) (lf 109960223064104) (lf 7305658333195195957270)) (node (lf 127005875364007) (lf 123710025195735) (lf 116559775629352) (lf 127005875364007)) (node (lf 12349489300) (lf 1974507) (lf 1026937276158738496) (lf 12349489300)))) (node (node (node (lf 1335435) (lf 1531963) (lf 1892527) (lf 15034122444)) (node (lf 5436088337) (lf 127007083520195) (lf 3309863) (lf 828752500516749320)) (node (lf 2214764557) (lf 123709085524113) (lf 963872583899070522) (lf 828759099465662500)) (node (lf 97318390292645) (lf 15369789635) (lf 1117009267364134956) (lf 97318390292645))) (node (node (lf 13221666949) (lf 12953575583) (lf 2023635) (lf 123159665344598)) (node (lf 14161191059) (lf 44535120437257) (lf 3260743) (lf 8191237149027105013768)) (node (lf 15100813471) (lf 14698569875) (lf 125358016880740) (lf 936857586492899398)) (node (lf 1564847) (lf 1044961022799544484) (lf 981902378725457974) (lf 1564847))) (node (node (lf 352267) (lf 4765294659) (lf 2023639) (lf 1117021364676395114)) (node (lf 10256632915856606773254) (lf 120410416439491) (lf 3252619) (lf 828747003763834900)) (node (lf 1351717) (lf 1108007568553951382) (lf 128657491288170) (lf 1351717)) (node (lf 3959873587) (lf 136904835899593) (lf 981902378993893434) (lf 3959873587))) (node (node (lf 1433745) (lf 125907840344261) (lf 3383707) (lf 1117021365079048298)) (node (lf 828750302433935496) (lf 14966989007) (lf 15033491496) (lf 891813891356016662)) (node (lf 26940786663461) (lf 15101321423) (lf 14228750376) (lf 26940786663461)) (node (lf 1499191) (lf 1974501) (lf 8634040102376557953088) (lf 1499191))))) (node (node (node (node (lf 548875) (lf 9076653869361651925142) (lf 1679533) (lf 123158994157640)) (node (lf 1302663) (lf 117111747289221) (lf 3195149) (lf 7305577260705321746440)) (node (lf 1269787) (lf 1695943) (lf 963864887317676076) (lf 1044942875756363798)) (node (lf 58827831877675) (lf 123710025113761) (lf 15034171432) (lf 58827831877675))) (node (node (lf 7158066364012550996100) (lf 105015911211163) (lf 16175145169) (lf 119861130395734)) (node (lf 10805715081) (lf 7896134315035445444742) (lf 3359035) (lf 7305658325498614562824)) (node (lf 10805829787) (lf 8855446076609906966672) (lf 119859653435456) (lf 891813892429758502)) (node (lf 1433647) (lf 15772442819) (lf 954873084379725878) (lf 1433647))) (node (node (lf 319495) (lf 12819292319) (lf 135255098540210) (lf 125358957035620)) (node (lf 7748434236364146507923) (lf 128106595131529) (lf 3539301) (lf 1044943974328483848)) (node (lf 1008911880453079184) (lf 117112082825364) (lf 14631469195) (lf 7674737355146901635140)) (node (lf 62126769446953) (lf 15638257863) (lf 1053962171786805302) (lf 62126769446953))) (node (node (lf 1663115) (lf 13624729795) (lf 25233924214) (lf 1053962173934288982)) (node (lf 12282224791) (lf 13758980293) (lf 3473785) (lf 7674737328758622568468)) (node (lf 15369347237) (lf 122610245066907) (lf 131956428824688) (lf 15369347237)) (node (lf 12550856883) (lf 1117024664621449416) (lf 8633977051981774651456) (lf 12550856883)))) (node (node (node (lf 1138821) (lf 1515703) (lf 16175128783) (lf 1053958874459881544)) (node (lf 1695919) (lf 8412634141899923931268) (lf 3293455) (lf 7231799291609604079624)) (node (lf 981871590588432522) (lf 123709085573321) (lf 112162400952374) (lf 828750302701420570)) (node (lf 8633913990596238000266) (lf 123709957996704) (lf 981894681472860204) (lf 8633913990596238000266))) (node (node (lf 9463472261) (lf 104466155389082) (lf 16175145137) (lf 126458468597862)) (node (lf 14027071633) (lf 44535120453701) (lf 3375425) (lf 7305703361494888349704)) (node (lf 10671579287) (lf 14698586323) (lf 1116998269764829248) (lf 127555698245674)) (node (lf 11879702695) (lf 195719848542244) (lf 119860459126838) (lf 11879702695))) (node (node (lf 1368199) (lf 106115691389089) (lf 8121147447) (lf 125359359688804)) (node (lf 14295408787) (lf 1044945627757707400) (lf 3457387) (lf 828743704692031500)) (node (lf 12013838499) (lf 6376054807) (lf 131955623551088) (lf 8191291226307494019142)) (node (lf 132504104607917) (lf 16577781927) (lf 1117004870257147962) (lf 132504104607917))) (node (node (lf 918813498284261508) (lf 15235375299) (lf 2023615) (lf 8855491115348650704982)) (node (lf 10134659209) (lf 13758931085) (lf 3416479) (lf 8191075027137100775446)) (node (lf 88858040197222780681601030) (lf 120410617757850) (lf 1117021359777448042) (lf 88858040197222780681601030)) (node (lf 12013838485) (lf 15772442795) (lf 1117004870659801152) (lf 12013838485)))) (node (node (node (lf 1335431) (lf 16711688377) (lf 1925327) (lf 1026940575230492744)) (node (lf 5435957261) (lf 98530627489893313900199942) (lf 3277079) (lf 7674539163777948139528)) (node (lf 2214813709) (lf 132506252353741) (lf 123157517230134) (lf 127555698163744)) (node (lf 26941055131661) (lf 7181492323) (lf 119860995915820) (lf 26941055131661))) (node (node (lf 10000375941) (lf 12953575611) (lf 974899) (lf 125359359623268)) (node (lf 1543675923) (lf 44535120453641) (lf 3547567) (lf 127555697967112)) (node (lf 14966841503) (lf 14430134467) (lf 1080973870792310856) (lf 891817192172601406)) (node (lf 1433771) (lf 15638241477) (lf 123159530881078) (lf 1433771))) (node (node (lf 900799099506311300) (lf 106115624272048) (lf 16712130775) (lf 136354475966584)) (node (lf 1745045) (lf 113813212455107) (lf 3457393) (lf 828750301761896460)) (node (lf 15235080355) (lf 135804116066455) (lf 123159664713814) (lf 15235080355)) (node (lf 1080961229026328720) (lf 128108608659657) (lf 1053958873520357434) (lf 1080961229026328720))) (node (node (lf 1187979) (lf 125907571876035) (lf 3318163) (lf 136354476015736)) (node (lf 12416458901) (lf 5302214727) (lf 14228185128) (lf 1044928582104989718)) (node (lf 819750800901554310) (lf 123710025195727) (lf 1053944574500093992) (lf 819750800901554310)) (node (lf 101167016476820) (lf 1925349) (lf 1053958873923010624) (lf 101167016476820)))) (node (node (node (lf 1597579) (lf 1414164371814629418) (lf 1080992568866095278) (lf 125358554316900)) (node (lf 5436219409) (lf 118211393167559) (lf 3375405) (lf 7231862342004387381256)) (node (lf 2214846491) (lf 132506252353681) (lf 900825487650652224) (lf 127555698196516)) (node (lf 11611234469) (lf 15369789603) (lf 981902378054369324) (lf 11611234469))) (node (node (lf 13221798021) (lf 12819325111) (lf 2023603) (lf 1026938377012543574)) (node (lf 10403111059) (lf 4899512329) (lf 3342663) (lf 1044942874816839688)) (node (lf 12953329809) (lf 8043744303020015894674) (lf 128656551796842) (lf 127556637884486)) (node (lf 1450033) (lf 1892455) (lf 1008923976489680950) (lf 1450033))) (node (node (lf 614411) (lf 13356277955) (lf 2023607) (lf 1117024663211278448)) (node (lf 10256777031044682629126) (lf 129207314768067) (lf 3375481) (lf 828750302298767380)) (node (lf 55528357437477) (lf 1108003719927611542) (lf 128657491320938) (lf 55528357437477)) (node (lf 1499315) (lf 1117024664621465828) (lf 8855401027962940342330) (lf 1499315))) (node (node (lf 1695889) (lf 125908377215173) (lf 3178761) (lf 7231754255613330292744)) (node (lf 87970997764232) (lf 1712335) (lf 136348502523944) (lf 999900282413105174)) (node (lf 22542605918217) (lf 15101321375) (lf 15034056744) (lf 22542605918217)) (node (lf 34638307581975) (lf 1974477) (lf 123159933616192) (lf 34638307581975))))))
set_option maxRecDepth 524288 in
private def p12971 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13c02682390131011e0d58046868f004c00c801f004a16fc1a345b98ee60aa210ec15502ed041e083821d086e1764083844f09e210dc11f85b88b87051418c838c87db02bc1c5421d843a041c21b864b020e112419a837b0b861e9a137c30307da09bc17045c386f612ae3c2835c886f1e5c3e080ed0fa9041e225844d089e11242e1866d0cd20de423a8233047e10542ef866f020e0cbc3214107886e10d41b58369020e0b5411084ab07d11f761a2834b06620a3a1d6c39507591f6e107877c8507117c11c847481a3079406881f884ef09dc14180268907004424144d58106151c200808507f6107a25bc4b709a909fe13f82ce8e5f1cbc36c81970e611f660a182588faf057c1d84427884e0ca23e9c2150ed5151e2a384c90ab6050c3e947d5865a0dec22e835c8fa70854041807704b60e4421881d68fa3050c12d45478a961f3c2a346df86260e4236ec1870e5d1b3e36f86dd022e1b3a23bc46108ed1f3e033806306f20db2264c06700c613223e6c23309e11326197836e87870f0c22344ab899212aa3d9c7b308cd1f2e27084668f93110c0fc47c781da09621d7c395075d1f0e040801b01d6074c3e187970a8d1f1624e825a8f87020400d80eb03a6035c2a347c186f60e2a0e9c06700c6074a3dfc08300ee075a0e9c33507020dc20d7c1b302a605e20adc0ad02b6052c2358463035e074c12881df03ea03b4103415b835e1eea0acc15902b6111a3dec44702b608c23ddc14b02f10d56058832684d30d5413482aa8f7302b409680908f6f0e543af47b587621d763ae84668f6301343d847af8f5e024403182308f67108c23d84e68f6301441ad47af80ca06d40484075808a01d23d6c03f004d1eae1d1829588c6111a0edc301052907560ed807d03a91ea61c983ae8f4f0cd41b547a5865e0d0a14ac26705510a2e145801305291e8e19783448f430cbc1a4479f83c207e23cec0e908ca0d8a3cdc465040d1e6613f834a8f2f0cb41a242db85b60da21cfc39f073a009a3cac32f06d11e4e209809089db13b4126479185fe0e223c7c23304991e360f0822a8f1706dc262c14d031912e605784c4812b121c25c402d812a00b402c473385720afc399478980c60df41bc80910f0f00540874785825e02fc086436786ce12b224cc0bb024f049c086411182d6078c0fa4097812e00b403440c5821a0444062836887530ea424c43ab8756111a135c26b04d2111a3c0c2fb05511dc60ef81f2801302c40044767860a0aaa3acc04d026a0242278c45d06f611d2277c1b10852075a094c04d0251136609b84d889cb0cb40ab425d84ba0a5a271c0b901d51376105829089b306f43b8416f885a028c0b744d184be0a32267c14f02d5133612f82aa8997078411844c5870e051a132c25f0521082e1328263088d080e0de824882df0bb41924099840610fc105405980b205ba023c04701310d86069836080030484000405385821342021c04300a501a602c8068852f012414b429980920a6206fc04501bd038602280e081bb011406e44b789ca1312250c4ef094112d625b84b4894712dc25144c989b2133a260c4d9099112fe27884ca88d7013c271445788ae11aa195c065065501c6030807082ef013c0bb42e180ce0b820bdc04f02f505e60278178832301940c8418d80ca06320c7c065031d0aa602882a881d70134075406f80c201ba036c06100d9015e0258056895b018c3ac410f80c6043a086c0630219044e0318112854f0144153449d80661d9a24cc3a7004d125604d84cc890b100c0b542ab80a20aaa241c023052504a6094809088ff052c0b5447785420d7a0b8c04b0066015a0b7c48500d101d603a849501bd026623b8170801310cc0ec4001813206040d580008007083c103400180860004260849d02de0024001847e8003010c2418499000112a625684be890b121403a4489809e13720d0c4ef0951029603080a503421222276c4a7096113ae0ae81f889c706bc0bb44dd835e1e02253c4e509c511f6125847d094d124e12d80a18146124a017c0a1005d133602381810052014a243c4ed090d122601c806c890b12242758484805f0184017806c8917122c03a44bb89ba12ea000c05300020372246c48d00e9125624a84dd09151236246849701b9124e03087848223018c088447f81ba014c24984eb08fd12462768490891f13bc2664477893a01d423b848e8f0b00dc0364783809e06e43c0c14b02ed135e02781b9029605e223dc47b09ad0b1601a82c482af09ec1a1415582aa055c223477f81d2082223cc4e308f212c4125477d83be07d2257c14f004d11f623e84ae894b13c4252477b842a035c0fa4779815e096a0e5c1d103960242195c15b036e0632190c32100fe0caa3bbc22d046201940a681b503190b8e033830104ce0b8a268c2b50d8d125e26884968eeb07840f94773810a022c013414f829e05442234771861202423b7c0bd067d11b621d844106b9115622a846c8edb01e404381468ed7114c235476985fa0ca23b3c04b0152015a3b2c0ad04a607621b0c0cd02c2009a1adc361087a0d6a162c04b01560b1402b4763866e0ce422281f30ec305a40b180268ebf119c1d7875d89c2130e27784c28eb70c3c18e80908eb3031408745bf86620ccc0134425838a109210fc1dd046a087a2d5c5bf06ca16aa3abc1c50335) (ReplayFast.packedGroup 6 0x429c42ef8002147a176c337004d04be10380bf825e02fc08742eb815e0ca2166c0b103b10ae601381ed05630ce422340938126040a13ec313071106ce18a83db04fa0b320a9c15303660642146c45308e9094e099878880a70c2c029421b8572086a0ccc12d0971065e099836682df0fbc19540df829605da065c1e7040903260af87a8816f052c0bd409f888a082204dc1e10459024e271810480db0c0c0db83f1083d01a622e833507020d6202cc3810f4d014e15b8252808f011c02986ca808f0ae42194043896e108a020c14d02d500a61d28026800300a400082b9009a012c15682b505621a4c175868e802b116c2ec400180520ae401482b5008600041a880c90082021c03c804b002a00340878697023601b43414043800200a41a880c9013e010c1c387b10082154a021c5570f2e1522015c04d00960402014c001009a00a402580c9020100a602c802b055a014406f809300520b0417587348053024c02c80010056010c05b8029055a0bac25d8495090212440654043813600a402882ad009e013400680170dea0604160870900861c2c240848702de1b4403481930332011c378416f811605ba049c02b00a2086c02c802b000201440cb80df00a20324156808b00f21ccc1a5842d064a101c04981ab8d36140a049c2170125037e04480df0355094e3a582bd0ea106ae156805108660bac10d419785820afc3a34059813e0002015c0010056016204fc04b009a0bb202cc04b00a2032402080590d0201e4006806d80de101c0364059809601443c3811b0d290106028804d0f4615141ad83750a9100ae000804b00a2013434886b3055a065c12986c300a60d3c15d86c50d720e44027805100961a9c02686910112021c03c80df0d5e06ac01581230f121a52015c04b00a21b0c06480890082003400b839101be0a341db86af0fba027c20383f905ce0bbc0c686c10d021aa4179802b00b10bb606480fe84a700040cb80c904a6012c02680fe84a7012c028804d0d220e1c1a786c4832f0d940a4c7d50ad1037e21787648127022c03c842d0d19011e1dd816a8013061c10f400180020024023809302920dcc3d8834d01bd0526028804b06e61ec40268691069e037e1c4855681270dcc3d88051009a0ae425d82c10e121cd41a780de808f011c15c8047055a01440278093057e0bac3954093808e0ab4028804d01260afc17587048127002402382ad00a2024c17587328127011c0c0800106e61ec404940df830213ea049c34f09f5011e0008009055a011c1758092808f10b41b987b1055a022c044807900a20134025800d002e0c9406f86af0d220d3c20383f905da141c0c680470d01037e03c82ad01160c941b9804b069a0ac417586ad00961ec4044800d002e101c1fc82ed0a0e063433f8047890a065a004c2ad00a2012c02380df00121a1c15882eb0d09002602382b901be0224028804d00961b9437580ff04a6002206fc05101be0ae424540df80a2012c06f8686808f0ab4028804b008e052419186b305620bac358432382920ab402882b9057e0bac39c414980a2052415c82c10e79011e023800084370afc3a5404786e60ab402880f707160c8c02386e30fbe10bc10d843307c1086e15c8092808f0ab4191804b084e0ad410d87e3008d109e156832300a20f84219821b0fc50f861b987b100a201340258691069e155a023c2b90d95000602382b9084e1a24023805100020b04279873c8003011c15f82ad00a200043a582eb811601e417583e0800310b402382bf0d121a641c382ad0116022403c8051064a1a7c38c80010e66101c0eb400180a20134382804f0e5600040ff84730e891a7e03c82ad01161b9a34dc521038a153234cc2ad011601e402882bf05821d243a986e90e9d011e3448427008e0524279c0f707210526028804b0d660ad435a40478d121af4026804b070e040c0238079055a022c1928149055a01e404583e18fbe0c920a4c42d01270144025805f8d8e0ac435f40478d12109c35e82eb03e20c5c1c3804700960144350804f0d4e022403c8017080e0fe417681d7031a1a04357819702fa13ca023c2ad011201e4027804d00960ac4352868f0d321a7c35f814902421b84201840705da1aec1f081d70cfe017c17b83bf0d5a024c0be8046832f065c0cc869a8d7b012c02886c505621af436682b50d920ab404580790dd310b4373c2eb064901660cb80588dc7022403c81d88dc3022c03c842d05ca0c92346c3250d17100c1f3428d80320034148840305191a262a480d7084d12ee028804f0e3a1cb2219c2c10ea1109e213805100961a1c219848b85821b9a219c04b00a2109c374804d08660e1c07f4433884e1f8402580510d0e013c37082ad011601e4194843309161b8a213c2b9084d122e0c084fc884f012c346804b0d16122c156842701bd122e026804b01fe0e1c06fc2b50d11001625e84bb092e122c00280de8877110421d835e8fc7022403c842f07ce10140eb47e180a21baa3efc019001a0ffc1fe828e8f0f021c3c3466f88ba19ba234c45308d11f5610c876a88b31db4081421188b208442ef471d80a2013c02582b505821a9a337c051009a0cb41af466d8a2e158c0b684fc8647022c03c832907fe0c8a334c18102fe1c722efc04f009a077c10445d980a2013c1cc83d4884f022c03c84268133)) (q (ReplayFast.packedGroup 6 0x8121e9c55b002a02440e6820d04ad0ede2d084070c550a0e0e38586842705041c7415388361074226844f02a6157c2ae86670b8e0dec27882470425054e20d841d089e0edc0a984370b6a13c41bd8283048e14a42938213855602420a9c3b7089a113c2de85fb03be113420d844f0b7a154c2aa828306fe1074048814507a6177411c844902a6084c10282550792072436e859e82a7054c109820487a7084c24343b7883a1134227844907a60c2c21084db096a0fc41f783b70f810fbe2de85530aaa091c1f743f188ea13c41bf85530aaa0fbe18c862687a7106c20e844d07120dec1bf85530aaa085c0484397889a112c1cb43cd889a112c20a83978ce2199421b8648820f041c33a432d81621da2091c32d024509ee13d834a86ef0364217879e856b0e5c1bb417788160632005c07d02ed001e2038324800b0bd409082b506a20014003800a800b0ad4090835100090abe1e683d3088d0a5e23783ef088d0016002829684bb0abc12e419188560ca20acc159032104a609a80ea815b02b409443c584d60aa2103c04b015202420dbc20b0f5901b60db830307e201b4170802508020632073c0e7040d0f0e1e283c280bb017436740e182420d440704109807e0a4a03ac1090135002e03a800500160a5a0bfc71f0e5205fc35b4439846204c4115413d827a0e3a1f6c13d07150f66061810c87830adc15786be8743035c3cb43778336061c25f849e8493020c040854704910d8e032806309950c26011833b02670dbc0998368851b10042a34229889e13b210bc1410721065e10b82370bb20c24146416f8452065c0b743098d4e121a142c3710f0a0d8a0f4c1870c79049611b825682470a141a1411f83d2009a08ec3090d49046e22e838508e90456091811f024a1bba02ec05d0236045202ec11d0229016e02e805b0e210dae10f823508f90c06351847485570fb41c441158dae045436a411b82361c3a110c1f104b5030606080ea83bb07741104133826604320ffc72703fe1cda133c30104ce0aaa195c37906d50be61bb82f906d10ace0a1837b0d5a0e3a130c0e9020508463498027019a07d2100c31b071106ce107845f0365055610781df0d3a05520d9c1df036608e43e38206837f111421f835c836708343be417d841a1dc20abc03f04c10556107869882930ffc20381d4819305540bd409980a201341ad851281170acc3a6401589fa0524045856308961f2c00a8401002a130c00085350116158c028804b0a1203242b081b30a75022e206801582fa00542348568802b005428b81570acd00560be80150ac20264028804f04221a7c045856882fb02641e2817d0a2e083c2ef417d8ace0264000853507b215a40abc0150ac2113c23384e708f6108c0e3852b042a159c23384e708f6108c0df84e109860264027804b02fa05741d784150ac9005604c801507ae0caa00ac015013305242b385630896119c273847b01321a0429540998ace158c225846709be1294273847b0982026428b866d078210e41008233042a095c0df842281170e842b280010a6a1104045807900a20134025843b0a92155c0ab844d064e0eb413982ca8133083404c4045808a1232002c045000907260e681c901211ab6278823d04760bfc04880b104b51a3e09581bd02821e44048422f836e1a3c11780c3021d1aae0a286a289db13b423346a988221e4a353c2570d4b06c43dc46a3847a08ec048438d86f20e3234bc06300ce0dba0f4c1e90d2d1a8607182088d3f118c1ea44bb866e09c2232c46509751a760a5869486eb077c3d5419b830e066a125c3750f4d06560ca824a868f09e41a342b188c20ac2130c06704c11a6e0f081f484c3098401345038d2e140a34cc0e90d2a1e6c0dcc1b902f10c1618282a8897f12fc1f5466984be1a4a0bec17d0d3a19a438d469788ca0ac2349c1e303ca009a0f4c1e90d2d05f60be86928d2f07ac0134183837605e2068c0d103f2078c013417d830605f435141818d6e1cc40c087288d2b11943bf46938e4619a43554019801a0064025805105260b2a320c33b05c1183e30783650c810a6e14d82d08a030004280431186220c7c3d743e9872a0fa2348c2370455010e0af80428d1f09040db822a86330c6418680908d1b072c12d402988c2111c1d18028874b0e9401343e1889e0f82344c03f051e1a1e012816a87c30e541f0468584e60d2a341c337074610ca31ec63d0ead109e0e284268087071c02183ae8d03071c211463d8c7a0eba33fc7bd08f118f625184c6896712cc1254451872e11440b683c08bb30c24146451f853e107a283c26b055508760dd821c896711ec25944fb846613ec0cd4503866e1d8227dc1850f1913ce19b832289770cdc22344b982d207e225bc1c5084512560dd8176852b0e6414a44918382092a245c63d0cae0d9430541d780c60194117407f811e01fc0eb4487846e09620b7c22b02de111a242c23708e908b60f3823f045912060f3823f04550e9623183a5088d11e6118822d036a0632229c273075910ce2308446885f0cbc01f803b069110b632785990192160a213c47908cd0eb63ae83ac87c3057c3af43b782721e3a1c9c39308961d7a1c3c46304110dce23082a106b101c601c807085f30be41c44367867a042c1b5434f847e117c23a432b800214d2191c45d088d0c5624c838a85e7) (q (ReplayFast.packedGroup 6 0x8cc11a851902ee1e32027c4010033003400085370a1a113c06e807909e90036015808700320034027844f03e2059c1fe87990a9a06ac3d9404f801a013c03683db00a21542027c02b013e0034043805107ae0f742b6866f009d003600c802b03e20864006855104f61502006c00d002e00640b58401010e006401581f102ba026413d834b04e6113c3da853c8133021c22780dd09ee153403cc1c70f650146028804b04fd006600c80870056037404c854d09ee027c0e38422809f00ac10c8079009d027e10c85508033026400c80148133035c016c02d068901e601580dd043202642b8404f8ab2022403c8051009e013427f81d902da1bcc1a887248133071c27f401987fe0c6c028804b05a20f6c00c4087802a02ac189850e80db0864015c0870056035c06d80990a8a027c03640db80960134081802b0132035c06e808900f20384288811501e603e411a80db022e146a08ac13901ba08cc11440db80a2013437e834d0dfd02ae1c483790a2902663b581150aa1021e026804b08b101b606d802b0096013408180dd010e01440558233023e0d6c04c82350a3a11d41d2809b0f1a09f421e806f00da0da208fc23301ba022403c87cd0a2608d428e811784a6026a055c0dd0272093425884a708ce08a4055837b0131045606b802a81b701340258103009a012c08080d70ed60bcc06d876c81f30144027835103fd03ce02680f306a21bea06dc0db0a660d942a240f380a2013c02681ff0e05027e026804f013e01441bd879c81c3117c2ef40df8616108206ec7d50a5e0374292844d08ce138426182ef0a4203841a2844501bd038606b852081bf0d2c3cc8273091a14b206ec7b106f6005206dc37b0f61035606b87a2816b08dc0eb842a81571134227851281171a8c08e402f805e1b2c0458750813b110c21f8445043a0f5203ec3e707a9018e3bd8053888a035c1a24049836a0352017c05307821b1a016c44503f1002e251819a800b0014019805700fa1eec1e583c90296002c0538463015601dc02581df041e012422384550b7e122c1c7847301ba03bc3be4005800a052c1e48182800b001406d814b005a10ec00280db01ba05d401780cd01f2015407a804b047e091c086806300c21c4c38b81170db1018e20d80908093119408f40058296001407780f303ea077c24a400582960014016c0b70372117c0014005800a027405a80550066012c1e881bb079e0b2406f82ff03be083c00181f501ea00b4201832708e60e2a016c3cf00060f4416481bb08fe00b411c82cc805b0b2417f802d048e0242016c19300c6019403080670dda1c1c37c86d30e161c3437b8473022a012417b81a9005903762318002816b052c2068182813b0f2405b845f013a052c1e481b9016e000e0ef8002813b0f2405b80ef0fb501ce223805b867a0cec013404584da0dd2002c2c7000900be0dd87db01bd00160a584950fb60b1400280f90e81001600280bb0046006c1ec846d08760b0c156804b008a1c5408b86db06c200ba022c0b5024207f406e849b0952027405d814b05ea01141df8298808b06bc02d8044800b012c0a5815708da10ec0fe83d905860b14156849f0682020c3dd83bf000a1d443aa82f701c1001603980f908da0f6416180050e7d01ce04187bb077e0184031846d087607f41ec82c3055a01cc25280e1853212f424b80e085330d4414c44a58db6045c38a449f8876052c231818288db03bc0f887008877052c24a43d981ea03e438b434183de06da096c391025a0e2212ec3410edd031e23a868f0715025e085833d018d025612e8095012d0896098822507b109be137846c8017002c02b432986ca165201ac0350525030e1ec80c3010e0a0c349430981620ca2182c2570d56096a0b8c45f06f211d2053c0a702e104ae22e837b08ea1f0409582ec85b308d4114426f860a10ea0eec23503b9016619a838100b21174255415988ea04c4176411384de0da206ac43f088a0562061c0c30225033e06780d5004d001604e800485070b64184419786c6065a0c8c0b10321097617a825c845f036414141a783be140a0bdc241045d05e601d84ae808b05ec0bc81fd034e011204fc43d013d123627583b086e7117423a837306b208ec28f448585a6133416840c18182138c1a241e784ea0d0a097c45f045a079c11f812e885f0cbc21784ce88fb0aac192838888d30e4416280fe83230bfc0c84449882e0242219c399086510d60e3873082b708e40ad411d823a11d20aac1550ee110ae11b811d0909108e22787b287e30e0419a82da87df096c12b813f0d450fae3c1825682371a8c08d86a8823b096408e825687a7014433442a784d60a9a1e6c03d09b90ef610a81f2874b116c23a42ed840611d20a3c0770102051a05ec0bd05d9028e0ef8375074901be05d810e806f028c01b806e80430cf419d876080230084008816a876f0e7c1de439782d21e7a143c7c907790a0e22284b8841b0a1c1a44185841e1dc20bec03b006604020a9c1df041e1a52083c3cd072e1034083815302fa113c2e282390bfe0a0c22785c5047217fc11984b3084505f61e68397081a041c0a98673089e171422686610836107421a811b02fa108c269848f07d606143c685e1030e0eda0bec44902fa16840ad81c50bfd05f62c381c707a617fa0adc1df02fa083412b825902b6) (ReplayFast.packedGroup 6 0x34c06681d3085a194208ac0a107420acc05083a10be5037e05082af01bd02061bd8115010204f418d8116822b11741bd811505d9045e22e8411081a13c408b8203026a0f1409b40df81420e8430e40d182b6072427940a181be100c06f822f057202841298313058a0e22050c0d1089e037c11782b9080e119c27081a1072a1d7c0ae80a10f3e04e402c82db00120ca209cc3130dbe0e2409c8379045208d42e940a1889e03441d680df0572101c23384e708f602841ff82d500b20ca415d84248143113c1d68273045e0c4c36f8389014203d41bc82c705e10ae622780d7069609cc1d687a3057108be201822f0c9e101c17a422f889e035c13d834b08a608ba06fc2d905c60bcc1fe80de85e7035c3d187990c0a0d9431342d98c3a0b8c06b82d885c70bcc22782e30c3e15f41f0859085eb16641f0858285e71014227840105e6037c171c0d7005a0b8c0ae87b685e7113c31b861d075a035c34242ef896e11442ba42e381aa18b216dc5cb06ca174206fc44f08ce139c23d862301be186a16cc7990c0e0d9431442d58c860d9430840df86f2037c1c4425384a61832162c3790c8d0ae6316827b00b20d94331422f8cd60d9402c40d18572034420185e881a3035406b8345068e0ccc117852902b60342161c45b0446111a15cc2b9058617d215cc2c305720b0c16242c785c60b2a162c4070bd10b0e06b834b01aa113c13983ad0c0101be118843900dd0ae62c583e10af1047e1a5811f02c200b2159c523042d0abe10b8363025509e613c859a801b00342bb4279892208d42eb426384f206a206ec38501b909762d383650b65064e2228192844b0c6c09640b5873202d210bc45d042d088e21f8224837f098c12e4049844601220bdc08d02f5069e22081a6826b13c41bd8203026a06fa138c271087a0f52112c445044a0caa140c20b04eb00f4149420d8836022a0e9c1d3066a00a20acc32f06f20564195405180a2139a0c9c1e3019e08340d44129848609040c9411f850209d4067811f0689040e01182e08173040c05c8128849f0dec278824f071d0ab60a2841d01210a7618e80ab06fe107409040b9820a02e408141e7868a079c0674299826a11d2108c16501a61e7a0dcc1e104221a6a0cbc11d082208f40dc819684fb112c13e427f850209d40d44137826e04d41ad413b8276040a13ec44d089e1702112c379044a11d213bc0d70f3d09b619c815a84a70d9431f4247827e065a089c44106f2044a073c24701cd031e083837d018d02ee05d8776849b0d543bc832684730b4c0cc80fe816b0e74137402588be091c05a4013804a004c0b54237865e04cc05d836e806b0cdc01a4233865e111a10fc29d067e0aba10ec04700b108661e8835a842f0dec0634107835a048408341eb83d61a82051c05b0145084e0ef87db041e08460ba81f283b30cdc01441d7862e0e420d6c37f07d90676107819c80b31f5402c4107842e024202cc059035a035c3cf815d0f46075c1a58619020e09cc3da41d780b2035c3d18616835b1f540d6805901aa18520d6c059035a07643028619020e119c27084c301ae101c1a5857b03ae163a0ecc059035a185a0ebc2730fad06b619787a306560de418a419d81ae1df200bc349002e0ccc198816502c2009a026c73f0db21d0c3a08701009a1cea06ec383012102d61bf847480db057434283b080b3016406e806d0169046e087806f00221e7a07cc411023502d602c80dd01f2122c22e82150169049611b81d703c200ac10a83bd024a121c0ce814d035a04ec09f81d9031903e602c80dd046e005206ec0dd01f107fe13580688003000426c408b8002022a039c00100e5016e000805a816b000405a40c78002031a0fec00107dd05e60008178819f000406741ed80020c120ecc00108910476000811c839700041db40218002008205ec001017900a6000802881470004051411b8002046a0dbc001036d0726000839e838f000415c41bb800207220dcc0010d5506d600082b28357000410841a78002069a0d4c0010d25066e000831881a30004068419780021a320cac00104ed064e00087ae82ef00040e5417580020d820adc0010ec1055e000876281230004048412180021d6a013c001004d047e00085be822f00041bd84f104861aa418f8212822b00040f0841106f613c420982430622084c3d740f98c16184402c87d50bca184c304860306f2101c1a7858d0b4e071421140f3874e13ca072c379065619041b6405980b203761ff860280b31f5402c40c5818a0db202cc6130c22182406e805909150376000860d0c12180c1bc87cf01ba170c070830d01be0c04269843d08ba123c16d836905aa0fa430740e186f20e2206ec60906f2172c2f280870716117c09c82d90b4d036e1bc808708fa10f417c40ab8002116c20d8300813f117c0434099841e0552005c00b075d025e22f815a8017002c263409583da039404b408980020ea2043c00106f21f3c063407982820e32036c001032d014623d84b6809f0e041ae404d86a60252025c3790715005610a87d88003000400a4017802e07e2000c001042a0004026804b0286040a015c1e10d2100662228344802f11141a4400d846a065410f40018056083c0158001001a005c10c8538802f000400680190a1a013c00084f501ba14042278089002e119c27484b50922)))) (q (q (ReplayFast.packedGroup 6 0x1dcc283402d8cba03942ed4029874609c200cc0d7003207d2003c2df046d000610a80310002050c003821504c2037a003c001042a037c0038029051a096c0a280f88053073c003c001042a037c22b802d0052101c0b3805707ce001c0c084370af900b610a81fb03e600a4203800707f600da003c0010052101c0038251016100a62a38215000206d406f4007800213c406f4001842a037c22b8001080e00b2000c097005a0ffc0008063005a085406f8047000e076c017802903f607d421f803d05e200e40d482a308060444035808a805f0bec03c402987ca0854014803b03b6011c017825f04ca058c0d5402f842a0bc40b88167009100a61f28047042a037c0f981e3007a100c06981ab00b20a8c03c811e800f00b40238001042a037c152802903f607d40f2803d02b6001a014c0df0002018c0168215005200ec0f7813704ca001e050800680530854050821503e600f4201800787ce05c2000c21501be000412d825708e60742000c063000e00040bc80de8003018c0038029042a00bc01681f50806017406f843f023a096c09f800103a101761f28191042a03c2017c02d0806037c22e8063005e07bc003802907ca0f3409e402f80c6001c014802d042a037c0fd81f3088a10fc076840306b2096c19683e50439001e007801f00ee02142a3828d080a001c1f38291005d00a606f8461042a017403081f503e600ec02b802902a20f54214840f03f9018606f8061027e03e2030c09d0852096a02ec0df08c200b410a806100ba07d401d802902c605440a5807c80bb0854016806101be110c0f281e1013a07bc1f3840702d20eec0ad80c309760b5c0fe809d014a13bc09f805c80c307cc345809c805307bc05e80cd0051011e2038546805b06cc10a80df08ae011c0e5821500c601c403081fb00ca00b410a84d503ea00f41f2832102e10196053802d82ce01fc1fb802c80c3011c03881cb00c6037c032803b03de02a406680ad0f7e034403040ad842a037c0b085b9003e09ac15181bb06ae04ea054c1ef0076033405381670f7e0342053c28b024501961f2821500ca15fa038c0470396085403881f5014e02740d88307020204143e180ac814f08540fd83e702ce13bc09f810480e3011c0e580df00e20e64053803b03de058c0b387bf0259029e06f821503e601c406980a7054a06a42028546814f037c10a846103e6111407681f3088a076412c407180c6072c1f380590516072c1908215021901960f9817f03c611aa030c07f00260aa2023c1cb042a011c0fd806101be085402381f5088607ec0e58063087e01940b481670a8e06a415281d3015212ec03883210606029c09f808a814f095405980fd037a1d62032c32107ce0a2c05340478396011c10a806500c30f9405b806080cb0f9410a81f3088a10fc0648061830215fa023c06303960c8410a80df019a034c03081ef00ca151c0b3804680cb00a40ab804787ce011c02c406181a607cc0f181dd0356019403081a50a8d07760f9844501be1184152825b01db03b41af41d988c211cc1ac41d3854a02720e8c1d103ea111421f835883a303b41ad403d807a0f4a0e5c1cb039f074406f81cf0a8e03e20e5c21504b604fc06f828d01f102c61c8838b016210c417e832482f3074407c4171823e016209ec05f00b104e619184f304d9011e02384d1023d04de0b18399025b0ac40ec802682470f8c190802e823f047c15f82bb0d95047e35f82c10e99037e03180de81b30a1c06c81ca80930294249403784ae096c01b8049034903c60788058814f043402c4031814e00c208bc03b029e111c0bc839d02d502a61dd80a8817302e412c40a98d0e0a4202bc48907d500be0178058806307ec01880f500ae02a412d411584d61dcc15340a7814e1f1201ec03d007e07ea02fc21b00bd04363a086b7057a1cea078c6b70e820adc39f40df81be08543e881b3004a127405481fb01a6015a072c1870b39037e3e9848a81430bfc03cc30905d6096a036c41b053a0e4409682ac805b06c420f4025842a050c05c8014802f009400b8379018a0c0c17080e50046043200bc23f02e10036012841b083a066c03c8090801300341578009001a005c2da85ad06f20e24189825c802f035421b80d70b5e09ec2d483650b790036004800d0b6e0e8406b827b0b5500362d88009801a100c004862101aa18c2006c009001a196406a8678801b005c004844f005a119c27484b509c20684261806d01be028406b834b04e60ec43eb800c80db113c23384e9096a138425084c301be01b42c284910382057c27d406d81ae01b43cf40df8b3603542d140a1889e119c27484b504f21612016c009005a17dc06b83a104f617f41b285e6802f101c00480170c410146078804f866a11740274017880a14fc00b402d801217b200bc0d7002e0d1408f802d0662059414740098142045409b8139022e037c0918009089e119c028854f042d002605080df022e048c09c8137022a04f40048598827b048c0f0844f08ce139c23d84c10caa0bbc3228651066a10ca08bc0a1022e04ac0508117026b0d8c10b41178142045409c83a1022e04d2028c21700a2141209cc40701bd0026227846709c2068400485d4826f0ffc06f4135889e119c27081a10233175411a81dd023208a208bc1e1089e119c27084c30c9e19141d7815d0f3e) (ReplayFast.packedGroup 6 0x8ac1558128804b100c000879f0eea005407b804b04ee187200ac015080e00b400081e1006201bc00a83f9001200940a682770c9900c600a840700021e7c00a802d002e05341fc8024805b100c00a401d88de08aa00ac015082a0072012c1e1004a11e200ac01507f60072012c03d0235005600a80d70c35005600a83f7003b002431a401580021e7c1b18014802f07841188439023500560ae861b00720d1421e834b02f6031c344400f829e0eaa003c13903f100060038001002a0124007401588220a3407c821500f6091a007c001000e0204032840b0003001c00a8001002e0a8401a800f09ca01a43224017800e0054000800f09ca135400b864507e20092007c015000e0074016803100020a8401a841b042a093401b800f003e1f0c2a3829308ee0b2c22283bd03ea068c07a8220806f106c10a845d011604fc12d81cd082a102201ac37b002e1f0c1ad403180c60052016c007002a135400e83df00c6005c0008215005a105c1c1830705fe0dcc164803505a100b622e824d0116015409f82d3053609d4082401d800e005400e8086804b117419a838108ea06f420f830706060a1200ec4f1002e1014124401789e208f40de80010242093c0da4015802a001c00b83a10cad005e0958006802b00541fd8008802b001c0248015000e0e843224015802a001c21b80170c9900560038017086e00c2003c01d000e195c06a801d0cee001e00a8407000e00743124007800e005400e84070c6a0cbc08982c2803b0054012801d000e00b4000803f0f9e0a7401b403f802a101c012861a802b00542a38001000e116c10a811d047a083402a813f012500de1bc838d028a02aa018c5810b6a165c325844f00f90056003840d002900b620a8008802b0054003841500590056003840d01aa005200cc4c9073200c41194015802a009433b4015800e0054003845b0032106c01281590b1200dc06b81ad01820d2c2348141083a02442b9856f0a1614c4021856a806f001c20d8025083a100c06b81ad0696030423481410a860242012c0250033105400340158002151c03640078032001c00a801d880e187200ac007002a006400e8007080e027200cc007080200dc00c80d50ced00660318007080a0f7c003840501ae00fc00c4037803a00960318008803b0fec003401589aa00040a18015042a1f4411d823d037604841be838e800f007422281e5009e001c01b802500020ffc09983df05ce099c17282c8804b001c01280630c8900de0128007003a00dc023861c80a706042c140478a8e000413f87a4806f014c30d4025800e151c00e843f006e047411d823d032e009201bc215000d00963e8807f0049001e00e8007008e0184222806505061a5c0c9803680c3001c1ff801d0446011c027800903c6063c222843f01920f7c03c404787f2001e0468061011a007422281e5008e04cc033861d03c6001a023c08d0816011c31c408d80a60074111861a80a7014c00e408780c61872027c403010e187400e81e5009e00040f18547032a11141a14087809e085400e804f0002151c21f811d0476031a027c403003a079402781ef07ee00242a1815b068e0272027c3fd003a0fdc04e81e503c611141fb80090a86079c01883e501b10076027801d010e023432b83f90b06193c2db859907c2194a046c403010f0074027861c803b035c00e404f811a013c2a38001010e0804112837d02ee07b2043c04f0a8e02340a18015014a1f42027c01d012e012c0278086812f007406b861b012e1932052c0b9047608f403fc07f040d015e3e7804b00ae1264010832a813b0024312408d803a07c404683bd01ae187432b809787f20022046c09d003a07c41de80f701ae012c04b81d7081600242f7865b0b1202342d2409781ae025c30d409d803a07c41de801d013a035c1fb8036813b007420180f701ae012c30d401d803a07d2023c27d008d00de0048656803b007401b809d01431e8c32b409d842a1e8c13e846709c217cc0d081190b6d01860048638806f08543d180370816002407083170c4900de3d18215006e018404bc3f9005b0024016406187be1e8c06d8379010e012c0d6843d01f603141958267024e120c167403787ee100c1bc80db010e012c0d68389087a031418780610655007610a801d006e102c032c0090ced00de00e83ff042a007401b840b001217bc2d2858900ca196c046c67d02be070400585ce80cb085400e8037081600242a18345007e10f41f18413018d00de1fe801d803a19dc00e803707be0854326803f868a10f4198834b035a0bb4060837d0ece11a407d8199090a087200ec215003a09f400483f9008d007610a800907f2085400480370c360d1421e834b035a07e4344803f05da05ac1be801d00c900de0fc815d042a100c1fb80090bde00dc31d407d83861eca03cc5890b9219ec2f185a50cfa05b40c38720807318e401c863680eb090c03a401789e2092c0988202801b1f3c0068415002d00de33d85e30b4a19f40e282b4805b176c2dd85f90b3a197c016803680e3117c073406b82420b2a032c419020d0186081812680bb0b3c09e40078f46001c06740578446012c04381f7009f10f424c832a80930e0422e804f05320bb2023c5eb0b2618cc2e685af046a109a01ec08d031a10e201cc3930c5d00de0e2836a80630a24131402f84d6)) (q (ReplayFast.packedGroup 5 0xa00bc0150006000422f81df0012035c069801b0ede06fc022826b002e00a200dc1df052a133a00bc0150772004a001c001041e0554000845f03be005c00d83df002a135c0a580050f76000c041808f01c606dc283805c8037005c00a81630305005e000820f08be077c0f582090012035c06980ef002e0f7c00a801b02c200bc00ec05d0416101c084401b8002117c0ef820f041203bc06980d70366075400984cf03021dbc04f8582802f000422f81df041e082400480ef01a6035c0f581b3080a075400b8057002a058c017805302c6000422f81df07660f941dd8073059601dc0428403064d005e00081b3041e10140ea845f03be082400480ef01ae005c0c08580802f0ee400ac185000100263ed8000800f006c00f833e8003007422e800103c20d8c0038009066a0e0400a805106b209ac0dc401584221e7c0b0845d03c20d8c04a81ff004d0026000800900560052004c001000e062401c4007803a117400081e106c600c41188007066a042c0048051022e1dd2004c001000e04940198009004a0282003c001024a0784018822b048210e4118801d08ba0d8c0378017017e12b43cf8397000e04dc1d983b5006a043c01180bf08ba00b4137805501b900d605a823906b900ce00081e1006208c4012801d08ba0d8c01983350216111c044837707e21872019c1e106c601bc01b80168063007422e8001006200cc2098035098a1e7c0288001006a00e60928009004a19da01ac40b0067007422e800103c200d41138033066a0e041b8844707e619fa01bc39b000d00ce0008125004a019420a800103c20074079818b006a11741b1803908820ce40e380d3072e1e7c1ef81b7006600dc16982cf053e09a409480af01fd00de02c803700bd00e600081e1052e00d201bc78102e100d6000809b003a11740b7801d08ba11d2018c1e106c61dd434d803b029a02f40208447022e0e6c05d402d895a02fc1ae4025803a04d4000401d8002049400e80310012009432b401d80020d8c00e803502ca00540b0805b03c20de41b38369033e009c16e802c806b00043ba879f002a00c40048277006d00760188009002a000401a801d0072195c03a836306f200f4120819b071100f63c5878c8073000400a801d006200243ba879f006f03dc0258656803b00d400e8001002a01d40f0827706ee0cbc21780110082116c075822b08e20ffc3ca814907be0b9417382e904ce0d240f8872f009900d60188009004a1892018c3f90062009430e403187ea1064000801500ea0d8c070812101b5009606a8014803b00040f08363002a0094010816902ce0fdc3bb810b0392111c3c5801c805b) (q (ReplayFast.packedGroup 4 0x83c0018363047e08b43ba869b025e1204065810b0296034c05181ae8007000c20680010132000c206800308020054000845f000a002c0d98007013e10bc00485828017102c00140098be6166432785d50382057c0058652800f0014001800108be077c00a80110026001c19f840b001d001e0ce8000800b0ff4001c001041e06cc0ef8003000e054c07486830012003410981f3028e0014130400d8006001c000815301d205cc107800d002a05f40b5400d8002077c001800702a606cc0748009041e0a540c28005034e051c130400986f60862003c00300020054003800d00121f6c0b0816501ae03342a580a28013000422f8003002a001c00481b3001a057400b84150caa194c2ea85f30c9e07a42cc40178002117c0018015000e002400681df052a152c010400981ae10bc00c87a0800f0054001800108be077c00487db02c2059c0b280d7019a001c00b8005003a087c08a401780021f6c10781df070e03bc203800108be077c1078205048a1f6c06680d702ca059c0b081b305020174135811502ea0b4c27c82cd0301001e00183c900021f6c06b8645002a0024000845f03be083c10287db01ae000c1c380ef048a059c1f38071080e0a041e183c7000e01aa004c001041e06cc0ea80170012035c2c085f1086a192a00bc0170792) (ReplayFast.packedGroup 0 0x3ea800108be)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12971 : (runProg 5 (evenMask 217) (s12971,get4 s12971 0) p12971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h14 h28 h30 h44 h46 h52 h54 h64 h76 h84 h90 h94 h108 h119 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u110 := (R u46 Z2348 46)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u45 := (R u62 (R u46 (R u14 Z2358 14) 46) 62)
  have u48 := (R u62 (R u46 (R u14 Z2364 14) 46) 62)
  have u42 := (R u62 (R u46 (R u14 Z2367 14) 46) 62)
  have u38 := (R u62 (R u46 (R u14 Z2368 14) 46) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u118 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s12971 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z1363 u28 28),(R u126 (R u118 Z2813 118) 126),(R Z5626 u45 45)⟩,⟨(R u71 Z324 71),Z1753,Z3352,Z6724⟩,⟨(R (R u76 Z596 76) u108 108),(R u71 Z2016 71),Z4206,(R (R Z7255 u28 28) u52 52)⟩,⟨Z976,(R u127 Z2439 127),(R (R (R Z5149 u42 42) u45 45) u84 84),Z976⟩⟩,⟨⟨(R u65 Z31 65),(R (R Z1470 u30 30) u61 61),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R Z5713 u38 38) u42 42)⟩,⟨(R u71 Z361 71),Z1799,Z3528,Z6799⟩,⟨(R u7 Z710 7),Z2077,(R Z4430 u42 42),(R Z7576 u52 52)⟩,⟨Z1114,(R u121 Z2544 121),(R (R Z5285 u45 45) u48 48),Z1114⟩⟩,⟨⟨Z88,(R u127 Z1594 127),(R u121 Z2961 121),(R Z5757 u42 42)⟩,⟨(R u65 Z428 65),(R u44 Z1836 44),Z3756,Z6863⟩,⟨(R u76 Z802 76),Z2171,(R Z4546 u38 38),(R (R Z7761 u28 28) u52 52)⟩,⟨Z1193,(R (R Z2635 u52 52) u55 55),Z5476,Z1193⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u65 Z1692 65),(R u121 Z3058 121),(R (R Z5789 u45 45) u48 48)⟩,⟨(R Z518 u12 12),Z1920,Z3859,Z7100⟩,⟨(R u90 Z895 90),(R Z2240 u108 108),(R Z4650 u48 48),(R u90 Z895 90)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z2715 u84 84),(R (R Z5559 u45 45) u48 48),(R u121 (R u90 Z1268 90) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z1391,(R u118 Z2821 118),(R (R Z5664 u42 42) u45 45)⟩,⟨(R u71 Z328 71),Z1758,Z3382,Z6743⟩,⟨Z641,(R u119 (R u71 Z2023 71) 119),(R Z4226 u48 48),Z7273⟩,⟨Z1058,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R Z5170 u45 45) u84 84),Z1058⟩⟩,⟨⟨(R u1 Z37 1),Z1490,(R u119 Z2911 119),(R (R Z5718 u38 38) u48 48)⟩,⟨(R u71 Z366 71),Z1814,Z3591,Z6822⟩,⟨(R u71 Z736 71),Z2081,(R Z4440 u45 45),(R (R Z7595 u28 28) u52 52)⟩,⟨(R u7 Z1132 7),(R u121 Z2551 121),(R Z5446 u45 45),(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1600,Z3018,(R (R Z5763 u42 42) u45 45)⟩,⟨Z440,(R Z1865 u108 108),Z3789,Z6875⟩,⟨(R u1 Z814 1),(R (R Z2187 u110 110) u122 122),(R (R Z4562 u42 42) u48 48),Z7800⟩,⟨Z1210,(R u119 Z2646 119),(R Z5486 u45 45),Z1210⟩⟩,⟨⟨(R Z270 u38 38),(R u65 Z1700 65),(R (R (R Z3118 u108 108) u122 122) u128 128),(R Z5793 u45 45)⟩,⟨(R u76 Z529 76),(R u118 Z1960 118),Z3864,Z7155⟩,⟨(R u90 Z910 90),(R (R Z2342 u110 110) u125 125),(R Z4666 u48 48),(R u90 Z910 90)⟩,⟨(R u121 Z1276 121),(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R Z5598 u38 38) u42 42),(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u90 Z1424 90),(R u127 (R u119 Z2859 119) 127),(R Z5669 u42 42)⟩,⟨(R u71 Z333 71),Z1762,Z3413,Z6757⟩,⟨(R Z649 u78 78),Z2064,(R Z4330 u42 42),(R Z7341 u52 52)⟩,⟨Z1075,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R Z5258 u38 38) u42 42),Z1075⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1498 u94 94) u125 125),(R u118 Z2920 118),(R (R Z5728 u38 38) u45 45)⟩,⟨(R u71 Z370 71),(R u44 Z1820 44),Z3616,(R Z6840 u28 28)⟩,⟨(R u71 Z745 71),(R u121 Z2117 121),Z4464,(R (R Z7695 u28 28) u52 52)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z5457 u38 38) u48 48),(R u119 (R u71 Z1165 71) 119)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1640,(R u57 Z3033 57),(R (R Z5769 u42 42) u48 48)⟩,⟨(R u90 Z476 90),(R Z1869 u108 108),Z3823,Z6910⟩,⟨(R u65 Z847 65),(R u44 Z2198 44),(R Z4582 u42 42),(R Z7825 u52 52)⟩,⟨Z1228,(R u119 Z2658 119),(R Z5542 u42 42),Z1228⟩⟩,⟨⟨(R Z298 u78 78),Z1706,(R u127 Z3256 127),(R (R Z5818 u45 45) u48 48)⟩,⟨(R u76 Z575 76),(R Z1972 u110 110),Z3881,Z7208⟩,⟨Z940,(R Z2347 u125 125),Z4722,Z940⟩,⟨(R u90 Z1328 90),(R u119 Z2761 119),(R (R Z5609 u42 42) u45 45),(R u90 Z1328 90)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u90 (R u76 Z1436 76) 90),(R u127 (R u119 Z2866 119) 127),(R Z5685 u45 45)⟩,⟨(R u7 Z339 7),Z1790,Z3428,Z6785⟩,⟨(R u46 (R u14 Z656 14) 46),Z2071,Z4374,Z7461⟩,⟨Z1088,(R u121 Z2535 121),(R (R Z5270 u42 42) u48 48),Z1088⟩⟩,⟨⟨(R u65 Z67 65),(R u127 Z1586 127),(R u57 Z2946 57),(R (R Z5736 u38 38) u48 48)⟩,⟨(R u65 Z415 65),(R u44 Z1827 44),Z3644,Z6856⟩,⟨Z758,(R u121 Z2125 121),Z4506,(R Z7741 u28 28)⟩,⟨(R u71 Z1172 71),(R u118 Z2599 118),(R Z5470 u42 42),(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z1655 u94 94) u128 128),(R u121 Z3048 121),(R Z5775 u42 42)⟩,⟨(R u90 Z486 90),Z1902,Z3830,(R (R Z6999 u28 28) u52 52)⟩,⟨(R u65 Z854 65),(R Z2236 u108 108),Z4614,(R u65 Z854 65)⟩,⟨(R Z1233 u84 84),Z2700,(R Z5548 u42 42),(R Z1233 u84 84)⟩⟩,⟨⟨(R u71 Z319 71),Z1746,Z3333,(R Z5824 u45 45)⟩,⟨(R u76 Z586 76),(R u71 Z2007 71),(R (R Z4152 u42 42) u84 84),(R Z7246 u52 52)⟩,⟨(R Z966 u84 84),(R u127 Z2430 127),(R (R Z5117 u42 42) u84 84),(R Z966 u84 84)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R u126 (R u118 Z2806 118) 126),(R Z5615 u42 42),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1388,(R u126 (R u118 Z2815 118) 126),(R (R Z5653 u38 38) u42 42)⟩,⟨(R u71 Z325 71),Z1754,Z3357,Z6726⟩,⟨(R (R u76 Z597 76) u108 108),(R u119 (R u71 Z2019 71) 119),(R Z4214 u42 42),Z7258⟩,⟨Z982,(R u127 Z2444 127),(R (R (R Z5150 u42 42) u48 48) u84 84),Z982⟩⟩,⟨⟨(R u65 Z32 65),Z1484,(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R Z5714 u38 38) u42 42)⟩,⟨(R u71 Z362 71),Z1802,Z3534,(R Z6808 u28 28)⟩,⟨(R u7 Z716 7),Z2078,(R Z4432 u42 42),(R Z7578 u28 28)⟩,⟨(R u118 Z1115 118),(R u121 Z2547 121),(R Z5288 u45 45),(R u118 Z1115 118)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u127 Z1595 127),(R u121 Z2962 121),(R Z5758 u42 42)⟩,⟨(R u65 Z430 65),Z1848,Z3776,Z6864⟩,⟨(R u76 Z803 76),(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z4548 u38 38),(R (R Z7766 u28 28) u52 52)⟩,⟨Z1195,(R u119 Z2640 119),Z5478,Z1195⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u65 Z1694 65),(R u121 Z3059 121),(R Z5790 u45 45)⟩,⟨(R u76 Z522 76),Z1923,Z3860,Z7121⟩,⟨(R u90 Z899 90),Z2241,(R Z4654 u48 48),(R u90 Z899 90)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z2716 u84 84),(R Z5564 u45 45),(R u121 (R u90 Z1270 90) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1392,(R u127 (R u119 Z2853 119) 127),(R (R Z5665 u42 42) u48 48)⟩,⟨(R u71 Z329 71),Z1759,Z3385,Z6745⟩,⟨Z644,Z2030,Z4248,(R Z7276 u52 52)⟩,⟨Z1067,(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z5237 u42 42),Z1067⟩⟩,⟨⟨(R u1 Z40 1),(R (R Z1495 u94 94) u125 125),(R u119 Z2914 119),(R (R (R Z5725 u38 38) u45 45) u48 48)⟩,⟨(R u71 Z367 71),Z1817,Z3594,(R Z6829 u28 28)⟩,⟨(R u71 Z739 71),Z2082,(R Z4442 u48 48),Z7605⟩,⟨(R u7 Z1135 7),Z2556,(R Z5447 u48 48),(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z3020 57),(R (R Z5765 u42 42) u45 45)⟩,⟨(R (R (R Z464 u12 12) u26 26) u42 42),(R Z1866 u108 108),Z3801,(R Z6876 u52 52)⟩,⟨(R u65 Z840 65),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R Z4564 u42 42) u48 48),(R Z7801 u52 52)⟩,⟨Z1217,(R u119 Z2652 119),(R Z5522 u42 42),Z1217⟩⟩,⟨⟨Z289,(R u65 Z1701 65),(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z5796 u48 48)⟩,⟨Z545,(R u118 Z1962 118),Z3866,(R Z7156 u52 52)⟩,⟨(R Z913 u84 84),(R (R Z2344 u110 110) u125 125),Z4688,(R Z913 u84 84)⟩,⟨(R u121 Z1277 121),(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R Z5601 u38 38) u48 48),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u76 Z1426 76),(R u127 (R u119 Z2860 119) 127),(R Z5670 u42 42)⟩,⟨(R u7 Z336 7),Z1763,Z3422,Z6759⟩,⟨(R Z650 u78 78),Z2067,Z4334,(R (R Z7360 u28 28) u52 52)⟩,⟨Z1076,(R u57 Z2509 57),(R (R Z5260 u38 38) u45 45),Z1076⟩⟩,⟨⟨(R u65 Z64 65),Z1553,Z2923,(R (R Z5729 u38 38) u45 45)⟩,⟨Z386,Z1822,Z3617,(R Z6841 u28 28)⟩,⟨(R u71 Z746 71),(R u121 Z2119 121),(R Z4474 u42 42),Z7705⟩,⟨(R u71 Z1167 71),Z2590,(R Z5464 u42 42),(R u71 Z1167 71)⟩⟩,⟨⟨(R Z162 u12 12),Z1649,(R u127 (R u121 Z3045 121) 127),(R (R Z5770 u42 42) u48 48)⟩,⟨(R u90 (R u76 Z480 76) 90),(R Z1870 u108 108),Z3827,(R Z6915 u52 52)⟩,⟨(R u65 Z849 65),Z2207,(R Z4590 u45 45),(R Z7830 u52 52)⟩,⟨(R Z1229 u84 84),Z2659,(R (R Z5543 u42 42) u45 45),(R Z1229 u84 84)⟩⟩,⟨⟨(R u7 Z316 7),Z1712,(R u127 (R u119 Z3257 119) 127),(R (R Z5819 u45 45) u48 48)⟩,⟨(R u76 Z580 76),(R u7 Z1981 7),(R Z4122 u84 84),Z7216⟩,⟨Z958,Z2401,Z4724,Z958⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z2764,(R (R Z5610 u42 42) u48 48),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u76 Z1439 76),(R u127 (R u119 Z2868 119) 127),(R (R (R Z5709 u38 38) u42 42) u45 45)⟩,⟨(R u7 Z340 7),Z1793,Z3430,Z6794⟩,⟨(R u14 Z657 14),Z2073,(R Z4382 u42 42),(R Z7491 u28 28)⟩,⟨(R (R Z1098 u30 30) u54 54),(R u121 Z2538 121),(R Z5273 u42 42),(R (R Z1098 u30 30) u54 54)⟩⟩,⟨⟨(R u65 Z69 65),(R u127 Z1588 127),(R u121 Z2955 121),(R Z5750 u38 38)⟩,⟨(R u65 Z418 65),(R u44 Z1829 44),Z3645,Z6857⟩,⟨(R u76 Z790 76),(R u121 Z2126 121),(R (R Z4526 u38 38) u48 48),(R (R Z7746 u28 28) u52 52)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z2602,(R Z5471 u42 42),(R u119 (R u71 Z1174 71) 119)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z1658 u94 94) u128 128),(R u127 (R u121 Z3055 121) 127),(R Z5777 u42 42)⟩,⟨Z493,Z1905,Z3832,(R Z7020 u52 52)⟩,⟨(R u65 Z856 65),(R Z2237 u108 108),(R (R Z4624 u45 45) u48 48),(R u65 Z856 65)⟩,⟨(R Z1234 u84 84),Z2704,(R Z5549 u42 42),(R Z1234 u84 84)⟩⟩,⟨⟨(R u71 Z320 71),Z1749,Z3335,(R Z5830 u45 45)⟩,⟨(R u76 Z589 76),(R u71 Z2010 71),(R Z4154 u84 84),(R Z7248 u28 28)⟩,⟨(R Z967 u84 84),(R u127 Z2433 127),(R (R Z5130 u45 45) u84 84),(R Z967 u84 84)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R u126 (R u118 Z2807 118) 126),(R Z5617 u45 45),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1389,(R u126 (R u118 Z2816 118) 126),(R (R Z5655 u38 38) u45 45)⟩,⟨(R u71 Z326 71),Z1755,Z3372,Z6740⟩,⟨(R (R u76 Z598 76) u108 108),(R u71 Z2021 71),(R Z4216 u42 42),Z7265⟩,⟨Z1023,(R u127 Z2446 127),(R (R Z5153 u42 42) u84 84),Z1023⟩⟩,⟨⟨(R u65 Z33 65),Z1485,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z5715 u38 38) u42 42)⟩,⟨(R u71 Z363 71),Z1805,Z3572,Z6810⟩,⟨(R u7 Z720 7),Z2079,Z4434,Z7581⟩,⟨(R Z1123 u94 94),(R u121 Z2548 121),(R Z5290 u45 45),(R Z1123 u94 94)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u127 Z1597 127),(R u121 Z2963 121),(R (R (R Z5761 u42 42) u45 45) u48 48)⟩,⟨(R u65 Z431 65),Z1857,Z3778,Z6866⟩,⟨Z804,(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z4554 u42 42),Z7769⟩,⟨Z1197,(R u119 Z2644 119),(R (R Z5481 u45 45) u48 48),Z1197⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u65 Z1695 65),(R u121 Z3060 121),(R Z5791 u45 45)⟩,⟨(R u76 Z523 76),(R u118 Z1953 118),Z3861,(R Z7130 u28 28)⟩,⟨(R u90 Z907 90),(R u44 Z2250 44),(R Z4658 u48 48),(R u90 Z907 90)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z2717 u84 84),(R Z5588 u42 42),(R u121 (R u90 Z1271 90) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u90 Z1421 90),(R u127 (R u119 Z2856 119) 127),(R Z5666 u42 42)⟩,⟨(R u71 Z330 71),Z1760,Z3386,(R Z6746 u52 52)⟩,⟨(R Z646 u78 78),Z2058,Z4322,(R Z7281 u52 52)⟩,⟨Z1072,(R (R Z2504 u110 110) u128 128),(R Z5248 u42 42),Z1072⟩⟩,⟨⟨(R u1 Z42 1),(R (R Z1496 u94 94) u125 125),(R u118 Z2916 118),(R (R Z5726 u38 38) u45 45)⟩,⟨(R u71 Z368 71),Z1818,Z3613,Z6831⟩,⟨(R u71 Z740 71),(R u121 Z2112 121),Z4446,Z7613⟩,⟨(R u71 Z1158 71),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z5454 u38 38) u42 42),(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z3021 57),(R (R Z5766 u42 42) u45 45)⟩,⟨(R u90 (R u76 Z469 76) 90),Z1867,Z3803,(R Z6881 u52 52)⟩,⟨(R u65 Z843 65),(R u44 Z2194 44),(R Z4578 u42 42),(R Z7810 u52 52)⟩,⟨Z1222,Z2655,(R (R Z5534 u38 38) u45 45),Z1222⟩⟩,⟨⟨(R Z294 u78 78),(R u65 Z1703 65),(R (R Z3121 u108 108) u122 122),Z5808⟩,⟨(R u76 Z573 76),(R u118 Z1966 118),Z3868,(R Z7186 u52 52)⟩,⟨Z926,(R (R Z2345 u110 110) u125 125),Z4702,Z926⟩,⟨(R u121 Z1280 121),(R u119 Z2757 119),(R Z5604 u38 38),(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u90 (R u76 Z1432 76) 90),(R u127 (R u119 Z2862 119) 127),(R (R Z5680 u45 45) u48 48)⟩,⟨(R u7 Z337 7),Z1764,Z3425,Z6772⟩,⟨(R u14 Z653 14),Z2068,(R Z4338 u45 45),(R Z7381 u52 52)⟩,⟨Z1077,(R u57 Z2512 57),(R Z5268 u42 42),Z1077⟩⟩,⟨⟨(R u65 Z65 65),Z1554,(R u57 Z2939 57),(R (R Z5730 u38 38) u45 45)⟩,⟨Z387,(R u44 Z1823 44),Z3619,(R Z6843 u28 28)⟩,⟨(R u71 Z748 71),(R u121 Z2121 121),(R Z4486 u48 48),Z7713⟩,⟨(R u71 Z1169 71),Z2596,(R (R Z5465 u42 42) u45 45),(R u71 Z1169 71)⟩⟩,⟨⟨(R u76 Z185 76),(R Z1653 u94 94),(R u121 Z3046 121),(R (R Z5771 u42 42) u48 48)⟩,⟨(R u76 Z481 76),Z1871,Z3828,(R Z6922 u28 28)⟩,⟨(R u65 Z851 65),Z2230,(R Z4592 u45 45),(R Z7835 u52 52)⟩,⟨(R Z1230 u84 84),Z2663,(R (R Z5544 u42 42) u48 48),(R Z1230 u84 84)⟩⟩,⟨⟨(R u7 Z317 7),Z1740,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z5820 u45 45) u48 48)⟩,⟨(R u76 Z583 76),(R u7 Z1984 7),(R Z4142 u84 84),Z7220⟩,⟨Z961,Z2428,(R (R Z5063 u42 42) u84 84),Z961⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R u126 (R u118 Z2800 118) 126),(R Z5611 u42 42),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1447,(R u127 (R u119 Z2869 119) 127),(R (R (R Z5710 u38 38) u42 42) u48 48)⟩,⟨(R u7 Z343 7),Z1794,Z3505,(R Z6796 u28 28)⟩,⟨(R u14 Z663 14),Z2074,Z4386,(R Z7512 u28 28)⟩,⟨Z1103,(R u121 Z2541 121),(R Z5275 u42 42),Z1103⟩⟩,⟨⟨(R u65 Z70 65),(R u127 Z1589 127),(R u121 Z2956 121),(R (R Z5754 u42 42) u48 48)⟩,⟨(R u65 Z422 65),Z1831,Z3647,Z6860⟩,⟨(R u76 Z791 76),(R u121 Z2128 121),(R Z4530 u38 38),(R Z7749 u28 28)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z2610 u122 122),(R Z5473 u45 45),(R u119 (R u71 Z1175 71) 119)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u1 Z1663 1),(R u127 (R u121 Z3056 121) 127),(R Z5784 u42 42)⟩,⟨(R Z514 u12 12),Z1908,Z3854,(R Z7058 u28 28)⟩,⟨Z864,(R Z2238 u108 108),(R Z4634 u45 45),Z864⟩,⟨(R u57 Z1248 57),Z2706,(R Z5551 u45 45),(R u57 Z1248 57)⟩⟩,⟨⟨(R u71 Z321 71),Z1750,Z3341,(R Z5833 u45 45)⟩,⟨(R u76 Z593 76),(R u71 Z2012 71),(R (R Z4162 u48 48) u84 84),(R Z7250 u28 28)⟩,⟨Z971,(R u127 Z2435 127),(R (R (R Z5138 u38 38) u42 42) u84 84),Z971⟩,⟨Z1341,(R u126 (R u118 Z2809 118) 126),Z5621,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1390,(R u126 (R u118 Z2818 118) 126),(R (R Z5656 u38 38) u48 48)⟩,⟨(R u71 Z327 71),Z1756,Z3373,Z6741⟩,⟨Z599,(R u119 (R u71 Z2022 71) 119),Z4218,(R Z7270 u52 52)⟩,⟨Z1032,Z2489,(R (R (R Z5165 u45 45) u48 48) u84 84),Z1032⟩⟩,⟨⟨(R u65 Z34 65),Z1487,(R u119 Z2910 119),(R (R Z5717 u38 38) u45 45)⟩,⟨(R u71 Z365 71),Z1813,Z3589,Z6811⟩,⟨(R u71 Z733 71),Z2080,(R Z4438 u45 45),(R Z7590 u28 28)⟩,⟨Z1129,(R u121 Z2550 121),(R Z5444 u42 42),Z1129⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u127 Z1598 127),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5762 u42 42) u45 45)⟩,⟨Z436,Z1860,Z3783,(R Z6867 u52 52)⟩,⟨(R Z808 u78 78),(R (R Z2186 u108 108) u122 122),(R (R Z4560 u42 42) u45 45),Z7798⟩,⟨Z1200,(R u119 Z2645 119),(R Z5484 u45 45),Z1200⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u65 Z1698 65),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z5792 u45 45)⟩,⟨(R u76 Z525 76),(R u118 Z1956 118),Z3862,Z7153⟩,⟨(R u90 Z908 90),Z2334,(R Z4662 u48 48),(R u90 Z908 90)⟩,⟨(R u121 Z1274 121),(R Z2718 u84 84),Z5594,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u90 (R u76 Z1423 76) 90),(R u119 Z2857 119),(R Z5668 u42 42)⟩,⟨(R u71 Z332 71),Z1761,Z3388,Z6756⟩,⟨(R Z647 u78 78),Z2061,(R Z4326 u38 38),(R Z7297 u28 28)⟩,⟨Z1074,(R (R Z2505 u108 108) u128 128),(R Z5250 u45 45),Z1074⟩⟩,⟨⟨(R u65 Z62 65),(R (R Z1497 u94 94) u125 125),(R u118 Z2917 118),(R (R Z5727 u38 38) u45 45)⟩,⟨(R u71 Z369 71),Z1819,Z3614,Z6832⟩,⟨(R u71 Z742 71),(R u121 Z2115 121),Z4462,(R (R Z7650 u28 28) u52 52)⟩,⟨(R u71 Z1161 71),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z5456 u38 38) u45 45),(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1638,(R u57 Z3022 57),(R (R Z5768 u42 42) u48 48)⟩,⟨(R u76 Z470 76),(R Z1868 u108 108),Z3806,(R Z6891 u28 28)⟩,⟨(R u65 Z845 65),(R u44 Z2196 44),(R Z4580 u42 42),Z7824⟩,⟨Z1223,(R u119 Z2657 119),(R Z5540 u38 38),Z1223⟩⟩,⟨⟨(R Z295 u78 78),(R u65 Z1704 65),(R u127 (R u119 Z3255 119) 127),Z5811⟩,⟨(R u76 Z574 76),(R u118 Z1969 118),Z3875,Z7199⟩,⟨Z938,(R (R Z2346 u110 110) u125 125),Z4716,Z938⟩,⟨(R u90 Z1322 90),(R u119 Z2758 119),(R Z5606 u38 38),(R u90 Z1322 90)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u90 Z1433 90),(R u127 (R u119 Z2865 119) 127),(R Z5681 u45 45)⟩,⟨(R u7 Z338 7),Z1787,Z3427,Z6774⟩,⟨(R u14 Z654 14),Z2070,(R Z4342 u48 48),(R (R Z7451 u28 28) u52 52)⟩,⟨Z1079,(R u57 Z2518 57),(R (R Z5269 u42 42) u45 45),Z1079⟩⟩,⟨⟨(R u65 Z66 65),(R u127 Z1583 127),(R u57 Z2941 57),(R (R Z5732 u38 38) u48 48)⟩,⟨(R u1 Z389 1),Z1825,Z3620,(R (R Z6846 u28 28) u52 52)⟩,⟨(R u71 Z751 71),(R u121 Z2123 121),Z4502,(R Z7734 u28 28)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R u118 Z2598 118),(R (R Z5466 u42 42) u48 48),(R u119 (R u71 Z1171 71) 119)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z1654 u94 94) u128 128),(R u121 Z3047 121),(R (R Z5772 u42 42) u48 48)⟩,⟨(R u90 (R u76 Z482 76) 90),Z1898,Z3829,(R Z6936 u28 28)⟩,⟨(R u65 Z853 65),Z2235,(R Z4594 u48 48),(R u65 Z853 65)⟩,⟨(R Z1231 u84 84),Z2695,(R Z5547 u42 42),(R Z1231 u84 84)⟩⟩,⟨⟨(R u71 Z318 71),Z1741,Z3326,(R (R Z5821 u45 45) u48 48)⟩,⟨(R u76 Z584 76),(R u7 Z1990 7),(R (R Z4150 u42 42) u84 84),(R Z7236 u52 52)⟩,⟨(R Z964 u84 84),Z2429,(R Z5111 u84 84),(R Z964 u84 84)⟩,⟨(R (R u90 Z1338 90) u122 122),(R u126 (R u118 Z2803 118) 126),(R Z5613 u42 42),(R (R u90 Z1338 90) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1469 u30 30) u61 61),(R u119 Z2874 119),(R (R Z5711 u38 38) u42 42)⟩,⟨(R u7 Z344 7),Z1796,Z3527,Z6798⟩,⟨(R u7 Z707 7),Z2076,Z4422,(R (R Z7529 u28 28) u52 52)⟩,⟨(R u118 Z1109 118),(R u121 Z2542 121),(R Z5277 u45 45),(R u118 Z1109 118)⟩⟩,⟨⟨(R u65 Z71 65),(R u127 Z1592 127),(R u121 Z2957 121),(R Z5755 u42 42)⟩,⟨(R u65 Z424 65),(R u44 Z1833 44),Z3651,(R Z6861 u52 52)⟩,⟨(R u76 Z801 76),Z2131,(R Z4540 u38 38),(R (R Z7752 u28 28) u52 52)⟩,⟨Z1182,Z2613,(R Z5474 u48 48),Z1182⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u65 Z1689 65),(R u127 (R u121 Z3057 121) 127),(R Z5786 u42 42)⟩,⟨(R Z515 u12 12),Z1914,Z3858,(R Z7072 u28 28)⟩,⟨Z877,(R Z2239 u108 108),(R Z4636 u45 45),Z877⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z2714 u84 84),Z5556,(R u121 (R u90 Z1265 90) 121)⟩⟩,⟨⟨(R u71 Z322 71),Z1752,Z3351,Z6723⟩,⟨(R (R u76 Z594 76) u108 108),(R u119 (R u71 Z2013 71) 119),(R Z4182 u84 84),(R Z7254 u28 28)⟩,⟨Z973,(R u127 Z2437 127),(R (R (R Z5141 u38 38) u48 48) u84 84),Z973⟩,⟨Z1358,(R u126 (R u118 Z2812 118) 126),(R (R Z5625 u45 45) u48 48),Z1358⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12971 ok12971)
