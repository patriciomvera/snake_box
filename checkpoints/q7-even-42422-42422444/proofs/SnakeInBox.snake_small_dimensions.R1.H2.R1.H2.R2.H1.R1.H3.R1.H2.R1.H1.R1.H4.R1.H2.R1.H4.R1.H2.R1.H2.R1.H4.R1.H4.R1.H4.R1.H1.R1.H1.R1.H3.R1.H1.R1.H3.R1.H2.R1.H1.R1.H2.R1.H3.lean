import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s30757 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123154362793995) (lf 972885283060613162) (lf 90117)) (node (lf 12013854883) (lf 1026932871938015256) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874311) (lf 8855392020763685584954) (lf 57729796874311) (lf 57729796874311)) (node (lf 130857656139978) (lf 828743704692031500) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 13490069641) (lf 900814488306286603) (lf 936856481612562500) (lf 13490069641)) (node (lf 24741897609229) (lf 8265060165114212745244) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 9372062992111659581512) (lf 6376005711) (lf 6376005711)) (node (lf 8523800631) (lf 1071975467966119948) (lf 8523800631) (lf 8523800631))) (node (node (lf 5436219409) (lf 1080966174210916410) (lf 5436219409) (lf 5436219409)) (node (lf 12148170901) (lf 981884786405228598) (lf 12148170901) (lf 12148170901)) (node (lf 1531287650685304852) (lf 7453115184498247565320) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3195163) (lf 6272631657866327261206) (lf 3195163) (lf 3195163))) (node (node (lf 85232590957989897410068490) (lf 1144039658134208523) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200551833759) (lf 1144042960293183594) (lf 140200551833759) (lf 140200551833759)) (node (lf 17114587355) (lf 828755799051681800) (lf 17114587355) (lf 17114587355)) (node (lf 3342673) (lf 972881983451938842) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1204359) (lf 109960223064088) (lf 891809490222497840) (lf 1204359)) (node (lf 15369281669) (lf 1144039658134208536) (lf 15369281669) (lf 15369281669)) (node (lf 119310502109321) (lf 1144024264971190336) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507192090831) (lf 7674521151578461880332) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 80999653353768227677749252) (lf 102266662117434) (lf 999913473465630800) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 9372062967922403770396) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 8855464092651374805076) (lf 16040714439) (lf 16040714439)) (node (lf 1720444884026638398) (lf 7453178241490100633620) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10403111059) (lf 125353654517824) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091735) (lf 112162266251328) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564253847) (lf 666607518621007880) (lf 14564253847) (lf 14564253847)) (node (lf 3162411) (lf 936849887629803542) (lf 3162411) (lf 3162411))) (node (node (lf 15944730714125) (lf 1080949679992307736) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 7527172402059630149686) (lf 13624729795) (lf 13624729795)) (node (lf 7181475939) (lf 8781442887394336833544) (lf 7181475939) (lf 7181475939)) (node (lf 3375461) (lf 8781650062872800903194) (lf 3375461) (lf 3375461)))) (node (node (node (lf 2483134469) (lf 131948911722507) (lf 118761215950928) (lf 2483134469)) (node (lf 11879637129) (lf 981883685282988060) (lf 11879637129) (lf 11879637129)) (node (lf 120410282221763) (lf 1080992560946430016) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856913489) (lf 7453223273088327909388) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 385035) (lf 128654941184106) (lf 385035) (lf 385035)) (node (lf 16040452267) (lf 8855256905078282829868) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353743) (lf 9150639028225121796196) (lf 132506252353743) (lf 132506252353743)) (node (lf 3482023) (lf 972874286467776532) (lf 3482023) (lf 3482023))) (node (node (lf 117108525670533) (lf 1008916277022687304) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576050203) (lf 1117002670831239240) (lf 34638576050203) (lf 34638576050203)) (node (lf 136903762026697) (lf 6051225685288554807304) (lf 136903762026697) (lf 136903762026697)) (node (lf 3391803) (lf 118757322981398) (lf 3391803) (lf 3391803))) (node (node (lf 6375596055) (lf 125356405981208) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311491) (lf 9150566945342316298294) (lf 125907840311491) (lf 125907840311491)) (node (lf 13134604255219358924836) (lf 855758702970912776) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3375473) (lf 118758262505508) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1105927) (lf 900805696441352220) (lf 8781560010671462629438) (lf 1105927)) (node (lf 58827831894059) (lf 9150422815860589019164) (lf 58827831894059) (lf 58827831894059)) (node (lf 1495239061920104516) (lf 8265123239698251857992) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 974947) (lf 855785093665898508) (lf 974947) (lf 974947))) (node (node (lf 1433735) (lf 1080963975187660854) (lf 1433735) (lf 1433735)) (node (lf 1080961229026328720) (lf 8855355984270085161004) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1728595) (lf 855780694075883568) (lf 1728595) (lf 1728595)) (node (lf 3211535) (lf 972886381095862292) (lf 3211535) (lf 3211535))) (node (node (lf 12282159251) (lf 1026940571136852058) (lf 12282159251) (lf 12282159251)) (node (lf 1482909) (lf 1026940573888315482) (lf 1482909) (lf 1482909)) (node (lf 120410617757850) (lf 7305649318299359805448) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260743) (lf 8191120065332397817882) (lf 3260743) (lf 3260743))) (node (node (lf 6510092313) (lf 1144016568389681176) (lf 6510092313) (lf 6510092313)) (node (lf 8412670172896167501956) (lf 1026922976333267002) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 62129454227529) (lf 8191264170624869285896) (lf 62129454227529) (lf 62129454227529)) (node (lf 3219847) (lf 8781541983078813581350) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 94560952975371) (lf 8781541985277836836906) (lf 155659)) (node (lf 8338730055520019054755) (lf 1026937269984591896) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120437257) (lf 8855464078357723643962) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071985919098699946) (lf 7453151215494289850380) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 221195) (lf 1008900883591462956) (lf 1071964470836527172) (lf 221195)) (node (lf 1351104630041640972) (lf 9150539909450900865052) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449731147) (lf 8412724216084984234060) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161204) (lf 7010438369321756573716) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 11879456905) (lf 1144016568389681163) (lf 11879456905) (lf 11879456905)) (node (lf 101716973625493) (lf 1080963978207559734) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307530389) (lf 8781280757807751200776) (lf 119311307530389) (lf 119311307530389)) (node (lf 3490077) (lf 6494019608349008805910) (lf 3490077) (lf 3490077))) (node (node (lf 120409073885339) (lf 1117021359777448042) (lf 120409073885339) (lf 120409073885339)) (node (lf 1144019321196232862) (lf 7379535399074901999670) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 17114587295) (lf 7453250292487068925960) (lf 17114587295) (lf 17114587295)) (node (lf 3473749) (lf 7674728324857902694426) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1335435) (lf 116557292929048) (lf 909831590682116158) (lf 1335435)) (node (lf 10846928735012479320070) (lf 810742501396021276) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 972888033719779464) (lf 1117009263874179136) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175194287) (lf 6272586616372495335436) (lf 16175194287) (lf 16175194287))) (node (node (lf 112709673787525) (lf 109963242962951) (lf 112709673787525) (lf 112709673787525)) (node (lf 3154468903) (lf 918833291573428268) (lf 3154468903) (lf 3154468903)) (node (lf 62127843434569) (lf 9150666041026793046100) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114579134) (lf 6493992585651732906004) (lf 17114579134) (lf 17114579134))) (node (node (lf 14161240211) (lf 131948912050187) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 125356405981248) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060287918230) (lf 6272568599774962565128) (lf 122060287918230) (lf 122060287918230)) (node (lf 3375405) (lf 7305766419586253045782) (lf 3375405) (lf 3375405))) (node (node (lf 10537361549) (lf 94562295316504) (lf 10537361549) (lf 10537361549)) (node (lf 1613893) (lf 8412616117599299239990) (lf 1613893) (lf 1613893)) (node (lf 15369789635) (lf 909828288926007304) (lf 15369789635) (lf 15369789635)) (node (lf 3506533) (lf 972870989006585892) (lf 3506533) (lf 3506533)))) (node (node (node (lf 4630814725) (lf 139647037456408) (lf 122060287705182) (lf 4630814725)) (node (lf 12416491657) (lf 1080962877085319196) (lf 12416491657) (lf 12416491657)) (node (lf 129207314800843) (lf 7822338331533634011208) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657386792662138960) (lf 828755799320117260) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 647199) (lf 136351522422791) (lf 647199) (lf 647199)) (node (lf 1450033) (lf 9371783753541599313964) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 9150666053121420951658) (lf 123709085556881) (lf 123709085556881)) (node (lf 3178761) (lf 101165002719252) (lf 3178761) (lf 3178761))) (node (node (lf 954848892909928580) (lf 1117002667811340360) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819325107) (lf 1026932877306921036) (lf 12819325107) (lf 12819325107)) (node (lf 52232909840411) (lf 828747002958528520) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522875) (lf 972867689800564762) (lf 3522875) (lf 3522875))) (node (node (lf 14966579355) (lf 139650057355288) (lf 14966579355) (lf 14966579355)) (node (lf 112713432342661) (lf 9371954895824997842998) (lf 112713432342661) (lf 112713432342661)) (node (lf 125909249589412) (lf 972885280778911752) (lf 125909249589412) (lf 125909249589412)) (node (lf 3359091) (lf 936849888703545382) (lf 3359091) (lf 3359091)))) (node (node (node (lf 581639) (lf 1008892087498440732) (lf 999917877283504190) (lf 581639)) (node (lf 90068884532267569981440010) (lf 1053928081825726492) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724082885) (lf 9150566955237920948296) (lf 114912724082885) (lf 114912724082885)) (node (lf 811059) (lf 118759604977676) (lf 811059) (lf 811059))) (node (node (lf 1695919) (lf 1144014369366392843) (lf 1695919) (lf 1695919)) (node (lf 12550840499) (lf 8855419034664868462636) (lf 12550840499) (lf 12550840499)) (node (lf 6107586627) (lf 107759992111172) (lf 6107586627) (lf 6107586627)) (node (lf 3326223) (lf 972888580119150612) (lf 3326223) (lf 3326223))) (node (node (lf 13745439023113) (lf 1117012563684425818) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356244535) (lf 1144034164200161370) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701855) (lf 738665112659066888) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162443) (lf 7453277323980437848090) (lf 3162443) (lf 3162443))) (node (node (lf 10625756967207314849808) (lf 131948912050200) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 1468216364308684806) (lf 7527172404258653405242) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1621357445551784008) (lf 936823496263729160) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3441021) (lf 972874287944171562) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 548883) (lf 12080734232) (lf 7305766433879904206896) (lf 548883)) (node (lf 1315106069256880132) (lf 1117012562409111576) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 114912455614661) (lf 9150666026733141884986) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129856929839) (lf 666609717644263436) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1269899) (lf 1053936880133685292) (lf 999917877820375110) (lf 1269899)) (node (lf 97318390292621) (lf 8634085118581622439964) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 8855491109851092566092) (lf 14027448523) (lf 14027448523)) (node (lf 16711876792) (lf 972859992816402452) (lf 16711876792) (lf 16711876792))) (node (node (lf 1204243) (lf 112155286831115) (lf 1204243) (lf 1204243)) (node (lf 34638307680295) (lf 900822192135667770) (lf 34638307680295) (lf 34638307680295)) (node (lf 118761551708308) (lf 828743704423596040) (lf 118761551708308) (lf 118761551708308)) (node (lf 3277089) (lf 7674611229068567592982) (lf 3277089) (lf 3277089))) (node (node (lf 6862900449933387776138) (lf 1144046255204073483) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926223028272) (lf 9150422830154240180278) (lf 175926223028272) (lf 175926223028272)) (node (lf 193520556818512) (lf 828759097586614280) (lf 193520556818512) (lf 193520556818512)) (node (lf 3440987) (lf 7674737332057157451802) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597603) (lf 123151744958475) (lf 891820490707484740) (lf 1597603)) (node (lf 1368227) (lf 9150359765465805717532) (lf 1368227) (lf 1368227)) (node (lf 58829979623499) (lf 1026943867054456896) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943823) (lf 7305604284502109274124) (lf 16040943823) (lf 16040943823))) (node (node (lf 6346382602072256233604) (lf 112162266767436) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 1026919682630516780) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192777) (lf 9150666044325327929434) (lf 62128917192777) (lf 62128917192777)) (node (lf 3227907) (lf 6494001592850987663380) (lf 3227907) (lf 3227907))) (node (node (lf 46731190509587) (lf 139647037456448) (lf 46731190509587) (lf 46731190509587)) (node (lf 855785096552431766) (lf 139650057355328) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 15101272277) (lf 7231799291609604079624) (lf 15101272277) (lf 15101272277)) (node (lf 3178801) (lf 7305793441184017317910) (lf 3178801) (lf 3178801))) (node (node (lf 253979) (lf 100067638165528) (lf 253979) (lf 253979)) (node (lf 55530505183301) (lf 9371846809433940754486) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859747) (lf 101164197412872) (lf 1859747) (lf 1859747)) (node (lf 3359083) (lf 972874287541518372) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221568645) (lf 98966515712007) (lf 7674728344649111994430) (lf 13221568645)) (node (lf 96768164659336) (lf 819740898383806492) (lf 96768164659336) (lf 96768164659336)) (node (lf 8634058124478226456714) (lf 8855355999663247949896) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132507191877809) (lf 972870987395973132) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1187975) (lf 139650057461886) (lf 1187975) (lf 1187975)) (node (lf 11215908654132681342992) (lf 1144008871808335916) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 132505178546321) (lf 666609718516678668) (lf 132505178546321) (lf 132505178546321)) (node (lf 3293449) (lf 855765300040679444) (lf 3293449) (lf 3293449))) (node (node (lf 1237015) (lf 1053954472319729740) (lf 1237015) (lf 1237015)) (node (lf 12550758555) (lf 981901279079645268) (lf 12550758555) (lf 12550758555)) (node (lf 1558295504352788506) (lf 7453178234893030866952) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3408193) (lf 6494019610548032061466) (lf 3408193) (lf 3408193))) (node (node (lf 2080612377) (lf 1026920777309929496) (lf 2080612377) (lf 2080612377)) (node (lf 117111747289221) (lf 8855491097756464660534) (lf 117111747289221) (lf 117111747289221)) (node (lf 15235342503) (lf 7453376393276635529224) (lf 15235342503) (lf 15235342503)) (node (lf 3375481) (lf 7305793449980110340134) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1630343) (lf 1080949681536499740) (lf 7674737355146901635140) (lf 1630343)) (node (lf 6862972516324592599178) (lf 7527172387765978988572) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114362968260804) (lf 8634103157169387765832) (lf 114362968260804) (lf 114362968260804)) (node (lf 1859763) (lf 855760901994168332) (lf 1859763) (lf 1859763))) (node (node (lf 139277) (lf 900822189115768890) (lf 139277) (lf 139277)) (node (lf 12282388643) (lf 9150638997438796218412) (lf 12282388643) (lf 12282388643)) (node (lf 14295916691) (lf 5682227753418909384712) (lf 14295916691) (lf 14295916691)) (node (lf 3277077) (lf 1071975468502990868) (lf 3277077) (lf 3277077))) (node (node (lf 32437673631771) (lf 1053965465221333003) (lf 32437673631771) (lf 32437673631771)) (node (lf 69823350956087) (lf 1117015864970772576) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862875) (lf 7231871349203642138632) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293515) (lf 8781442897289941483546) (lf 3293515) (lf 3293515))) (node (node (lf 2886000675) (lf 954873077803057176) (lf 2886000675) (lf 2886000675)) (node (lf 13893181639) (lf 8412616119798322495546) (lf 13893181639) (lf 13893181639)) (node (lf 1630363545429098570) (lf 999873891047030792) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3359103) (lf 936849888971980842) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1138821) (lf 102263641554968) (lf 7674728336952530599984) (lf 1138821)) (node (lf 12148121765) (lf 1117015860944044056) (lf 12148121765) (lf 12148121765)) (node (lf 114912455614601) (lf 1008916274136809536) (lf 114912455614601) (lf 114912455614601)) (node (lf 13503584177088541343790) (lf 6272568601973985820684) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 24740957921293) (lf 1144008871808172043) (lf 1071965570348154950) (lf 24740957921293)) (node (lf 11879686285) (lf 8855464061865049227292) (lf 11879686285) (lf 11879686285)) (node (lf 13893198023) (lf 8412724220483030745172) (lf 13893198023) (lf 13893198023)) (node (lf 69826438225983) (lf 6272586620770541846548) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10134659219) (lf 119852807749643) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578646) (lf 1053944579466543162) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14564352199) (lf 7453151213295266594824) (lf 14564352199) (lf 14564352199)) (node (lf 3227943) (lf 7674638250666331865110) (lf 3227943) (lf 3227943))) (node (node (lf 8043618172539877081226) (lf 900805692213133336) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13356277955) (lf 1026920777310011446) (lf 13356277955) (lf 13356277955)) (node (lf 15101313232) (lf 7453277314084833198088) (lf 15101313232) (lf 15101313232)) (node (lf 3342687) (lf 936833391868379162) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1409359877) (lf 125353654517784) (lf 118760544862278) (lf 1409359877)) (node (lf 11879637157) (lf 98966516006940) (lf 11879637157) (lf 11879637157)) (node (lf 99740291233317385788735498) (lf 1144037459110920256) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17114718415) (lf 8191048000041778364428) (lf 17114718415) (lf 17114718415))) (node (node (lf 7527046286980775231620) (lf 123157383012448) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819243183) (lf 819749694476828716) (lf 12819243183) (lf 12819243183)) (node (lf 101553901350691461298454544) (lf 9150639026026098540640) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3326211) (lf 7453250299084138692628) (lf 3326211) (lf 3326211))) (node (node (lf 99516339626131) (lf 954873077803057159) (lf 99516339626131) (lf 99516339626131)) (node (lf 16711622839) (lf 1008916279774150728) (lf 16711622839) (lf 16711622839)) (node (lf 16711950553) (lf 972859992011096072) (lf 16711950553) (lf 16711950553)) (node (lf 3408183) (lf 972886381230080022) (lf 3408183) (lf 3408183))) (node (node (lf 2080595991) (lf 112162266251288) (lf 2080595991) (lf 2080595991)) (node (lf 97926681079912863791333380) (lf 8412670160794827784246) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139018789) (lf 7453340364479616499720) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162479) (lf 7231979450987862016036) (lf 3162479) (lf 3162479)))) (node (node (node (lf 11074183301) (lf 837755296490422279) (lf 7674737351848366751806) (lf 11074183301)) (node (lf 1400875) (lf 9150404801462079504412) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 8412670170690432434248) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507124760752) (lf 7010555458514021908492) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1302667) (lf 900819990092513334) (lf 1302667) (lf 1302667)) (node (lf 16174686383) (lf 8412616112101741101100) (lf 16174686383) (lf 16174686383)) (node (lf 8855378520966094717072) (lf 999883787524096026) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3244301) (lf 972885281584218132) (lf 3244301) (lf 3244301))) (node (node (lf 10256524826167014998022) (lf 1026937272601968724) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1532085) (lf 1080980470881976404) (lf 1532085) (lf 1532085)) (node (lf 120410684874907) (lf 693629116385280008) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227973) (lf 7305676349792728727578) (lf 3227973) (lf 3227973))) (node (node (lf 6509797401) (lf 102258876825624) (lf 6509797401) (lf 6509797401)) (node (lf 7822338331541218279556) (lf 9372026953419035902006) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15168225446) (lf 891787499989942280) (lf 15168225446) (lf 15168225446)) (node (lf 3473785) (lf 7453376409769309945894) (lf 3473785) (lf 3473785)))) (node (node (node (lf 9740205138888510980100) (lf 98967590363180) (lf 7674755369545411149892) (lf 9740205138888510980100)) (node (lf 8633913991695749628042) (lf 8412616103305648078876) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114362968211596) (lf 8855491107652069310536) (lf 114362968211596) (lf 114362968211596)) (node (lf 958565) (lf 891789699013197836) (lf 958565) (lf 958565))) (node (node (lf 3288473609) (lf 1008908580441292858) (lf 3288473609) (lf 3288473609)) (node (lf 6863008549520194945170) (lf 100067638247478) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698569923) (lf 828739306377019400) (lf 14698569923) (lf 14698569923)) (node (lf 3277079) (lf 7010456384819777716246) (lf 3277079) (lf 3277079))) (node (node (lf 50031738707987) (lf 1117015862219309152) (lf 50031738707987) (lf 50031738707987)) (node (lf 140200551866551) (lf 1117018063994028132) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101321375) (lf 972868788104249352) (lf 15101321375) (lf 15101321375)) (node (lf 3490125) (lf 118759605092378) (lf 3490125) (lf 3490125))) (node (node (lf 11476967587) (lf 1080973869248479256) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 9371846811632964010042) (lf 1646665) (lf 1646665)) (node (lf 131407411962059) (lf 6051198665889813790732) (lf 131407411962059) (lf 131407411962059)) (node (lf 3473791) (lf 7453340383171314171946) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 155653) (lf 136348770959367) (lf 7674737340853250474026) (lf 155653)) (node (lf 15235080355) (lf 1080976068271767576) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453641) (lf 9150539925943575281722) (lf 44535120453641) (lf 44535120453641)) (node (lf 130857656139946) (lf 7010429357724455305228) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 900799099506311300) (lf 918828891043889196) (lf 118760409989188) (lf 900799099506311300)) (node (lf 26941055082509) (lf 8855355975473992138780) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 8855392030659290234956) (lf 7449747535) (lf 7449747535)) (node (lf 2039929) (lf 5682272796012252938260) (lf 2039929) (lf 2039929))) (node (node (lf 9731940489) (lf 1080966172666970123) (lf 9731940489) (lf 9731940489)) (node (lf 99517816152213) (lf 1008906384169500726) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308434414017740820) (lf 972854494452875272) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3244315) (lf 6493992586751244533782) (lf 3244315) (lf 3244315))) (node (node (lf 87421711769747) (lf 1080992562489983082) (lf 87421711769747) (lf 87421711769747)) (node (lf 860289795624386718) (lf 1117024661063794800) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14967070879) (lf 7010528434717234380808) (lf 14967070879) (lf 14967070879)) (node (lf 3375445) (lf 8191210137324945391642) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335431) (lf 109960491499544) (lf 118759067811888) (lf 1335431)) (node (lf 8412526040113556504708) (lf 1117021358502264856) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119311039013001) (lf 954875276826345536) (lf 119311039013001) (lf 119311039013001)) (node (lf 132507192090799) (lf 972859992279531532) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 81000833945388945089052676) (lf 12080701504) (lf 122060287049822) (lf 81000833945388945089052676)) (node (lf 3288719399) (lf 819754099771097132) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 9150611997831264501844) (lf 16040845519) (lf 16040845519)) (node (lf 140203773386943) (lf 7674539170375017906196) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013723795) (lf 128649974513675) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 116560312827968) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967005383) (lf 5682272789415183171592) (lf 14967005383) (lf 14967005383)) (node (lf 3195179) (lf 118759605059606) (lf 3195179) (lf 3195179))) (node (node (lf 1946329101) (lf 1116978477548142616) (lf 1946329101) (lf 1946329101)) (node (lf 14161633475) (lf 7822320307239519846454) (lf 14161633475) (lf 14161633475)) (node (lf 7181459523) (lf 855785093397463048) (lf 7181459523) (lf 7181459523)) (node (lf 3391845) (lf 7305658340891777351716) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630618117) (lf 131950724382744) (lf 999913478834339920) (lf 4630618117)) (node (lf 12416508041) (lf 1008905283047260188) (lf 12416508041) (lf 12416508041)) (node (lf 129206375243971) (lf 1117021358502264896) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856913457) (lf 972867688861040652) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 647179) (lf 131953475846151) (lf 647179) (lf 647179)) (node (lf 12819226791) (lf 9371765739143089799212) (lf 12819226791) (lf 12819226791)) (node (lf 123709085556937) (lf 9150666049822886068324) (lf 123709085556937) (lf 123709085556937)) (node (lf 3514795) (lf 855785094202769428) (lf 3514795) (lf 3514795))) (node (node (lf 117110136348821) (lf 1026930675263766600) (lf 117110136348821) (lf 117110136348821)) (node (lf 1414164371814629418) (lf 1144024268595511368) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 136904298930377) (lf 6125012661583527231496) (lf 136904298930377) (lf 136904298930377)) (node (lf 3440955) (lf 999881587628425238) (lf 3440955) (lf 3440955))) (node (node (lf 6375858207) (lf 128654940913688) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182403) (lf 8412724203990356328502) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369781444) (lf 7305793433487435923464) (lf 15369781444) (lf 15369781444)) (node (lf 3408241) (lf 7305676356389798494246) (lf 3408241) (lf 3408241)))) (node (node (node (lf 73735) (lf 900805696709787676) (lf 972891881472655422) (lf 73735)) (node (lf 58827831861283) (lf 9371783744745506291740) (lf 58827831861283) (lf 58827831861283)) (node (lf 1495239061920104460) (lf 8412697192288196706376) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 974931) (lf 891813890684928012) (lf 974931) (lf 974931))) (node (node (lf 1695879) (lf 1080963973643681803) (lf 1695879) (lf 1695879)) (node (lf 1466419) (lf 9150503889449974857772) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 114361558278224) (lf 6107603027) (lf 6107603027)) (node (lf 3244303) (lf 8191246162823429537812) (lf 3244303) (lf 3244303))) (node (node (lf 12282224791) (lf 1053962168901124186) (lf 12282224791) (lf 12282224791)) (node (lf 1417373) (lf 1053962171652587610) (lf 1417373) (lf 1417373)) (node (lf 999919527894007962) (lf 7453223270889304653832) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293511) (lf 765696606027989018) (lf 3293511) (lf 3293511))) (node (node (lf 6510092305) (lf 116553870213144) (lf 6510092305) (lf 6510092305)) (node (lf 12027628456416746422278) (lf 1053944574500143162) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500738633) (lf 909801898499457032) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375485) (lf 118758396723238) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 286731) (lf 94567328481304) (lf 118758665158698) (lf 286731)) (node (lf 1351717) (lf 1080980466318344216) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 9150611983537613340730) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 7674512144379207122956) (lf 1957999) (lf 1957999))) (node (node (lf 352267) (lf 1008900880973791243) (lf 909835983359918150) (lf 352267)) (node (lf 1351106279510409228) (lf 8855419025868775440412) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6375989319) (lf 9150593979034708475980) (lf 6375989319) (lf 6375989319)) (node (lf 206716307144808) (lf 7305586274501646270484) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 14026940553) (lf 1144016569262653498) (lf 14026940553) (lf 14026940553)) (node (lf 12148056213) (lf 1116992775226589238) (lf 12148056213) (lf 12148056213)) (node (lf 117112149942421) (lf 5534689829625983565832) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178785) (lf 7010528442413815775254) (lf 3178785) (lf 3178785))) (node (node (lf 120407194820755) (lf 1144042956669141003) (lf 120407194820755) (lf 120407194820755)) (node (lf 1144019320927797406) (lf 7822257256844736544822) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 9371954918371161129118) (lf 8191120055436793167880) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3490133) (lf 972885281986871322) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597579) (lf 119855827861528) (lf 936853188446388286) (lf 1597579)) (node (lf 1324083581831888902) (lf 774704902110019612) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 972891882211819656) (lf 1144030862041055296) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 140203907735759) (lf 6493947545257412608012) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 112710479126669) (lf 109963243479112) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243499) (lf 954862088592457772) (lf 4228243499) (lf 4228243499)) (node (lf 53331750395977) (lf 8855464095949909688410) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203706269886) (lf 7453223277486374420500) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 7748434236364146507923) (lf 131950724382784) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855785096552530086) (lf 128654940913728) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 118761350283414) (lf 6493929528659879837704) (lf 118761350283414) (lf 118761350283414)) (node (lf 3391789) (lf 7674701301061115166742) (lf 3391789) (lf 3391789))) (node (node (lf 10537312397) (lf 900814488306286616) (lf 10537312397) (lf 10537312397)) (node (lf 42336097181763) (lf 8633977046484216512566) (lf 42336097181763) (lf 42336097181763)) (node (lf 15369789603) (lf 936849886690279432) (lf 15369789603) (lf 15369789603)) (node (lf 3178857) (lf 765702103586127908) (lf 3178857) (lf 3178857)))) (node (node (node (lf 9463472261) (lf 139646432641035) (lf 14497022056) (lf 9463472261)) (node (lf 12416589961) (lf 1116991674104348700) (lf 12416589961) (lf 12416589961)) (node (lf 129207314768067) (lf 8043699260418551283784) (lf 129207314768067) (lf 129207314768067)) (node (lf 1657386792662138928) (lf 7010528436916257636364) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 647215) (lf 136351522422795) (lf 647215) (lf 647215)) (node (lf 62126769446957) (lf 1008900880973955116) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178579089) (lf 9372063010803357253738) (lf 132505178579089) (lf 132505178579089)) (node (lf 3211529) (lf 7231979442191768993812) (lf 3211529) (lf 3211529))) (node (node (lf 954862087519248530) (lf 1117002666804314123) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12819325099) (lf 1053954475071193164) (lf 12819325099) (lf 12819325099)) (node (lf 1558297154224275530) (lf 7010456377123196321800) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3309887) (lf 6272640667264605274138) (lf 3309887) (lf 3309887))) (node (node (lf 12819095703) (lf 837769590141796376) (lf 12819095703) (lf 12819095703)) (node (lf 125908377215173) (lf 8855464076158700388406) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369535652) (lf 8191237149027105013768) (lf 15369535652) (lf 15369535652)) (node (lf 3424627) (lf 118759605190694) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1122439) (lf 1008892087766876188) (lf 118760007335998) (lf 1122439)) (node (lf 129205167038635) (lf 1080949679992602652) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724082829) (lf 8412724213885960978504) (lf 114912724082829) (lf 114912724082829)) (node (lf 679987) (lf 7231979437793722482700) (lf 679987) (lf 679987))) (node (node (lf 7600842271574581133446) (lf 1144014370239397942) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12148170915) (lf 9150593961442522431532) (lf 12148170915) (lf 12148170915)) (node (lf 1745107) (lf 108859503738950) (lf 1745107) (lf 1745107)) (node (lf 3178773) (lf 909808495569223700) (lf 3178773) (lf 3178773))) (node (node (lf 1677910025) (lf 1026943869403299936) (lf 1677910025) (lf 1677910025)) (node (lf 35738356244511) (lf 1026943872423198816) (lf 35738356244511) (lf 35738356244511)) (node (lf 12913153249393756454942) (lf 8781388844198808289288) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195211) (lf 7674638252865355120666) (lf 3195211) (lf 3195211))) (node (node (lf 1335331) (lf 136347495432216) (lf 1335331) (lf 1335331)) (node (lf 1468216364241534982) (lf 7822320309438543102010) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 1621361844068098120) (lf 999917873659625480) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3473789) (lf 792726999885283370) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 548899) (lf 100064618266648) (lf 7453340386469849055280) (lf 548899)) (node (lf 12148056227) (lf 1026943867054456856) (lf 12148056227) (lf 12148056227)) (node (lf 119310502125765) (lf 9372062984415078187066) (lf 119310502125765) (lf 119310502125765)) (node (lf 13503584177088541573166) (lf 8781316788803793485836) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 1400971) (lf 1080958477629521964) (lf 118760544206918) (lf 1400971)) (node (lf 11611234469) (lf 8855446047466539712540) (lf 11611234469) (lf 11611234469)) (node (lf 14027448519) (lf 9150639015030982262860) (lf 14027448519) (lf 14027448519)) (node (lf 16711876792) (lf 8191029990041315360788) (lf 16711876792) (lf 16711876792))) (node (node (lf 1543675923) (lf 112159514787904) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 954865387664212026) (lf 34638307581975) (lf 34638307581975)) (node (lf 117112082825364) (lf 7010429355525432049672) (lf 117112082825364) (lf 117112082825364)) (node (lf 3195173) (lf 765694407004733462) (lf 3195173) (lf 3195173))) (node (node (lf 8043492070650799079562) (lf 1144050654123114616) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4765294659) (lf 9371783759039157452854) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179345) (lf 7010555456314998652936) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490139) (lf 972886381498515482) (lf 3490139) (lf 3490139)))) (node (node (node (lf 7158066364012550996100) (lf 123154631229464) (lf 936856486981271620) (lf 7158066364012550996100)) (node (lf 12282355879) (lf 9371720694350722990108) (lf 12282355879) (lf 12282355879)) (node (lf 99739700883462732043010058) (lf 1053965465221333056) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943791) (lf 7453178237092054122508) (lf 16040943791) (lf 16040943791))) (node (node (lf 7526974222789667537028) (lf 116560313245780) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449600047) (lf 1053941280394788908) (lf 7449600047) (lf 7449600047)) (node (lf 53331750363153) (lf 9372063002007264231514) (lf 53331750363153) (lf 53331750363153)) (node (lf 3252619) (lf 972868788909555732) (lf 3252619) (lf 3252619))) (node (node (lf 46731190542357) (lf 139646432968715) (lf 46731190542357) (lf 46731190542357)) (node (lf 855784546461073558) (lf 918844287226576968) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564368585) (lf 7305586267904576503816) (lf 14564368585) (lf 14564368585)) (node (lf 3211569) (lf 972885281718435862) (lf 3211569) (lf 3211569))) (node (node (lf 253975) (lf 102266661453848) (lf 253975) (lf 253975)) (node (lf 55531042054213) (lf 8855355989767643299894) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772442819) (lf 1071957875511640072) (lf 15772442819) (lf 15772442819)) (node (lf 3391851) (lf 792723701350400036) (lf 3391851) (lf 3391851)))) (node (node (node (lf 10000375941) (lf 98966516588572) (lf 972885284402790462) (lf 10000375941)) (node (lf 101166211170440) (lf 7379517370382741323804) (lf 101166211170440) (lf 101166211170440)) (node (lf 8634058123378647646346) (lf 9150503904843137646664) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175186128) (lf 8191120057635816423436) (lf 16175186128) (lf 16175186128))) (node (node (lf 1302673) (lf 837769590141796363) (lf 1302673) (lf 1302673)) (node (lf 11216124826914795126800) (lf 7527172396562072010796) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132506252353681) (lf 765696606900404250) (lf 132506252353681) (lf 132506252353681)) (node (lf 3326217) (lf 7305793440084505690132) (lf 3326217) (lf 3326217))) (node (node (lf 30238247673875) (lf 1080976070084001868) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015911276699) (lf 1008922876843917396) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066955) (lf 7674539163777948139528) (lf 122610245066955) (lf 122610245066955)) (node (lf 3440961) (lf 828755800259641370) (lf 3440961) (lf 3440961))) (node (node (lf 4362330141) (lf 1080963973643681816) (lf 4362330141) (lf 4362330141)) (node (lf 125907840311429) (lf 9150639002936354357302) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040648871) (lf 7674737322161552801800) (lf 16040648871) (lf 16040648871)) (node (lf 3408249) (lf 7674728331454972461094) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1122313) (lf 1080949681804935196) (lf 972886384317087812) (lf 1122313)) (node (lf 8633859947400709554314) (lf 7822320292945868685340) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 936861435992506508) (lf 8855464086054305038408) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1728691) (lf 7674728317161321299980) (lf 1728691) (lf 1728691))) (node (node (lf 3288473613) (lf 900822189384204346) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 9150666019036560490540) (lf 12282388627) (lf 12282388627)) (node (lf 1794259) (lf 6051162634893771505672) (lf 1794259) (lf 1794259)) (node (lf 3162391) (lf 999880488116797460) (lf 3162391) (lf 3162391))) (node (node (lf 32437539397651) (lf 1080987064931844192) (lf 32437539397651) (lf 32437539397651)) (node (lf 69823350956063) (lf 1144037462735044704) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025195679) (lf 7305658325498614562824) (lf 123710025195679) (lf 123710025195679)) (node (lf 3342667) (lf 891813891624452122) (lf 3342667) (lf 3342667))) (node (node (lf 3422871587) (lf 981894675969933336) (lf 3422871587) (lf 3422871587)) (node (lf 1646791) (lf 8633977048683239768122) (lf 1646791) (lf 1646791)) (node (lf 1630363545429098538) (lf 1071931485487693832) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3383707) (lf 118759605223466) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 102263909990424) (lf 972885283463266352) (lf 1204357)) (node (lf 15369347237) (lf 1144037459110920216) (lf 15369347237) (lf 15369347237)) (node (lf 119310502125705) (lf 1026930672914726976) (lf 119310502125705) (lf 119310502125705)) (node (lf 13503584176538449985582) (lf 6493929530858903093260) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 42333143965709) (lf 100067638165515) (lf 936859780147445834) (lf 42333143965709)) (node (lf 11611185293) (lf 9150611967044938924060) (lf 11611185293) (lf 11611185293)) (node (lf 14966972619) (lf 8855446078252865290324) (lf 14966972619) (lf 14966972619)) (node (lf 1720444884563640414) (lf 7010456383720266088468) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10403094675) (lf 119856096297024) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730988573316399126) (lf 1116994974249844794) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564352151) (lf 7674512142180183867400) (lf 14564352151) (lf 14564352151)) (node (lf 3260711) (lf 855785094336987158) (lf 3260711) (lf 3260711))) (node (node (lf 1286173) (lf 954848888546885656) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 1080963973643763766) (lf 13624713411) (lf 13624713411)) (node (lf 123709958062288) (lf 972874285662470152) (lf 123709958062288) (lf 123709958062288)) (node (lf 3408225) (lf 8781587012478017601562) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483101701) (lf 128649974185995) (lf 108864000032838) (lf 2483101701)) (node (lf 12416508069) (lf 900818891990171676) (lf 12416508069) (lf 12416508069)) (node (lf 113813212455107) (lf 1080989262411497536) (lf 113813212455107) (lf 113813212455107)) (node (lf 17114718383) (lf 693631315408535564) (lf 17114718383) (lf 17114718383))) (node (node (lf 253969) (lf 123157383045216) (lf 253969) (lf 253969)) (node (lf 16040468655) (lf 7379517379178834346028) (lf 16040468655) (lf 16040468655)) (node (lf 123709085573325) (lf 9150666047623862812768) (lf 123709085573325) (lf 123709085573325)) (node (lf 3350935) (lf 7674611227969055965204) (lf 3350935) (lf 3350935))) (node (node (lf 117108525670547) (lf 954873077803057163) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711622837) (lf 1026930678283665480) (lf 16711622837) (lf 16711622837)) (node (lf 16711885001) (lf 8191029983444245594120) (lf 16711885001) (lf 16711885001)) (node (lf 3424567) (lf 8191246163922941165590) (lf 3424567) (lf 3424567))) (node (node (lf 4228112411) (lf 116560312827928) (lf 4228112411) (lf 4228112411)) (node (lf 112713432342723) (lf 8855392018564662329398) (lf 112713432342723) (lf 112713432342723)) (node (lf 13134604255219359170628) (lf 7674701293364533772296) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3285391) (lf 8781505953182282924068) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 837755301926486044) (lf 972886383914434622) (lf 13221666949)) (node (lf 32438747504683) (lf 9371765730346996776988) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535388921869) (lf 8634031099575349706824) (lf 44535388921869) (lf 44535388921869)) (node (lf 16174940336) (lf 972874285930905612) (lf 16174940336) (lf 16174940336))) (node (node (lf 1433739) (lf 1008906378532012043) (lf 1433739) (lf 1433739)) (node (lf 16174686381) (lf 8855337969871575646252) (lf 16174686381) (lf 16174686381)) (node (lf 8855446076609906966672) (lf 792727000757698602) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3260685) (lf 882786897804951572) (lf 3260685) (lf 3260685))) (node (node (lf 10256632915856673923078) (lf 1053958870366240852) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1532077) (lf 1117009267901005908) (lf 1532077) (lf 1532077)) (node (lf 122060489244874) (lf 6272631650169745866760) (lf 122060489244874) (lf 122060489244874)) (node (lf 3162439) (lf 7453250302382673575962) (lf 3162439) (lf 3162439))) (node (node (lf 4362313745) (lf 1026922976333217816) (lf 4362313745) (lf 4362313745)) (node (lf 8412634141899923931268) (lf 9372062982216054931510) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15973531814) (lf 8781541966586139164680) (lf 15973531814) (lf 15973531814)) (node (lf 3506553) (lf 7674737338654227218470) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9740205143287027277830) (lf 837764092583575563) (lf 909834883848290372) (lf 9740205143287027277830)) (node (lf 1417261) (lf 8855337961075482624028) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 9150639012831959007304) (lf 1695823) (lf 1695823)) (node (lf 958549) (lf 972888579582279692) (lf 958549) (lf 958549))) (node (node (lf 5435957257) (lf 1026922976333217803) (lf 5435957257) (lf 5435957257)) (node (lf 12416622771) (lf 900819993112412214) (lf 12416622771) (lf 12416622771)) (node (lf 14698569875) (lf 7010393326728413020168) (lf 14698569875) (lf 14698569875)) (node (lf 3293463) (lf 7305604289999667413014) (lf 3293463) (lf 3293463))) (node (node (lf 85231410240267290920763402) (lf 1144037459715145824) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200551866543) (lf 1144039661758300260) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202833862863) (lf 8191102041038283653128) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178833) (lf 7231979445490303877146) (lf 3178833) (lf 3178833))) (node (node (lf 12013838499) (lf 1117002666804314136) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 8855355991966666555450) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411962027) (lf 6124985642184786214924) (lf 131407411962027) (lf 131407411962027)) (node (lf 3506559) (lf 7674701312056231444522) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 286725) (lf 85770966892568) (lf 972886382572257322) (lf 286725)) (node (lf 12013887651) (lf 1117004865827602456) (lf 12013887651) (lf 12013887651)) (node (lf 57729259986953) (lf 9371900854828492554298) (lf 57729259986953) (lf 57729259986953)) (node (lf 130857655943338) (lf 7231790286609372577804) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1138699) (lf 918828891312324652) (lf 1071975471724216388) (lf 1138699)) (node (lf 1351106279510458404) (lf 9150503880653881835548) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5302214727) (lf 9150539935839179931724) (lf 5302214727) (lf 5302214727)) (node (lf 1693419988264583272) (lf 6272568606372032331796) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 11879456909) (lf 1080966174479351866) (lf 11879456909) (lf 11879456909)) (node (lf 12416622757) (lf 1026920782679015478) (lf 12416622757) (lf 12416622757)) (node (lf 1531287650685190164) (lf 8190984947447971807240) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3277083) (lf 7305649325995941199894) (lf 3277083) (lf 3277083))) (node (node (lf 120407194837147) (lf 1080992560946429963) (lf 120407194837147) (lf 120407194837147)) (node (lf 1144019321196298414) (lf 1144046258828066928) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 140202699612319) (lf 7231889363602151653384) (lf 140202699612319) (lf 140202699612319)) (node (lf 3391829) (lf 8781505947684724785178) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597575) (lf 112159246352408) (lf 882809992917844030) (lf 1597575)) (node (lf 1368103) (lf 1117024657037197336) (lf 1368103) (lf 1368103)) (node (lf 972891882211819716) (lf 1026932871938015296) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 17114734831) (lf 675616916899020812) (lf 17114734831) (lf 17114734831))) (node (node (lf 81000834017446539126980612) (lf 12080119819) (lf 130856380121192) (lf 81000834017446539126980612)) (node (lf 4228259887) (lf 98967589748780) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 8855491114249139077204) (lf 1712209) (lf 1712209)) (node (lf 17114710238) (lf 972862191839690772) (lf 17114710238) (lf 17114710238))) (node (node (lf 14161207443) (lf 128652189450304) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841255) (lf 119858847760448) (lf 105015642841255) (lf 105015642841255)) (node (lf 14966907031) (lf 6051207670890045292552) (lf 14966907031) (lf 14966907031)) (node (lf 3260715) (lf 999900282413105174) (lf 3260715) (lf 3260715))) (node (node (lf 1279038238836817932) (lf 1144000075715018776) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15235375299) (lf 8043681236124437119030) (lf 15235375299) (lf 15235375299)) (node (lf 1876195) (lf 882806691161735176) (lf 1876195) (lf 1876195)) (node (lf 3424613) (lf 7010528450110397169700) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483200005) (lf 136348502523928) (lf 114361558171728) (lf 2483200005)) (node (lf 12416589989) (lf 1026919681556774940) (lf 12416589989) (lf 12416589989)) (node (lf 129207314784459) (lf 1117024657037197376) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856716849) (lf 738667311682322444) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 385031) (lf 131953475846155) (lf 385031) (lf 385031)) (node (lf 16040452263) (lf 837764092986343468) (lf 16040452263) (lf 16040452263)) (node (lf 132505178579145) (lf 9372026978707803340900) (lf 132505178579145) (lf 132505178579145)) (node (lf 3547567) (lf 891813891221798932) (lf 3547567) (lf 3547567))) (node (node (lf 117110136283269) (lf 1026930675532202056) (lf 117110136283269) (lf 117110136283269)) (node (lf 1414164371814629402) (lf 954875283268862028) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1117015867454554312) (lf 6272586614173472079880) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3473723) (lf 6272631660065350516762) (lf 3473723) (lf 3473723))) (node (node (lf 10671579287) (lf 131953475846168) (lf 10671579287) (lf 10671579287)) (node (lf 117111747322053) (lf 8855446061760190873654) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369781412) (lf 7453367386077380771848) (lf 15369781412) (lf 15369781412)) (node (lf 3457393) (lf 855785095410728998) (lf 3457393) (lf 3457393)))) (node (node (node (lf 188423) (lf 918820095219302428) (lf 8191291221909447508030) (lf 188423)) (node (lf 90067113590792198824411146) (lf 900805692213428252) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495237412451287052) (lf 8634058121173113978952) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974899) (lf 909828289194442764) (lf 974899) (lf 974899))) (node (node (lf 1433759) (lf 1080963975456096310) (lf 1433759) (lf 1433759)) (node (lf 3959873587) (lf 8412670155297269645356) (lf 3959873587) (lf 3959873587)) (node (lf 5704933443) (lf 909831586185822270) (lf 5704933443) (lf 5704933443)) (node (lf 3260687) (lf 891794097059708948) (lf 3260687) (lf 3260687))) (node (node (lf 819742003734659206) (lf 1080983764853276683) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 102266662387868) (lf 1080983769416859738) (lf 102266662387868) (lf 102266662387868)) (node (lf 1826911) (lf 972867688592605192) (lf 1826911) (lf 1826911)) (node (lf 3342663) (lf 8781415875692177211418) (lf 3342663) (lf 3342663))) (node (node (lf 10625612833327407104016) (lf 125351036977176) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 12027628456416746422278) (lf 1080966172667019322) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66528037642313) (lf 972891877848776712) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391869) (lf 7010555475006696325162) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 548875) (lf 12079792135) (lf 855785096081817648) (lf 548875)) (node (lf 1315075282931302404) (lf 1117009263874179096) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 57729796874249) (lf 9371972912422530613306) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826572574827) (lf 972858892767887372) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 614411) (lf 1026915279751708683) (lf 972891882009526342) (lf 614411)) (node (lf 97318390292645) (lf 9150566931048665137180) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 8855464088253328293964) (lf 7449731143) (lf 7449731143)) (node (lf 2040024) (lf 7453160227091591118868) (lf 2040024) (lf 2040024))) (node (node (lf 14027202705) (lf 109960223064128) (lf 14027202705) (lf 14027202705)) (node (lf 828761849185206420) (lf 1144014372990861366) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 119311307415701) (lf 5682263782215928414216) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211553) (lf 7305676347593705472022) (lf 3211553) (lf 3211553))) (node (node (lf 120409073901723) (lf 1117024658043895920) (lf 120409073901723) (lf 120409073901723)) (node (lf 9371806279240076607646) (lf 8412553067204515938358) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1843297) (lf 765686710423339016) (lf 1843297) (lf 1843297)) (node (lf 3359067) (lf 882790196339834906) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335443) (lf 119856096296984) (lf 118760007991358) (lf 1335443)) (node (lf 1324087980348203014) (lf 7379472334386467536924) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 972891882211803272) (lf 1080983764853276736) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 140203907735727) (lf 7010456379322219577356) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 112711552868493) (lf 109963242962955) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468971) (lf 981883686356729900) (lf 7449468971) (lf 7449468971)) (node (lf 62127843418185) (lf 9150612001129799385178) (lf 62127843418185) (lf 62127843418185)) (node (lf 3187075) (lf 7674584206371291693076) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 136348502523968) (lf 1220629) (lf 1220629)) (node (lf 855785096552530070) (lf 131953475846208) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 122060287819926) (lf 828744803935240200) (lf 122060287819926) (lf 122060287819926)) (node (lf 3457325) (lf 8191210135125922136086) (lf 3457325) (lf 3457325))) (node (node (lf 86321998758028) (lf 1008900880973791256) (lf 86321998758028) (lf 86321998758028)) (node (lf 46734412128323) (lf 8855337975369133785142) (lf 46734412128323) (lf 46734412128323)) (node (lf 1925347) (lf 118759604944904) (lf 1925347) (lf 1925347)) (node (lf 3309929) (lf 7010555471708161441828) (lf 3309929) (lf 3309929)))) (node (node (node (lf 10000343173) (lf 139647305891864) (lf 7305793463174249873470) (lf 10000343173)) (node (lf 828759099600830600) (lf 1144013271868620828) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8043708269824413548682) (lf 8412634141893413404744) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1657386792661942320) (lf 7305676342096147333132) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 81605370723245044590002182) (lf 136351522578552) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62125695672337) (lf 1080958476085624876) (lf 62125695672337) (lf 62125695672337)) (node (lf 132506252353737) (lf 9372063014101892137072) (lf 132506252353737) (lf 132506252353737)) (node (lf 3227913) (lf 7674701299961603538964) (lf 3227913) (lf 3227913))) (node (node (lf 954862087049461892) (lf 1117002668079775816) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819325083) (lf 1080976072835465292) (lf 12819325083) (lf 12819325083)) (node (lf 1558297154224275482) (lf 7231817306008113594376) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3350935) (lf 7305658335394219212826) (lf 3350935) (lf 3350935))) (node (node (lf 14966579351) (lf 100059853537304) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853765) (lf 9150611981338590085174) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040878279) (lf 882780300735184904) (lf 16040878279) (lf 16040878279)) (node (lf 3506547) (lf 7231979452087373643814) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1237127) (lf 1026906486276390940) (lf 1071961172301643838) (lf 1237127)) (node (lf 102816082649251) (lf 1116978477548437532) (lf 102816082649251) (lf 102816082649251)) (node (lf 112713566560397) (lf 8855446071655795523656) (lf 112713566560397) (lf 112713566560397)) (node (lf 13651122103079349665842) (lf 7305766414088694906892) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1187857) (lf 102258876825611) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 8855464070661142249516) (lf 12148170899) (lf 12148170899)) (node (lf 14698586323) (lf 5460866824533992112136) (lf 14698586323) (lf 14698586323)) (node (lf 3195157) (lf 936830093333495828) (lf 3195157) (lf 3195157))) (node (node (lf 1677893641) (lf 1026943867054456843) (lf 1677893641) (lf 1677893641)) (node (lf 69823350956091) (lf 1053965470187470944) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913288357382577569822) (lf 828753600028393480) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244363) (lf 972874286870429722) (lf 3244363) (lf 3244363))) (node (node (lf 2617548835) (lf 139646432968728) (lf 2617548835) (lf 2617548835)) (node (lf 13490512067) (lf 8043681238323460374586) (lf 13490512067) (lf 13490512067)) (node (lf 1925227) (lf 118756383457288) (lf 1925227) (lf 1925227)) (node (lf 3506557) (lf 855785095679164458) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 77978150488493595035746308) (lf 100059182202891) (lf 855780693203468336) (lf 77978150488493595035746308)) (node (lf 15369281699) (lf 1053965465221333016) (lf 15369281699) (lf 15369281699)) (node (lf 110514274869385) (lf 954873077803057216) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503521126143666798638) (lf 5682272791614206427148) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1663115) (lf 1080958477897957420) (lf 1071975471858434118) (lf 1663115)) (node (lf 11611234445) (lf 9150593952646429409308) (lf 11611234445) (lf 11611234445)) (node (lf 14966989007) (lf 9150666036628746534988) (lf 14966989007) (lf 14966989007)) (node (lf 3113076) (lf 675621314945531924) (lf 3113076) (lf 3113076))) (node (node (lf 1812111379) (lf 116557292929088) (lf 1812111379) (lf 1812111379)) (node (lf 65425170161703) (lf 1008908583192756282) (lf 65425170161703) (lf 65425170161703)) (node (lf 118761551593620) (lf 7231790284410349322248) (lf 118761551593620) (lf 118761551593620)) (node (lf 3162407) (lf 7010555464011580047382) (lf 3162407) (lf 3162407))) (node (node (lf 8043618172539944263818) (lf 774704900767711256) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 5033730115) (lf 900819985864589366) (lf 5033730115) (lf 5033730115)) (node (lf 123709958062288) (lf 7231916385199915925512) (lf 123709958062288) (lf 123709958062288)) (node (lf 3277151) (lf 972888580521803802) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1089541) (lf 125353386082328) (lf 107764488405060) (lf 1089541)) (node (lf 1433767) (lf 819754098697355292) (lf 1433767) (lf 1433767)) (node (lf 99740291179273090748661770) (lf 1080987063388209216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203773485263) (lf 7674539165976971395084) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7527046280383705464964) (lf 116560313278548) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 1116991675178090540) (lf 11879702699) (lf 11879702699)) (node (lf 101553310987325458780586000) (lf 8855464099248444571744) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3260675) (lf 7010528441314304147476) (lf 3260675) (lf 3260675))) (node (node (lf 10182728842672787832836) (lf 139647305891904) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416639157) (lf 954873084245606472) (lf 12416639157) (lf 12416639157)) (node (lf 16711885013) (lf 7453160220494521352200) (lf 16711885013) (lf 16711885013)) (node (lf 3244337) (lf 882787997316579350) (lf 3244337) (lf 3244337))) (node (node (lf 516127) (lf 12080119832) (lf 516127) (lf 516127)) (node (lf 55531042086981) (lf 9150503894947532996662) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442787) (lf 7231979435594699227144) (lf 15772442787) (lf 15772442787)) (node (lf 3441003) (lf 855785095276511268) (lf 3441003) (lf 3441003)))) (node (node (node (lf 11074117765) (lf 98966515712011) (lf 882809987549134910) (lf 11074117765)) (node (lf 101166882275464) (lf 8412535038512355262492) (lf 101166882275464) (lf 101166882275464)) (node (lf 8634058124478159274122) (lf 8043735289215570313288) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175186096) (lf 765688909446594572) (lf 16175186096) (lf 16175186096))) (node (node (lf 1433745) (lf 100059853537291) (lf 1433745) (lf 1433745)) (node (lf 11216124835161333678096) (lf 7822320301741961707564) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8855446076609906966728) (lf 936833392740794394) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3178765) (lf 7453367392674450538516) (lf 3178765) (lf 3178765))) (node (node (lf 30238650343447) (lf 1117004867103031372) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015911211163) (lf 1026937275353432148) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 972862191034384392) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522881) (lf 7010528444612839030810) (lf 3522881) (lf 3522881))) (node (node (lf 4362330137) (lf 1116992771199516696) (lf 4362330137) (lf 4362330137)) (node (lf 125908377182341) (lf 9371999931821271629878) (lf 125908377182341) (lf 125908377182341)) (node (lf 15973761222) (lf 972886380290555912) (lf 15973761222) (lf 15973761222)) (node (lf 3424633) (lf 972885282792177702) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9739988966106397196292) (lf 1116978478823964700) (lf 891820485338775620) (lf 9739988966106397196292)) (node (lf 8633913991695816810634) (lf 8043681221830785957916) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114362968260748) (lf 9150611991234194735176) (lf 114362968260748) (lf 114362968260748)) (node (lf 15168323762) (lf 882782499758440460) (lf 15168323762) (lf 15168323762))) (node (node (lf 5435957261) (lf 918836587893719098) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 9372062976718496792620) (lf 12550824099) (lf 12550824099)) (node (lf 1728707) (lf 6272523563778688778248) (lf 1728707) (lf 1728707)) (node (lf 3211543) (lf 6272586621870053474326) (lf 3211543) (lf 3211543))) (node (node (lf 50031738724379) (lf 1080987063388209163) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216705591) (lf 1053967669210726500) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321423) (lf 7453232278088559411208) (lf 15101321423) (lf 15101321423)) (node (lf 3391821) (lf 909828290133966874) (lf 3391821) (lf 3391821))) (node (node (lf 6644097059) (lf 1008916274136809496) (lf 6644097059) (lf 6644097059)) (node (lf 1630403) (lf 8855337977568157040698) (lf 1630403) (lf 1630403)) (node (lf 1630363545428901930) (lf 5534689831825006821388) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3408255) (lf 7231979454286396899370) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335429) (lf 9060220952) (lf 882802290967740464) (lf 1335429)) (node (lf 12148056197) (lf 1080989262411497496) (lf 12148056197) (lf 12148056197)) (node (lf 119311039013061) (lf 1080973869248479296) (lf 119311039013061) (lf 119311039013061)) (node (lf 16175194347) (lf 828744804203675660) (lf 16175194347) (lf 16175194347))) (node (node (lf 42333143932933) (lf 100067638861878) (lf 118760812642378) (lf 42333143932933)) (node (lf 792728653582860428) (lf 9150638988642703196188) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714443) (lf 9150593983432754987092) (lf 16040714443) (lf 16040714443)) (node (lf 1720444884563640382) (lf 7231817312605183361044) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12013707411) (lf 123151745286155) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 1144016572014116922) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967054535) (lf 972858892499451912) (lf 14967054535) (lf 14967054535)) (node (lf 3309863) (lf 891813891356016662) (lf 3309863) (lf 3309863))) (node (node (lf 1946378261) (lf 1026906483658555416) (lf 1946378261) (lf 1946378261)) (node (lf 14161584323) (lf 1116992771199598646) (lf 14161584323) (lf 14161584323)) (node (lf 15101264080) (lf 8191147077034557440008) (lf 15101264080) (lf 15101264080)) (node (lf 3490145) (lf 118757591416858) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630585349) (lf 128652189450264) (lf 118760813297738) (lf 4630585349)) (node (lf 11208532105) (lf 918833290499686428) (lf 11208532105) (lf 11208532105)) (node (lf 120410416455883) (lf 1117018059967332416) (lf 120410416455883) (lf 120410416455883)) (node (lf 9372026984762365821102) (lf 8781343810401557757964) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 385041) (lf 125356406300772) (lf 385041) (lf 385041)) (node (lf 11745452199) (lf 7527091331768779194412) (lf 11745452199) (lf 11745452199)) (node (lf 132505178595533) (lf 9372063005305799114848) (lf 132505178595533) (lf 132505178595533)) (node (lf 3416479) (lf 972870987932844052) (lf 3416479) (lf 3416479))) (node (node (lf 117110136283283) (lf 954873081494143048) (lf 117110136283283) (lf 117110136283283)) (node (lf 136351858475188) (lf 1053952276047937608) (lf 136351858475188) (lf 136351858475188)) (node (lf 123709622493385) (lf 675614717875765256) (lf 123709622493385) (lf 123709622493385)) (node (lf 3522871) (lf 891795196571336726) (lf 3522871) (lf 3522871))) (node (node (lf 6375596059) (lf 119858847760408) (lf 6375596059) (lf 6375596059)) (node (lf 117111478853827) (lf 9371900852629469298742) (lf 117111478853827) (lf 117111478853827)) (node (lf 13134604255219359170596) (lf 972881982243979272) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3309935) (lf 7674728330355460833316) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221798021) (lf 85770967187484) (lf 891817186803892286) (lf 13221798021)) (node (lf 32438613270563) (lf 837755296893321244) (lf 32438613270563) (lf 32438613270563)) (node (lf 42336231399437) (lf 8855392028460266979400) (lf 42336231399437) (lf 42336231399437)) (node (lf 974965) (lf 792710507210866700) (lf 974965) (lf 974965))) (node (node (lf 1695883) (lf 1026920777309929483) (lf 1695883) (lf 1695883)) (node (lf 132503030833297) (lf 9150485875051465343020) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855446076609906933904) (lf 855777395541000234) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3293453) (lf 7453376399873705295892) (lf 3293453) (lf 3293453))) (node (node (lf 10256632915856606773254) (lf 1080980468130512980) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1532061) (lf 1144030865665278036) (lf 1532061) (lf 1532061)) (node (lf 122060489244826) (lf 6493992579054663139336) (lf 122060489244826) (lf 122060489244826)) (node (lf 3211591) (lf 7674611231267590848538) (lf 3211591) (lf 3211591))) (node (node (lf 6510092317) (lf 1053944574500093976) (lf 6510092317) (lf 6510092317)) (node (lf 8412670170696942895236) (lf 900822184887844922) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130857051930790) (lf 7674755336560062316552) (lf 130857051930790) (lf 130857051930790)) (node (lf 3539321) (lf 972886382303821862) (lf 3539321) (lf 3539321)))) (node (node (node (lf 9731907717) (lf 94562295316491) (lf 972891881875308612) (lf 9731907717)) (node (lf 26941055131685) (lf 9150485866255372320796) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 9150666034429723279432) (lf 5436465227) (lf 5436465227)) (node (lf 8523817079) (lf 909804097522712588) (lf 8523817079) (lf 8523817079))) (node (node (lf 401425) (lf 1026922978950807610) (lf 401425) (lf 401425)) (node (lf 101716973740181) (lf 918834391621926966) (lf 101716973740181) (lf 101716973740181)) (node (lf 46734814781461) (lf 7231754255613330292744) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326231) (lf 972862191973908502) (lf 3326231) (lf 3326231))) (node (node (lf 85232590831888008332066826) (lf 1144037459110920203) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200551866527) (lf 1080992565509881962) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202833862815) (lf 747672311913824264) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211601) (lf 7453340374375221149722) (lf 3211601) (lf 3211601))) (node (node (lf 15235063971) (lf 954875276826345496) (lf 15235063971) (lf 15235063971)) (node (lf 57729259987013) (lf 9150503897146556252218) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407411765419) (lf 6272559594774731063308) (lf 131407411765419) (lf 131407411765419)) (node (lf 3539327) (lf 855777394668585002) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 548869) (lf 85771235328024) (lf 891806191687614506) (lf 548869)) (node (lf 15235113123) (lf 1008922871206674456) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874309) (lf 9150593969139103825978) (lf 57729796874309) (lf 57729796874309)) (node (lf 129207784521898) (lf 7305577262904345001996) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 106507) (lf 981879286095626284) (lf 999906876395864132) (lf 106507)) (node (lf 1351106279510458380) (lf 8855392004271011168284) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6375989323) (lf 9371900864724097204300) (lf 6375989323) (lf 6375989323)) (node (lf 1693419988264583272) (lf 828744804740546580) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14026940557) (lf 1116994971498381370) (lf 14026940557) (lf 14026940557)) (node (lf 12416622741) (lf 1053942380443287606) (lf 12416622741) (lf 12416622741)) (node (lf 119311307530437) (lf 630578721601978376) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293467) (lf 7305658333195195957270) (lf 3293467) (lf 3293467))) (node (node (lf 120407060603027) (lf 1080992562758418538) (lf 120407060603027) (lf 120407060603027)) (node (lf 1144019321196298398) (lf 1144050656874578040) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 17114587343) (lf 7305676339897124077576) (lf 17114587343) (lf 17114587343)) (node (lf 3424597) (lf 7305793443383040573466) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1204363) (lf 112159514787864) (lf 891817192172601406) (lf 1204363)) (node (lf 30239724199971) (lf 1144050653250650136) (lf 30239724199971) (lf 30239724199971)) (node (lf 936859236700815496) (lf 1117004865827602496) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175194319) (lf 6125012663782550487052) (lf 16175194319) (lf 16175194319))) (node (node (lf 81000834017453136398098442) (lf 12080734272) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449485359) (lf 900818893063913516) (lf 7449485359) (lf 7449485359)) (node (lf 53331750412361) (lf 9150639019429028773972) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114710206) (lf 693635713455046676) (lf 17114710206) (lf 17114710206))) (node (node (lf 12013756563) (lf 131950455947328) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841239) (lf 123157382692928) (lf 105015642841239) (lf 105015642841239)) (node (lf 122060287918278) (lf 6124994647185017716744) (lf 122060287918278) (lf 122060287918278)) (node (lf 3309867) (lf 101165136936982) (lf 3309867) (lf 3309867))) (node (node (lf 10537361557) (lf 98967589584920) (lf 10537361557) (lf 10537361557)) (node (lf 8338874188302428700867) (lf 8265042165009354391606) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772459235) (lf 891813890416492552) (lf 15772459235) (lf 15772459235)) (node (lf 3457381) (lf 7453250307880231714852) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630683653) (lf 136348770959384) (lf 1071971072872398928) (lf 4630683653)) (node (lf 11879620745) (lf 1053941279321047068) (lf 11879620745) (lf 11879620745)) (node (lf 120410416439491) (lf 1144050653250650176) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129454063665) (lf 7305658327697637818380) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 385055) (lf 131953476067440) (lf 385055) (lf 385055)) (node (lf 16040583343) (lf 7379535393577343860780) (lf 16040583343) (lf 16040583343)) (node (lf 132506252353741) (lf 9372063007504822370404) (lf 132506252353741) (lf 132506252353741)) (node (lf 3383707) (lf 936849887495585812) (lf 3383707) (lf 3383707))) (node (node (lf 810733704834072708) (lf 1117002666804314119) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1414164371814563866) (lf 1008918478797406284) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1794139) (lf 6493947543058389352456) (lf 1794139) (lf 1794139)) (node (lf 3506491) (lf 7305649328194964455450) (lf 3506491) (lf 3506491))) (node (node (lf 12819095707) (lf 136351522422808) (lf 12819095707) (lf 12819095707)) (node (lf 125907840344261) (lf 9150593966940080570422) (lf 125907840344261) (lf 125907840344261)) (node (lf 125909249589412) (lf 7674728314962298044424) (lf 125909249589412) (lf 125909249589412)) (node (lf 3482023) (lf 909828290939273254) (lf 3482023) (lf 3482023)))) (node (node (node (lf 319495) (lf 981870490002604060) (lf 936853183077679166) (lf 319495)) (node (lf 90068884478223274941366282) (lf 1026906483658850332) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495239061920055308) (lf 8855419050058031251528) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 811091) (lf 936849886958714892) (lf 811091) (lf 811091))) (node (node (lf 1695903) (lf 1116992772475125814) (lf 1695903) (lf 1695903)) (node (lf 12282405043) (lf 9150539918246993887276) (lf 12282405043) (lf 12282405043)) (node (lf 5704933395) (lf 1071961172771455038) (lf 5704933395) (lf 5704933395)) (node (lf 3293455) (lf 7674755343157132083220) (lf 3293455) (lf 3293455))) (node (node (lf 1677910037) (lf 1080983766665396314) (lf 1677910037) (lf 1677910037)) (node (lf 1564735) (lf 1117012566435889242) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 8191093033839028895752) (lf 69825498701915) (lf 69825498701915)) (node (lf 3457353) (lf 7010555466210603302938) (lf 3457353) (lf 3457353))) (node (node (lf 10625756948515482959888) (lf 128649974513688) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 1468213065706651654) (lf 1116994970222854202) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 1621361844068098148) (lf 8191291192222633558024) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3416479) (lf 7453277332776530870314) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286739) (lf 12080701464) (lf 936849889374634032) (lf 286739)) (node (lf 10773348923200854310916) (lf 1080983764853276696) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12101532530700077006856) (lf 9150639005135377612858) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 62129856929871) (lf 8191020978444014092300) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1155211) (lf 1026915282369413164) (lf 936857581124190278) (lf 1155211)) (node (lf 11879686315) (lf 8412724189696705167388) (lf 11879686315) (lf 11879686315)) (node (lf 7449862223) (lf 9150611993433217990732) (lf 7449862223) (lf 7449862223)) (node (lf 2039992) (lf 7674521155976508391444) (lf 2039992) (lf 2039992))) (node (node (lf 936845489248239752) (lf 109960491499584) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1499191) (lf 102266661503034) (lf 1499191) (lf 1499191)) (node (lf 118761551708356) (lf 6493920521460625080328) (lf 118761551708356) (lf 118761551708356)) (node (lf 3244321) (lf 7453250300183650320406) (lf 3244321) (lf 3244321))) (node (node (lf 120409073868947) (lf 1117024658312331376) (lf 120409073868947) (lf 120409073868947)) (node (lf 4362592305) (lf 8855274924974350483510) (lf 4362592305) (lf 4362592305)) (node (lf 6510338129) (lf 8781415865796572561416) (lf 6510338129) (lf 6510338129)) (node (lf 3391835) (lf 7453376403172240179226) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597587) (lf 123154362794008) (lf 104465953521726) (lf 1597587)) (node (lf 10846928735012479320070) (lf 8264916049926136627228) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663051) (lf 1117012562409111616) (lf 1663051) (lf 1663051)) (node (lf 17114718443) (lf 7231817308207136849932) (lf 17114718443) (lf 17114718443))) (node (node (lf 112710479093893) (lf 109963243511880) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228243495) (lf 1008905284121002028) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192781) (lf 9150639022727563657306) (lf 62128917192781) (lf 62128917192781)) (node (lf 3195139) (lf 972867689397911572) (lf 3195139) (lf 3195139))) (node (node (lf 15944596496403) (lf 136348770959424) (lf 15944596496403) (lf 15944596496403)) (node (lf 828762948696850582) (lf 136351522422848) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 122059885166742) (lf 7010438362724686807048) (lf 122059885166742) (lf 122059885166742)) (node (lf 3522861) (lf 855766399552307222) (lf 3522861) (lf 3522861))) (node (node (lf 1302559) (lf 1116987273641295896) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 9150485880549023481910) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859779) (lf 999900281473581064) (lf 1859779) (lf 1859779)) (node (lf 3342697) (lf 7453277329477995986980) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11074084997) (lf 774704907143184412) (lf 7453367415764194721854) (lf 11074084997)) (node (lf 101166882275492) (lf 6863008536317934354460) (lf 101166882275492) (lf 101166882275492)) (node (lf 8634004080183119200394) (lf 8633995070778330677320) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1657386792259289136) (lf 7453250294686092181516) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1187979) (lf 139650057355275) (lf 1187979) (lf 1187979)) (node (lf 62126769446929) (lf 1116987273641459756) (lf 62126769446929) (lf 62126769446929)) (node (lf 123709085524113) (lf 74774643277832) (lf 123709085524113) (lf 123709085524113)) (node (lf 3260681) (lf 972881983049285652) (lf 3260681) (lf 3260681))) (node (node (lf 954862087519248516) (lf 1144024265575612488) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12550824091) (lf 1117004869854494796) (lf 12550824091) (lf 12550824091)) (node (lf 1558297154224209946) (lf 7305604282303086018568) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3375425) (lf 972868789312208922) (lf 3375425) (lf 3375425))) (node (node (lf 14966841503) (lf 900819985864507416) (lf 14966841503) (lf 14966841503)) (node (lf 125908377247941) (lf 9371972910223507357750) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040878247) (lf 8781532959386884407304) (lf 16040878247) (lf 16040878247)) (node (lf 3252619) (lf 855775195645329446) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1368199) (lf 1053928084040663068) (lf 7453376426261984362564) (lf 1368199)) (node (lf 129205167022243) (lf 1144000075715313692) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912724033677) (lf 9150593976835685220424) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859795) (lf 7453340366678639755276) (lf 1859795) (lf 1859795))) (node (node (lf 1140957193) (lf 102263910039610) (lf 1140957193) (lf 1140957193)) (node (lf 12550856883) (lf 9150611975841031946284) (lf 12550856883) (lf 12550856883)) (node (lf 14295916739) (lf 5534653800828964536328) (lf 14295916739) (lf 14295916739)) (node (lf 3227925) (lf 118757188763668) (lf 3227925) (lf 3227925))) (node (node (lf 1269787) (lf 1026943869671735392) (lf 1269787) (lf 1269787)) (node (lf 35738356211759) (lf 1080987067951743072) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101321435) (lf 7010510420318724866056) (lf 15101321435) (lf 15101321435)) (node (lf 3260747) (lf 8191147086930162090010) (lf 3260747) (lf 3260747))) (node (node (lf 2885984291) (lf 918844280247222296) (lf 2885984291) (lf 2885984291)) (node (lf 13490512067) (lf 8265042167208377647162) (lf 13490512067) (lf 13490512067)) (node (lf 61030076604459) (lf 1071975467697684488) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539325) (lf 909828291207708714) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1106053) (lf 100064886702104) (lf 8781505959779352690736) (lf 1106053)) (node (lf 125905692565667) (lf 1080987063388209176) (lf 125905692565667) (lf 125905692565667)) (node (lf 119311039013063) (lf 981894675969933376) (lf 119311039013063) (lf 119311039013063)) (node (lf 110621361578709332567638062) (lf 6051207673089068548108) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1155085) (lf 1116987274916986924) (lf 999907975907491910) (lf 1155085)) (node (lf 97318390243469) (lf 9371954881531346681884) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 8855419056655101018196) (lf 16040730831) (lf 16040730831)) (node (lf 2089087) (lf 6125012668180596998164) (lf 2089087) (lf 2089087))) (node (node (lf 1812127763) (lf 119855827861568) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578662) (lf 1026922981702271034) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967054547) (lf 7305577260705321746440) (lf 14967054547) (lf 14967054547)) (node (lf 3211559) (lf 7305703369191469744150) (lf 3211559) (lf 3211559))) (node (node (lf 8043618171440365453450) (lf 98966515712024) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5033746499) (lf 954863182198341686) (lf 5033746499) (lf 5033746499)) (node (lf 15101313240) (lf 7305703361494888349704) (lf 15101313240) (lf 15101313240)) (node (lf 3318163) (lf 8191291202118238208026) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 125351036649483) (lf 936857586492899398) (lf 872488965)) (node (lf 1499303) (lf 837768497206870044) (lf 1499303) (lf 1499303)) (node (lf 99740291233317385855918090) (lf 1117015860944044096) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 140203773485231) (lf 972862191302819852) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7527046286980976582794) (lf 119858848161882) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702695) (lf 6863008545114027376684) (lf 11879702695) (lf 11879702695)) (node (lf 101553901350691461298487312) (lf 9150612004428334268512) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3318163) (lf 7305676346494193844244) (lf 3318163) (lf 3318163))) (node (node (lf 10182981046450943836164) (lf 918844284475113544) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136901614297269) (lf 981894682009878600) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101272265) (lf 7674521149379438624776) (lf 15101272265) (lf 15101272265)) (node (lf 3309873) (lf 7674737329858134196246) (lf 3309873) (lf 3309873))) (node (node (lf 778271) (lf 109963242962968) (lf 778271) (lf 778271)) (node (lf 55530505150469) (lf 9371864823832450269238) (lf 55530505150469) (lf 55530505150469)) (node (lf 1876069) (lf 7305766411889671651336) (lf 1876069) (lf 1876069)) (node (lf 3457387) (lf 936849888569327652) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221601413) (lf 98966516621340) (lf 8781532989073698357310) (lf 13221601413)) (node (lf 101166882259080) (lf 8855256896282189807644) (lf 101166882259080) (lf 101166882259080)) (node (lf 1679437) (lf 8265096218100487585864) (lf 1679437) (lf 1679437)) (node (lf 132507124760752) (lf 8781415867995595816972) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1695889) (lf 100064886784054) (lf 1695889) (lf 1695889)) (node (lf 132503030849709) (lf 8265042159511796252716) (lf 132503030849709) (lf 132503030849709)) (node (lf 8265082710607389065360) (lf 118757591523354) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3195149) (lf 7674728321559367811092) (lf 3195149) (lf 3195149))) (node (node (lf 84022336846697872777953286) (lf 1008922873824018516) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 855786745484361882) (lf 1053958873117704276) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245001371) (lf 8191047997842755108872) (lf 122610245001371) (lf 122610245001371)) (node (lf 3547567) (lf 7231889373497756303386) (lf 3547567) (lf 3547567))) (node (node (lf 4362313753) (lf 1144014369366392856) (lf 4362313753) (lf 4362313753)) (node (lf 8412670172896167502018) (lf 9150666024534118629430) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15973761190) (lf 8191246156226359771144) (lf 15973761190) (lf 15973761190)) (node (lf 3449251) (lf 882796793409601574) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79791760533807327459983364) (lf 98967589584907) (lf 8781541999571487998020) (lf 79791760533807327459983364)) (node (lf 8633913990596238000266) (lf 8265042150715703230492) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 112713499443340) (lf 9371972920119112007752) (lf 112713499443340) (lf 112713499443340)) (node (lf 991349) (lf 7674737324360576057356) (lf 991349) (lf 991349))) (node (node (lf 139273) (lf 981886982677020730) (lf 139273) (lf 139273)) (node (lf 12550824083) (lf 837769598329110582) (lf 12550824083) (lf 12550824083)) (node (lf 1728659) (lf 6493884492663606050824) (lf 1728659) (lf 1728659)) (node (lf 3227927) (lf 828747003898052630) (lf 3227927) (lf 3227927))) (node (node (lf 50031738740763) (lf 1117015861950873696) (lf 50031738740763) (lf 50031738740763)) (node (lf 96111964126363120197550110) (lf 1080989266974998628) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 17114603743) (lf 7674593206973476683784) (lf 17114603743) (lf 17114603743)) (node (lf 3457357) (lf 936849887898239002) (lf 3457357) (lf 3457357))) (node (node (lf 11208532131) (lf 1026930672914726936) (lf 11208532131) (lf 11208532131)) (node (lf 1695943) (lf 9150485882748046737466) (lf 1695943) (lf 1695943)) (node (lf 1630361895557480490) (lf 5682263784414951669772) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3441023) (lf 7305766430581369323562) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1597573) (lf 4295163915) (lf 972886382974910512) (lf 1597573)) (node (lf 15369412773) (lf 1117018059967332376) (lf 15369412773) (lf 15369412773)) (node (lf 114912455598217) (lf 1117002666804314176) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203907735787) (lf 7305586270103599759372) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 42334217805837) (lf 102266661453835) (lf 118761215295568) (lf 42334217805837)) (node (lf 1433647) (lf 9150666010240467468316) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 8634103163766457532500) (lf 14966972615) (lf 14966972615)) (node (lf 1720444884563509310) (lf 7305604288900155785236) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14161191059) (lf 125353386082368) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 109963242963008) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967054487) (lf 8191020976244990836744) (lf 14967054487) (lf 14967054487)) (node (lf 3326247) (lf 909828289865531414) (lf 3326247) (lf 3326247))) (node (node (lf 1946378253) (lf 1053928081825431576) (lf 1946378253) (lf 1946378253)) (node (lf 15235326147) (lf 1144014369366474806) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 792708308187611144) (lf 1859683) (lf 1859683)) (node (lf 3514795) (lf 1071975468905644058) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409392645) (lf 131950455947288) (lf 111063023288394) (lf 1409392645)) (node (lf 12416589991) (lf 954862087518715932) (lf 12416589991) (lf 12416589991)) (node (lf 129206509478091) (lf 1144039658134208576) (lf 129206509478091) (lf 129206509478091)) (node (lf 1974385) (lf 7010501415318493364236) (lf 1974385) (lf 1974385))) (node (node (lf 647185) (lf 128654941151338) (lf 647185) (lf 647185)) (node (lf 12819226795) (lf 8412535047308448284716) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573321) (lf 8855491123045232099428) (lf 123709085573321) (lf 123709085573321)) (node (lf 3449251) (lf 7674638249566820237332) (lf 3449251) (lf 3449251))) (node (node (lf 99516339626117) (lf 1008916276754251848) (lf 99516339626117) (lf 99516339626117)) (node (lf 1531963) (lf 1080973873812209736) (lf 1531963) (lf 1531963)) (node (lf 136904298930389) (lf 8781325793804024987656) (lf 136904298930389) (lf 136904298930389)) (node (lf 3359035) (lf 936831192845123606) (lf 3359035) (lf 3359035))) (node (node (lf 4228112407) (lf 123157382692888) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289283) (lf 8855419040162426601526) (lf 117111747289283) (lf 117111747289283)) (node (lf 13134604253569890156580) (lf 8191210127429340741640) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3342703) (lf 972886382169604132) (lf 3342703) (lf 3342703)))) (node (node (node (lf 7231862348606289805445) (lf 85771235622940) (lf 909831585313407038) (lf 7231862348606289805445)) (node (lf 58827831877675) (lf 7379535384781250838556) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388872717) (lf 9150539933640156676168) (lf 44535388872717) (lf 44535388872717)) (node (lf 958563) (lf 8781442889593360089100) (lf 958563) (lf 958563))) (node (node (lf 1302663) (lf 1026920779927552054) (lf 1302663) (lf 1302663)) (node (lf 16174686353) (lf 8412634126500250615852) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609772716176) (lf 93466340950058) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3162383) (lf 7674737328758622568468) (lf 3162383) (lf 3162383))) (node (node (lf 10671546515) (lf 1117009265149542484) (lf 10671546515) (lf 10671546515)) (node (lf 1482925) (lf 1008926175378800730) (lf 1482925) (lf 1482925)) (node (lf 122060489179290) (lf 7010501413119470108680) (lf 122060489179290) (lf 122060489179290)) (node (lf 3227975) (lf 972870988335497242) (lf 3227975) (lf 3227975))) (node (node (lf 4362280977) (lf 1116994970222805016) (lf 4362280977) (lf 4362280977)) (node (lf 8412670172895966150788) (lf 954865381221597242) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642341) (lf 972888579313844232) (lf 66528037642341) (lf 66528037642341)) (node (lf 3187075) (lf 891803992664358950) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13490004101) (lf 94567328645164) (lf 8191291225207982391364) (lf 13490004101)) (node (lf 26941055131661) (lf 7822338307344378200092) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 9372026963314640552008) (lf 5436465223) (lf 5436465223)) (node (lf 8121147447) (lf 118756651892748) (lf 8121147447) (lf 8121147447))) (node (node (lf 663569) (lf 1053944576715079738) (lf 663569) (lf 663569)) (node (lf 12148170917) (lf 954863188640956470) (lf 12148170917) (lf 12148170917)) (node (lf 1531287650685304900) (lf 7305541231908302716936) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3162395) (lf 8191048005539336503318) (lf 3162395) (lf 3162395))) (node (node (lf 85232590957989897477251082) (lf 1117018061242564708) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 140200551833775) (lf 1117021362528911466) (lf 140200551833775) (lf 140200551833775)) (node (lf 14967070927) (lf 6494019600652427411464) (lf 14967070927) (lf 14967070927)) (node (lf 3244369) (lf 7674701303260138422298) (lf 3244369) (lf 3244369))) (node (node (lf 11476983971) (lf 1008918473160097816) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 8412670162993851039802) (lf 40136939708425) (lf 40136939708425)) (node (lf 129207851638955) (lf 6493920523659648335884) (lf 129207851638955) (lf 129207851638955)) (node (lf 9059893259) (lf 8781505956480817807402) (lf 9059893259) (lf 9059893259)))))))
set_option maxRecDepth 524288 in
private def p30757 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47be04380f30506010405051ed8226059c0ab51eb805e0f7a8f4c3f30a5545262009148a30b461413450c58126431220fc051083d08ae033822a8dcb01ac8f440cd8dca03328f4c5370105479e033831322b14796086849301d5478e086849501d52976527837114b9478616c80ea8de31eec37851df899a196a8eec3972291476e04586b2a3b31d6c36451d78e021d728eac5650a5d46ce1cb91b2a2b3456406651d38552448a8e8c10d2399473e3ae876b8fc21daa8e6c093056a03aa228c09508a11b7e03180cd0dbe1f7c3648079000a1c7216ec2dd01d5472e0cf8806a2ab19442ce475f881a24da371c0cd0dbe1b8c3ef87cf0d921d7c8aa8076a3930ca41c64455812a11528e3c06f056e03aa8e2c4c70cb547060dd80892381470e1898228a383045c8dfc3130d6546f607c848523610f9623e8063072e0f928ddc06307cb100c1f246e98dd203328dcc6990ad946de06686df0fbe1b2403c51b580c605ac0ac51b38bde10e28d8c40522db018c8b641e582d60792893c6df01991c76893822a8dbb028436e871ca35f01641848146a357018c8d551ad8d9a1cd203dc06300f546ae01d8074a35305ac07b82a30451469e031803d081601da8b0c38f05a944de2c784b88453018c8b087970e3a08a40078005226d458603186d10df645828acd159045946968ad8702a287005406691430d5d1c9e3cb8726a347072c19551a181d213723acc7cf0eb11d963a687648dc31b840665145868203348a2817aa33f0aec329519d8d9a1b628cdc11702ad09961a08264a3330ae41c45197811609923eac6770fa946561b68390a3271fd43a0c7e70e81079603180f7036607940ab915b0e1d1c963dd8724a2eb1c9c36ec7970db90a5e0478105052e45d235bc6b70f011a1e34387e58d2a1f4c3f387e4a3230fcc29746898cee138c34447d58cfa1a1a3c7c7e70f1d1e163eb87d48dcf1b9c066474f8fce1e1239fc3910e9e1cfa8c7c1c707194636172837506891fc63f987f121991bb637687e10d95462e24b80eaa313128c2c546bb82061aea8c3c06d03960c840b25185819a450c39147218fbe1c828c1c5930a551c663e78718a3031c3c366c7cf0d9945f6033917ca2ff05ac0f246b380ca1aca37bc7f30e7d1ace06686e30d661bdc0ae517d807201d236bc7e10dad448689082d2a2f7443c34f51798cee444a8bbc1fd0b7945d602a80b0a2cb022c03381f122ca099c38b91738fc21c8a8acd1590e3145c60339164a2d706c40cf80cd01461b7c3ef86d48e2b03cc14182d28d77023c02580b08d6f033435d86e88d5b1c5438e86ad0d6e1b243b1916aa2df1b8c066516d819a1b7c37186ad0d661b243af916ba2aa01e28b4c7cf0ebd459e38e87970ec545960f8822aa2c70e5c1f5516180ea000c0ab515f8fc21cca8aec095092203aa8abd1570199456e3e786f6a2b31f3c37151578dca438c0ab47378d6e1cda8aac00707c9454e3ef86f2a27b019489e515180ca00ec07b816b223f01d4066911f0d91453e3dd8704882310441ed514d8372055a8a5c7df0e291c063f087008eb71f7c3ad5149819a1b8c359875f07c5451e06691458e02450e3f086e0a2831c143dd876ea27f03f40f280cd223e1c2a0cac091032944f608b913b819a1b8c35986f702b144e608c81648df31be43dd871aa26f055c03a91358de61f7c364513383ca04d438691318fc21bb2892c0932249437e04a90dea25f1adc38e512d8b4244ae2f886c78d8e1ec2894c7f50f671f9c3d951278e3a033435b86e6a24b0afc13a419981220662891c1f1045106660908198a2430334398911f8fbe1b7a88ec50d02991f1632586c18d821f1288dd10f0d3944662528470a17302440cc43878cfa42e21c2c38701ca0e1239ec6250d4d1b161e2850e84071b1439e42018402080c33a510da21a164288bc4b10b211b0e2a0868c8d1314043c586890d861f6a88ac3450cd61532889d10f219943de0558478a19b19f434f46bd8d7a1f948664753a1ee1cfa35fc7d50d7e1d4c1c8511185920e42887c7f10d8f1b1c3f1c7e30d294436882879aa21707ec019474f8d8e1d3a884c6810d3d1e1e3c386bf0fd31fa434a51078b221e143f3879aa20b1af43f28694a207129432951018cee1a223e5c7cb0cd943fe3eb8786a1fb04a487dc1270ce943e63c9879f0e8d1e363f9878ca1ef1fcc3e850f5840e0b0413950f3857e09c226fc2bd04e5135626a80d709bd43c600d802f07b10a4e0fc829304e143be292852302550c0e181811d028d43561d090d4a1db025424c83a108a943ae6f284011ba943a616990e78e2a1f7c39850e58ec2438e3dd86f8a1c3037407180328b8319e42e081fd8d2a1e943eb87e883f707ec0fe8674a1bf126c22a50dd8ca6196c15d90db894603aa86cc1190291435e2a18692a1ab025424c844ca1a7087c2e550d1812a0e6c868441f80d6042c20f8082a1a311a4248844ca19f1a541c887e50fce1d42866c6770d29432e21890c98a96431e34a878d0fe61f8a862c2c104e9430e0ff8270a18310c42fa47a38fce1e8a85fc285217b1a5439687c70fd542ee2188550897f12fc26780eaa1731a1c85bc69d216b1f44859c7f30fe142c60948192a15f19dc33f8688a15b13bc2788032a1570b2c32750a985ca0da41a150a785960a12342c6770d09322e25684b11915) (ReplayFast.packedGroup 6 0xf3c28952df8fc61ec42fa52dd899a167296dc7c90f6e17da1cec66f0b8a170c02e839d07b14b662758510a5af0b9c18652d5879e1722969d0ff0e854b462d38600a59f11142ad479b8f361642966c1890ab94b2e2d58032a593159c2a752c78f161f6c88052c5a1fe1402961c67d22014b0615f8388a57f1e14280866322014af633085baa577050428952b98b5616a401952b78cca440295ac4ed0ab54ace0c482dd89e6157216bc2d705b94ac631680eaa55f15dc2cc52ad8a621652955c5310b2d4aa61658286a54f1cb43a252a5894a1662951c3a908e14a862648598a53f09ac301529d8b4e171294dc5810d51440e8818462a533187c3295297811a021c94852958ef219e43e6528b811a022c94552938fca4402948c4af08c54a3e3c29100a51b125426980eaa51716842fb455189c615428c7c2bf06aa463a944c0670ec645a4897916f001608aa7c1c08d09121e7a796c05701653bfe2288455073611e277ccef903723cb277cceff1df207047c14eff837e06ec0e18efe9e5b06f40dd8f2ca50f0e5c202928587c647668ec8078a1cb01943ef90e502b94a0e0d180a086ef0a941c78376a50300f407c840b00f149fe2d68600a4fb0a941c786e70e960dda93dc03d07fe49e61f191d900ed406e1ff901aa4b703dc92d5277809602ca2bfc57f24eb13cc2ad5273838a04840c8527181ae03542d6863ca4df190430a522b814248ac0f3526d824e0ba40c8526b837e0c4c0ab526989e615bc2ad526781ea010c22f80a4a4cb0d74058521f8ca2487c31e51f58b6a47d2931c5cd0ce948c60de9230a4c315dc2ca514581160aac8a2518581160aac1a09184a4bf0c4c08991d30df2055a78fcf1f2051491e1899246a4bb13ac287525b81e2340292cc62b0d49495e03681cb01d549562bb86a8a4a707340b252518c6a1a92927c5a70b85493630f8604a4971944170524986ba0e22923c0670fae491637d912f23a5490e07484d6a483151c0c0523f839e0e0a91ec341037605ea91dc2b9039e478a86dc1cf21b548e631e92378b5a181a91ac53309d61b12919c62101d548c6245871ca45f1d3438f51f9839601b48fc522d83ce028c915c6d70e1948a61cf83dca44f08ac00983e2a44b0c9c33a52238546190c30a50db858e436a910c5a70c0d487e2d685d8a30346040f3521d861e0e0a90dc49309ad48661a292178dee1f8a90ac39907b143a6151864321d208aa909c1ab016148460ac91a502f91c160bd870504d107ee0fd8222a41f1b3403c520d870a482e1c182c70d4948261c983e2a40f131432d52058ef612d2901c6a3058e0e2a900c1fd0b7d47fe3c6854aa3fb0cfc1c151fb8d9a01d28f6c10708de02d28f2c07523831b248a987caa37b456c0ac51bba26a01d21cfc39f073a19d28a6c075226a45328dcc383070a0b1c8d9c5770d4946a63ce8590a2d711848b2c7790f99458e38d90e302b945860b5914ca2b3045c0ae46dd810e1b7238ec0670e3945460339158a26f03c48b55127811a46f2356c0690d591fce0d9915084cb022c13247ef890244da3f6c2a522c11fae04691b28fcf123c8dc47e1855e47023efc48722c51f5e0d991ec8f9f01c48f247cb836646d23e3c1b323511efe23f91ba8f7b0aa48b2407980c601e203ac06300e901de03180768b7f19e42df417b811205ea052c0870149099e045826682fb02240be4181811206021f3c06907cd028604380a0886b023421a43e380d20f8a1f5c06907d50fa603483e882ff02240bf422f80ce08ba116c06704590576032815c82b301940ac415b80ca056a0abc06502ad10ce0468432886f023421b40a3810e028a053c087014d1eee25784608a0b19ec28245038cf6140a280c67b0a0109a604582688873023421c468b8cee1a2a27fc67b09fd16ee33c85ba8b7b19e42de47b98fae1f2a39dc7d70e751e963eb87a48eeb1f9c3ba472b8fce1caa358c7cf0d611bbe3e786ee8f3f1f7c89347698fbe1ee23abc7df0ed11d563ab87548e931d5c3a4472f8eae1cba3cec79f0f391e4e3cf87928f171e7c3c547798f3e1de2384c79f0e111ede3e387b68eef1f1c3bb47678f8e1d9a3d3c7c70f4d1ae63f986b88f631fcc3d8474d8e9a1efa3d7c74d0f5d1e663a687988f031d343c047978f2e1ef23d6c7970f591e563dd87948e231eec38846af8fc21aba389c7e10e251a563f786948f9b1fb434a47c98fd61a52336c7cd0cd91ae63e4866c802b1ae400a46b58d6a0052358c6b100291abe3578014a3a7019c8e9514d822e01948a651f7836247da87ac09321e9137e04984dea1e7024c879430380b20c0a149c0930525113604a844c8173023c05c40b5811e02d2227c095089d114e04a845284f3024c13c4271812609c2139c09304e509d60498274a187024c8614277812609da0b2c06d02c9020e03580828167023c05940b1811e02c205bc08f016d42c604890b0832702440c94191812206420cbc091032d47e6163918aa27301b489c51f7811204540ce817aa3eb16cc019472d8f8e1cb28bec0f922f947ce29d868ca3e3067c0ce8e08a2bf03f415291f08e47457c391519b8376019c189919aa3e30e3c16846f38fbe1bcc8da4fc78b161c9627985608e0b1c94382474b8f2e1d2a78fcfc706263c7a3b9c74d0ee5448e26284708dff1f7c37f46dd854603cc891827f0db9)) (q (ReplayFast.packedGroup 6 0x1d8420183e3000e01da652c5fd0bfe17521bbc1b506ed325e89a815a99230a8c38e46ad8d5a08aa616c27906b609ca600c1ed17f70ac41154bbf896a483c3bf4ae98096040c04146098b5a1822566c2c323912a2e1cd844c941f04540d0817c8aab155485c4707868209fc383817b0006003c4c147078e0e453c39386db04ca001405049878a9206024c1c2a122e9254e0dc9158920b01940e086e6920313d41d2867491cb06fc0ae48e1887a15fa44ac1b9022e06740b39210859b02342f781f10e3a08ac3de871f059a1d3430a4893a73a18520a7c1a7029d21c633f867724aa46cc2bb82c710e2310444a890512022e3c6008639070203ac4498bf511c24a845fd48e18cc64eda44ac6770cfe49548d9857706f20b1c472837d11c218e4075889525422eca44ad1b327c6182c3308c2d0fc61ec45df48938a6e165499884be90e3495433f91b310e24f8c1c0867724aa46cc16386390c5e260c4c380eb0aee198c62085970b32329429b84c918f24edc6484871a4aa0d9c33f86650cee4d7c4388ac11736274c0eb93e490e346cc2bb8871092e1662438cc4124aa199433b836726be17b490c91b30c1615dc33193e710e2023c44a896712ba30b44a98477075213fc1b1878310e61bdc9d44871a4aa15dc8d982c724320e04332867706ce4d7c3058871151646cc33b860b1882283c1b1889295172ba46168ae0941f325c6168c82912719dc8d9860b141e19fc3328663112604cc0eb850125a62b32507ca0f185a280a449ca8b185a2a0a438c599099203ac493889306c621c40eb883ea7cf115487685af09ea48942975219a4aa0d9c2bb86650cee0b740b79218a7c718bc5e8512b893a17e41d2844e988314c49b54c2d8cc210c48954be5a7c61d1a566cacd24aa0d9c2bb8c2d17360b741bc816f068a2f92566d25523660d9c5cd862f06f231045f28343068a097c0ba8acd06c629aa9f2c36314ad2efe8d9860b177e18bc9348bd1085e17c2459c9c1148a04cc5aa485390a604cc45953e38f2615329f0c6250d494f7e2758674a7bb0ce434853db87664f662d085baa7af0ec42f185baa7ab17849e9c3b325d14f462d285c2a5e717142e1805d25e54f3e04f87c90eee119a3dac5a10f6a17c28b2c5670a951eee8b287baa3d7006c8f553cd80ae02e291bc095012648da9e5c2c90c954f261f985d8a78f0d9c35353c58cf64f0e172837526bd4f062568648a77f19bc29746938a761a4a9dec0950122157a9ddc39722854ee6257910ca76f0ebc3c353b5898616729d9d0b30d394e9604a80932442023c015801927494ec61da85ba8cdb19b49d7c78b09fd4eb630e8654a757087c2e253a982ea0d129d3c67725254e9623b847509860f7270ac93526f20d0470a53a38a7a143a9d0c53125b14e7e2448619273b1e5c373539b8cee1a5270ac08f012238549bc4fad850209f472c4e3f9c7e09fc7d65399812a023c2638474a72f16842de539584be24d29c9c095012215c42af4935926a067c49a808f012606746fe53918cee4afe3e687e90f164afa9c7c4e30a013a5e04a80911d2d4e3642b8811026622d29c5c5a104be10c42fb4e9789da158270ace9706263a0c0d18e14a71303640138164a70f0a7444b4e97811e024474b81a31c4d4e163e486c10c914e0e3db87448f8b1f143e44935811e024c0488e2903463a62475c7b70be5235e49a88eb06da235a49ac36906ea24d2943c485250d4e062d28674a6ff097c363c6c70be54df6172935ea6f70254049924ca6f3023c0488e2da6ce38b2863c4e30633431c2a642038cfe0b9418c910104061f729bbc3cf04454dd626e8474a6e702540488724a6e30db48bc536f89c64b1696287e88f0f1e1c27f536d8c9a44143e1536b8aee165a9b4c6770d0d38b674d81a31c594d9e0ce819f1c054d962b388f6a6c744d40ab536180ae02d29afc25f0fc61bdc1a1535d840a081c33a535b81160a843735359a5ee0d8c0595357890a0e5c1f591cf08714d5608684daa6a712241cb83ea9ef7067c7bd535185ba11529a7c08d090e1e7a9a6c2af038645ba9a5c1c706aa06429a4c3d105ba11329a3c55d21a14d1615a828d268707e41385341809e020a3f8c7f10fa14cc60369330a67f16842df533d88b61164702533b8cee4ce63f290aea66f0b2c86753358c964cce36087d88ddb04d43768076a66301c4296532f89421a92996c47f080647668ec83e8a65714742e686a4a65314742ea517584fe45d2993c059029945d60509175232d4c960dc811702f54c8e29c868ca64347ec36c519da33a028298fc093057e03aa98ec113022e37da89dc065227546f60dc91bd0e0605ea98dc05d00654c660f78281232d4c5e2d786748e470a841688723232d099e15081ef04fa099a98ac48d07c54c4e32282d4a6233a44749851d1d154c3e0e38355057e0e0a986c35521e54c2e298853707b13ffe12f860d1ffd4c2687f87f6829f046c0c8414b829e006c0a553078c1a1a72982c3c70b854c0e33785c2a6030db434a8749068d4bfe276850ea5fb041c26d52fb8cf61f223dac5bb0f4a1ed21f0c7870a090f5e1eb801f07c14be63e486c10c9d4bde08380b4a5eb015c23692f387360f62978c4ed0a214bbe2229268a5db459423252eb8d7a1f4c96152e98e9e1e8c2dd92e78cce13fa972c4ed0a254b8e1b68346a5c3) (ReplayFast.packedGroup 6 0x369435c8dcd07f637a46b284dc9b4b36c41fe8da4870f100c1c34957a7ea3b7c0358eed12ae37ae6e483fd1bd9255e18491a912ee255c0358eed1bd63b7c1fc8071004a005c1d483d91de643ac7714ef388ae01ac07180d109ba11a48e78dde9ddb0c248d489771dbe0ffc20289571dc73b8c3454edf80e201ac76f8eed1de63754839840b21253bce8d483f90a893bb60fa8eed1de640842068386a0433bcc184882f00e201b49fc4ef3861246a44bb807100d61ae46ec4eeda4ba3b7e0fa8eed094a46a4038806b1dbe3bbe1fc940c9ddb46a41fc8eed0a8a0fe4a0c4eed861207d48d489771dda01c428683cf12d6178c8494eed87f2038c06884d7004a005c1ec850d00e201ac76fcdd51d174234206909283eb01c403581f51a2e3a2c76f840d1dc93b8e3e9874f0a093a2e0fa83091d153b6e27585129d1701c47718ee51dc2164c8d486b912ed07d61fc80e301a207d420183ff080a3bbc7768edb1de6164ca0a4ce9a38246aa0fac1f5264646a20fac06b03ea347a35cc5e3239225aa0fac06b1a3a1ae42c981f48d7301ac68e8e8b03eb4ffc68d41f383ea07cc35c430980d616342598ce923520c2468d8d1f1a3a3a2e1fc80e301a2135c22b84dd00d61514275851308d234640358071239e345a184c58d19d212cc1fc80e301a201c4037806b0612374c6d384dd1aca176a6e7c06f00e201ac6b9806d1a660384010801700460c1c0a3833d06ba0d8c0d3830f04e2353c6c3924512a50c26a098ce909665084a1183f92352038c068806b061213748108de486130fe48d4806b061250346e78d651d1537ce1fe8dc69b9f37cc1fe8dce9acb01bc0358021002e008c3288307028e0d8c12891c904450c261fc80e301a201ac0108017004637946b28ded09ae0c2499383fd028e37249bbc36326ed508e305941ca84333a40358db107f201ac6748dad004a005c1fe8da50a1a4fba90cc8450d16178c90c5413841633a41fc80e301a201bc035941309ba50743288250a83f16942e2541d80de01c42ed541b8cde14aaa0bc06b04a1504e259807100d6504c8758de8a82701ac25983f923524086a068e8b9b8e0ff46f44ceb855e470a674ce8b09660fe4a09838728320fe407180d107fe420c84f90a309ba135c22b8469239e42721c3d41300de01c42ed860b07f246a407180d100da503467583ff282e3f5c8408ce909ba19449ce8387203933ae8d4806f00e2176c30580e301a201b48478ceb1fbe3cf426e8651273a40841c3c0f9054605ac0d991c3108a0e1c424541380e20fe48d4806d08161014a0c940d28263cc2a0cc0e301a201c4848908d09ba4e7498854179e82503479a4e8b89660fe407180d11d160ffc2028eed1de63b6ca0ac4dd09ae11a422b8eeb239f0e5c24280e301be4e742c58547239e0faa745d1a900e201b47458ee5282747240b588450bc620d2a01d039080a412a81ad03508160ffc81d5035a062101481a53f7801a0faa718c0372642028a44ac1a3033a38c2259c895081212cc1fc91a900e201b4a01941327ee50340b58f30a827500c44a840d096601c4036941302d23cf2a09c4b3112a10340388ee4a8072254204840d096612ac25883f9235201c442288250d161f4c3e887a32166500ca098834a5c313ac9705413a12641d41e78544a80720fca01860b0c4a2124a08c67d0d35500e038806f0bba167c2dd498d888a180244ac3f9235201c4259806b1baa15140368d33095637642038dc3281a345c0b38845104a178c1e78834896712c425984012352263434588950fa5425e0f68c90912b1af44c644b3894e12ac25991a9212e01ac20084031bda0fec6e683f927f65034690811300de35f425280e301be194c0d9816728062254157858b0d46370244ac401080601ac8d483f91bda0fec6e6940d1a424fec44a9096a81b14342a248958366151c089889502b2356437a85570ed650346f151cfa39e10ca949c67d2525503e33d87e4a81b0e5c219513d837244f29d4c0df00424ea40c9540b81c2037c1c55409860e0cf2a03c6770fcb1f943454015802a50163b283eaa8071ffc89d540180e201ac6d384011b614ffe038806b1a42100468b53fd86721a3a942c013000a4a129fdc07100da01ac69e84011a654fe60b58f3ca7e701b403593f282ab05540a99142a12f01c403593f9212e10346eb53f9880610046f853f780e201b4201816b1e7149ee1c9927aa35346a4346531181c6037c038806d2622162a9fac07100da13ac295531189e614aa8d4c06d00d646a429a931127da4fce7438d1100da01ac9f8c1671a594fb6010801727d53a1e0b5816d1d0d4c468d4853b0a6a4fb49f8806d26224eda9f8d3ed00e201ac012801727e2348468b93b707fa4fbc68a5163a2c608ba9f8c07100da01ac0128017276e059c6998d3d07fa34c49f7d1c907b94fb60108017060e05329f5c14906c205329f4c06d00d634ec0b38d1ea7cb0cec0a647fb8ff61a7a8d4d3e50d1d1fee8d487faa7cf0e443aa87fca7cb0cec40748b98d1e0cec407868f06764f940f088b8a7cb1a3c19d88a2a7c70b2412853b7927e20840f0890ca62305ac0b68e95080a4c429d4c35d21713a3e0b5816d1d1d4e76038806f0c4a176a950c4051e7d48668e48834a423214c407520f8cf64d7a8e4c07100de45d62d285d88f374f543cd51598d9e))) (q (q (ReplayFast.packedGroup 6 0x3e1c7a68efb072a46ac08986b70d950a46038806b008603840688017052212a46e9838701e203f467f8d9705324d6426382e0870f1634035807100da34cc0b3838689531634035807100da34cc0b380ff070d0a46035807100da34cc02181b30226059c0ac915b0e1e1bec39b86f507f214246e980ff094e079c0cd81a3052233fa253c58f09650a4607f806b00e201b469981b30226059c0ac86fb0e6e438c0378d7301a2018400b80b104f6129c6c3870d052212c42548d9710020a8c06644a781fe01ac038806d1a6606cc089816702b2456c38786f522e601bc6b980df0042022c15481f12276465c253833f03ce06440ce8d4e8a1301ac03880e301a2135c26e863f0a12365401f804719fe11bc6e14d9588ae1b5c035807100da34cc089806f1ae601841d58cff08de370c235870d1ba2361c6b8c3950d6d1c360688017016209ec037807100d635cc1488d97054603f416943ab83460eaa284c45722621b5c035807100da34cc0b381130336142467f846f1b86011c09a46b7811607c43574509807e0eae07880a2870f01ac038806d1a6606cc089806f1ae6038406f8061070e079c387870d22b61c043eb926b061e36dc1c1833f069a47dc6a7438780e201ac0d18cff01be0344038806b0042005c0cd819d242602c20fac1a32459010e038806b03ea3b7c799838707561adc28480431a2e4fb429a8dce80870fe407180d109ba01c4037806d00d6122c0218d711a62070473190211b29398e15180fd25120fac00680131921010e1fc848b01c6034426b845709ba01bc03580610042005c1fe8d211afa50743288d9f05460c1c73181471a0e069c0438043226e3562284c3871e6601c403585088d6f3ccc1c3807100d63b1435b8dc29d8b35946e683fb1bd11ade6e984071bb10eae1c38f3300e201ac1d585099b4a369a1d5c509070e3ccc76f807100d61adc6e18d1700e201ac1d58cff1cc7300477943ab80d601c40368d3301c20184011808701e2010c18393ed180240c429f819b06ba069ca0482711a9e0c3c6c38117055207c411787170dae1abc1d580a29be701c403785d88d6f07d476f8f33070e1adc2844d65880237ca68ac3fb1b9933f699986488d730ff469e46b7891606dc35c806b07fa3454183903127da35940d5853f01160aa467e833d01e21ada35cc06b0d723482284c3871e6601c4037806b1ae635c41fe8d7c870f3b4c01e840b070e07d406f807100da14242c680f7036e3b947628f1d204640c41ac835f029e3bcc80d8f73033e398a818c021002e051a811c06d00e23c7407b90229dcb03dc2c6807100da008400b8ee51e7a0c1c0a390238336406a284c3f91da6102c1c38edf03ea01c477285650a1214d49f6450980e201b42a285090a5d407e18987c6a03705ac805d18100e940163648074814b0a0c0524fd1a0e2103483a4ed380e23ccc1c390311da601b4798816b00e241d40378fd100da3cc407080df0042005c800884506760ce40a38813062641341ae8382a003178c9e8883489cf1f643454387870e10141ff8f3300da05ac79a438783ea3ccc1ff8403080a3f540e0848b09ce42043ff807100de01847eb838720424072273cf3307fe100c20280e301a20fe40fa8edf09163f5427384dd2101139e0e0858d0a7214c442288290d161f4c3a7850309ce138c3ccc1590ad61e6437e4fd580da3cd235bc30f22a112de35b84b69f831ba43cc856a9f3b097c8544f8b80e201b49df4f3387f23b7c0fa8f330a0e01c403691d49e67009400b93ee9ddf19cc2974edf83ea255e2b29330870f03e415183098f3e44ec364800300e90b361ff840521050a3e8398f3926ed07d618481f512ae3b7c1478403080a0b3484f840500e20e1ca014c018042005c1af8eee870f038406f80d100de01b41228fc11fc63d0401d80f702d606cc03a86c90d9e452c38881e7070e0b843288c0121490e1e1ad8299029e39fc0cf8f9c859b0e1c4ab859d070e255c76f828f07fe038406f806f00da165c1668f331faa406c07b816b03661f1c15191c3061e414ca0583830d460d341a590851f16400424680891fbb07c438e42cd870e255c76f828f0b2e101407080df00de01b47f18f41204603dc0b581b30f8e0a8c8e1830f20d6502c1c185710d460d2c86890a52016427424682cc9f7f0aa498c4f39880a100c84f428f92ae3b7c0388e8b12ae3b7c84880df00e201bc03690391e723f7407b816b03660a3c80f82a30f8e470c187905b2406176a147c071048a3efc01d807100de3f7407080d100ea1b248a5828f05c219446009094851f0a3c8029171855245c2848c07121214dde0388e8a9dbf255c76f907380e201ac8758dec8fe31fc43ea4edf92ae01ac6d689571dbe41ca909cd4f239f0d6c0c8509380de505a399c7130e6541ce038806b1baa41cc6f5508da2d20faa839c3f9004a005c8e483daa04319442ed4edf92ae01c40358edf1bd63752779c0d1002e484a776c3831b6d3b7e0fa83071dbe008400b802327da4ddc0a34edf83ea0e1c4ab8307098e03840688021002e3b7c77682e11ddf0d8c0a34eed80d6366a771c35d028d3b7e037806b27c53596070806b0042005c011830727da051c286836306ba09c46c2495783ea0e1c35cc53127d90e1e4ab8edf061207d41c391a912ee0fe407180d100e201bc03585db1dde) (ReplayFast.packedGroup 6 0x1d3c02383fb08fe20bc2c6806b105615bc6e581c10f31011e11381f520021a2c3ec87670fa2010c09693a1105219dc3ff8113052201bc0358061081e0e4c02384fd076620d444488490cfa07cc6bb8593101d07ce85981f30d6a438c6b8926b0d3d2226021812d274220a41d9883503ea15dc407cf8b101e1722417c4e309fd07d6417804302ce089c44492190fb61e742c683f90a8a141c0fa807100da47542c84889905e1634021816707f2089c01280172352159429a8f8b07ba1714407c4b3060a203a417c04302ce20bc1fc8025002e4fbc6968042894f1a6c85a910083eb089c0218025002e059c253882f2616010c0b384a70ffe03fc0d982910802100c259806f00d6115c0fa8d071afa11b46f188891b3e333c02282451ad122260b3847f1111333e148839700d6100c2008ccf00de35f402181670ffe044c25980611b3e091440e8d6903da1ad4871926b219d07d601f81f49adb1c5c1154d2d825a4e8235fc6bf0d152226089888892af18742ed488985462092434c55703250a4e1a58292904b06cc6b648198112021c04580e101be01ac0108023103233c467a835104e20d8c0c8481981120234068806b002e14249ac846b1aa10a3e8cb872726b5079e0d98113051e456c38781e7034639d2402c0f70fae46ec147cd71210d089e1138043100a05a414883ff022604b44ab828f274215bc414882b09c613fc3c1878d0a961534242839703720564a0286fc859b068c0ce8e36851f0a4420290a2844f0fe407180d1051e135c22b8291100a010c0b48405025a01bc03082cd1fc620643eb909d044e39fa402c04302260a4409683f900d621a40d9880508fe12146f281591bbe4fd437a881910521b5c6e483af008e20941d5846b1a052016434806b008604b40378d7909660a44696830f062636f46cd8ded07fa37243eb8d030346201444481ac9b3701ac6f284a70b3a20ba6b6c0fd227534b63ff81b300d6044c03088131ada455c07f80f11bca34b46814d6d80de01ac6bc82a30562366c6f7828f0ca237b441f83390bca2112696c7d71bd521a60b380428967010c09693f300d612cc43494011b5521a603584b305223694021806b00da12cc696806f1ada0a4403087d719f221a422b84691b52089e2428397007e021c08981b3075603c436c86d522b61ac43cf822702ad21a6021812d07f2038c0688025002e135c9d083d88faf034400b846f26b112ce07b8043007201d403890350d92454c365804300720a4409683f900de01b403087ff1b9e12cc7918fcb10321f5c0d98113207a12141cb88689b9f010c03686c922a60a442018f211b2b06cc089815890d321a435744b3808601b41fc86cb0dae00e407180d11b2a135c22b846f09660eac70e4d958d9e1c44021806d0b1a164c2598f25036e079c0d1819d1c3a142477b4d7183820562259c4b3008521a6113879e9033009400b846921a24bc41ec48019fa21024205908e870f044c1c344a78b1a129a3f8c11302da03dc01c91e48967044c8e04387a38245f2148c3870522010c03880d100de01b400b84b30b321fc440c819b033a21a42048801112a3d347c380b3016211b414a829b1f1e3d647a3808d08fa3bec15487f290d301c473b85091f212066148804302da12cc1c385990b1a03dc01c807100da200403a86cf0e22079c0d981b11df520062b793a88fe30e1c25985990aca1674148804302da04b41fc80df004a008400b8097034620141ae81ad217215c42ab847510021024206886907b214fc40c881d108a21241b687f090d3068c0b680f700e241bc22d8e30900301c403688011e6d12ce1c384b30522010c0b680f70072038406f807100de01b403080750d92454c37f88691fb63cdc7c887d7033a4c948cd830f067e0e0c82c48698522010c0b6886889670a440388509096639dc2068e789113038406f834d070521a6253882e8967010c0d18509096606cc148816d01ee00e406f807100de008438684a71fb620040c88351069a400c82c82a92385200603780711fb606cc0b680f701c2037c011835d06c609c480182a9238608a490e90588e1b06cc07b901a8967010c038806d1e3a3cdc70f84a70965142606f80d10042005c0d491cf016112ce070807100da008c0d1886906ba0d8c13888891e1a09fc1408f17048a3c121c3c3f901c6038406f80d100e201b41c381b3036206d40db8efb1e523cec9d4834d071215c49ce84dc89534c841d5438789520fe407180d1070e135c22b8291008605b407b803900e201b403a86c90d96454c36b83ab0a12387a254c0e301a20fe41c384dd09ae0a44021816d01ee00e403880e100da005c011846f08d601d436486cb22a612a414d926504e212cc798850982261f2a259c03900e201bc036806108163f7c79e908b200e044c6b844a981ee01c407080d100c2005c011909305b619449328271095212cc2848f8320de102c8454509a0ee102c84c44b385620aa480444a980e201bc0368f071fb23f0c7d18fe1011a0ab424487f2870f0a44021816d01ee00e41c391fb0e1d0e1e2c68291008605b407b80df00e201bc036802103ce066c0d183871c8e225470f8191069a0d44736925f1c990e1e0cd80d1002e02cc237846b01a2066c00b80b1033a05b407b803901be01c4037806d00c2008414a829b06b606447c78f471eb2)) (q (ReplayFast.packedGroup 6 0x124424e91589c3f10bc5238a3d148a0ed433d87cd0fd2387c3bc87a508ca0a043cc50e586b64394217908921b14566a0f85db0472195a8a2c20b283d439687290899e5242228a0cb2903ba2daa89bc68f21eb08fc32a50e586b64392875c4cd0ca54396872842f204219ec04a912d0c16194c2ed86550922043422791c7074606342ae50e58cf610bc5948b491562027c3e6877908c612940ee859916d5416e164905a9c8f391c1394d2d813e34b286cc67b15662dd45a583b52187027c97650b583ba2d4a852d0cf0c16428e1648654a133182c3525095846e1762849d293170142463c58504a1174ce45864e8ba5d23a2a844c44f210b124424e8652a0ef3ca4227507389f6063c2ae506f8922113a82dc4a50cb540d609989b4a063178c762502385de4c5a799cf33170140861d08499089d406e21280510855402e305912ca013077452550078b4245da801cb311d8a2cba800c1dd1427075c5094fe3812a42b4287851107363f8609d80329fbf177c2f18b3e9fb7177c2f18a7a9fb3115424884789a4f025401981471a4d27964f28a669faf039c1c5499f83ba267a7eac19301ce11527e8c5df0bc231ea7e1c3d125753eb633b867916f13e8e1e28fa30236144a4a4c02312912436011890c9f470f140a385129f2311547c7c0e702c93e1e016802f04f203a422a4f3d81ca039c79e4f83838e0e227b9c02f003e053279fc0251e7d3d6627a80329e9b149c33785d49e8f1a041b8869c9e8708dc2ed4f3f81c61152794c3a51e51391e15a8e469e7b09e401884549e7719bc2934f398bca1a1279bc3c727a13cd60e2812103253cce1b88b069e630ea49e84f298736170a3f2c5df0fc93c763e9868a9e2f1274786c90108a93c1e33f93689e0b13dc08c852e9df71f0c3244ef789c64592779c03305ee1b5627b86748d731ae436a4ee589ee05842974edf9972159c657468982661a223fcc7b70ff21a7276dc6770cf62d6a769c60b0ca93b168828e8b8fa61f52455c023115539fe10d85ca9cf3086c2e249e583b2279273bc2c10cad39d61f985da90c3008c4304e6d8bc24f6a726c1e1132d391e16086549c7f07fc15e82789c6f07746224e31a3261a72712c6791c3f168496d4e1d8cfa19fc5864bbf81f62efa383c2a50e0d37be0dd91449bd706ec8c246dd80ce1b721d5c49d0755377e07d9158930703cc4c14dcf9f5a38fa6d2c1012625367e033934c9b3703ec9964d7d838243926bcc48d24dd22e633888b88ecf12943b340a58082029235bc0670d6d35962028d64930f06f44c34d77822e46f2132c2ab04c91fbe07f87ee8fdb03f43f647eb890a1faa3f3c1c30fcd1f7e03487de83eb07240fa4869839221a2566c1cb159935c60e792028a1307242844293857e0a4a6b4c5fb21e934fe15e90c29a5b42f41444d278736144a692c4af0b21341e0c484b2999f4ca43464287a17a0a1a507c2ef06551b8e3718001001a49e245cc35706b643d2444c6710bb1214e0b58cea9057193c999868a903319cc197480fa26a01da402c107016d1ffe13e915e8d5b4a1435647d78946073c351858a8fa3160416e4799876a4cfa3b3c40310011d5e2d285d48d731ae487546d59bda1ae679c8e8a8aab14941974291806e0a42284c1290aa913f6081927689bf013486c44b389da1572254c675073e0ee62d88032875717f49a8438783fe137a148c0ef233a01d2113c049080e16e41dc41f58936155c2c541f38242461a0f3c5b308861802070d1a50301018602b80b0808f022408b81b92285010e1c9847f24ce1b648b483e2804701b414880470046010c2028f40808701b40358d388047011c148806d00d6008c1ff86b88047079c036806b008e0a4402183f901c60384068806f00c2008c0fa8d2703e634c41138d3709ae1f5c22b846919de34d401f81a3090a0e5c1d586d50dfe1d5c21984350a8e17b49d48d23022a06c489b817b05520cfc13c8d28844f011c9fd41f580da100c2028f3f080a3f541fc806d0fae038c06884d708ae101401c80f702da12a471241e7808e0a4402181e703ea10142c9806d044e06dc7a14227880a0ffc03682271e6a01b43eb8e24844f05b407b80390b1a068c80541f583ce164c036806b008e0a440218d3b036e089c40c81f519dd089e245806d00d6034400b87d726b21424698845708d6348c1c98d35022a06742a48433228205f20fac06d00d6011c0f382910b2634ec0db858d0086037c010803f01e2068c69e83fd1a6207d413d836306b60d7c941922b10a6064436a85071a461bfc9a38a0f0a9234d20fac06b008e01b40378d270522122c07080d103ea34940f690970e3a34ac15882e10ca234fa0fac06b008e01b40378d270522122c25982451cc634aa0f3c06d008e01ac0f393fb1a6d07ce070806d00d6008c0458087011234a46778d23052a0d4413841e78522011c03684032541011e148804707fe100c20281f52102010c02381690ffe0a4420283ff03ea089c089812d07f2038c068806f03ce137476d854523523f5c0e0848b01ee0e1c89d901d0562194484441e78086011c0b48291080a0ffc01c81f5044e044c2c6859301ee20140f340478086059c0fa822700860fe402381f311721512207cdf30aca3e2a0f9c12d1db5011e11380470a722112023c1f52002010c0898291025a4e84414868b0fa6) (ReplayFast.packedGroup 6 0x134432b51ff876a0ecc62847a1a3fe1e823e0d3b30f8150b62cf85bea7cf0b2c9f3542b8a6a4b62a14c3f31e85509e1b39336a84b19e488247f98ff24f562d085f2a3f70b2c99b910506ce1f0c8fd86a68f3712c43cd533f896217849ea8efa91d71f242d088ea83fb07f499f50078cf2401a3d4c3b50f515086294852b093e162aa0ec4ad08c142de85b9100a833039c26b4ccf8b4a333aa0bc60b0aca1a92a0ac2cb26da433c9e3c60b278d4466217911888a3126c228541389ea19d2916c60d24593b1633b8ec48f8b0b2c3e2536d85964db2a06c33b0d1d4b9e1d784ab2177441c41750998aca4b9a2a7c4312176153c3338565213217c2a05c3af0f0d50263068f46a7bb14ec9ee54058596192aa01c60d0d021a6aa00c49b089d4ffe2d293eea7f70fcc21553f9846217629f7c3f30ba94f8e2d293c8a75f138c21883af095613fc23087770f114dde2b293e0a6eb007401883d8a6b3198c3c3534d8442172a9a3c58125654cd600f80af07a63f62999c08f012a033c06e9374a65b008c4105329895e12c4599532188a24c4e24d849d0d49484e2ec92130ba94bc65be85e516794bb659c85e516dd41a63bc846085ef418c2c7906885eb0bd417b80329f1f43b42288f8f0a5d4ba625890aaa5cf0d9c3544fd99fb211da965c477020e137295dc2cb07214ab63f1878d21754a861cd844ea5271834a08528585ea16ac33a528384761a3a93bc5e50d1549be887869aa4cf443ca085265846e16942eb525fa7ce1a72916d3350fa948ae7a3837127cd487611e85daa433176424e9213858a18f2901c2cb0962179441551fb8c16192a231c4af013e118a8fbc5a50b8d349e1cd8452996713ac6594cbf997e177c2f28c70997f32fc2f18c789a0f0594297434f8ace45ea012c34f004a349a232c5e326d100961a7846509da41cc6839031004911961a78d0708ca2cac52381dd16d9424e33b9092a38312ac9e75085892241da804c3cf0b853cfe2d585c29a4f3cfc1ae908508aa00c4017801f0746349a7eac67923c111961a784651def14d43464cb38a6a149a232c4651dee3f545b8835d20122cba5e0cbc1185e0dc465950238b6219d27ebc053020a02c27ead3e106ba0d3c2328ef70cee10bc8e09141225a38943058259204647dc2778fd508aa03a47eb51f7869e194c24890d108aa144c872c02f003e051a811c42f08ca3bdc8e091410cee44b4872849108aa0e8c8115141a28229128c2c67726722f3a8b5c4ab0b213f5633984ef09e23f541ab508b895645aa590c5ab042a1712232c465069e2c84844c3cf27a12c868448464842f16ac10b85c488cb0d3c68384ed20e61194590500383c2268a7d1c1d913d52c8659090311c3f292c8c28b2e9643292c59780252309119633b834f09da15746838465148a1fa43c293e1149a19f45908e1f1476178c3424b21885e19dc896860b2042176c33b8237211511961ad834f1a0e13b42ae9073085e11945908e1f163e2ca42f18677225a182c35290029c3f0f147d184c50a26014c23c4b218cee10bc3f4878503ba2c84896860b0d4a40c49618b7296432dac26392ac88cb19dc0b7842f004a1f3438487791c3e07745908465154900968fb844f0062009400f8d26a3ef12442cc4e1f955e2d1c232c09f08ca06941d4812d0a2522ce276805d00b2144a1a7c8b316ae0d3c8e088b3069e2d5433c90ed085e387a177c2ef06ad0d261a4867491674f8445947a9a7b24ebc3d451e58cf644128f0c1fd27b1313e1da83b3189d22ce459834f1dee0d74726ce4d1471475602e83dca1b3138c3c34a0f846e283a459c34f238222ca77bd0850b32131c22848b391660d3c1ad867b085e2d8c5c090d90fc61e3477b903116d9473e09989c891670d3c33d90ed085e1fa487f91c11166387e896860b0ca6124470f8454a38719c42ea51c19e52421422a48b383362d8427188b30a0146ee3d68762a12342443d4519f86fa1aa21a7c34f22231f441a686a894530b7c32d434f94520d3c888519d8c521952888d2b3147d440e2e585c507a64b2a85ac367222128a65149031069e42d45914b07a33e196a1a7cb0709e60b741a79380a12b169484a4b07945240c458347878cf61e1a583cb0722060d7451c5103960e0d74726ce4d148520960898824a14b0b7c075508b8fd21e14857835d146940d633d908a960f2c1c5145031898e1662583c67b206a2e0488287f520622c1c5958f33214a3d1a818cb7520624ff45bf5031a0622cf42628b2b03ba16645b650318cf640c281ac42f220646748dd867b085e44b43f4860b21fe460458f83b3206a14128ddc42f165246768dd867b225a182c8bb919ca37b19cc1ab519d8cf6182c32a82c9219e07748ce51bb8cf62dec58291050fea3d1c30591772281469616f91e0a33b2c0c1b88b72a207440c594919d27fa2cba8cec42f0cf644b43f4860b0f4a460458f85e327b5440e21791030cf644b43058653098e07748cdc1d7137d46160ee8b70a30313143295177898e194a881d10327fa2de2881c6830cf62dec9498b78a147428c86750e58c16194a5a2c5430d1928a61ae8a29147e28a45ab908914520d6c2178aab168a2d5404f8679225a1f343058779220528a61ae835b21ca28a28b2c7cd0fd21e2c3d292e70b7d45663058f469c3f0e942ea4a29a04228a470f8f29089e)))) (q (q (q (ReplayFast.packedGroup 6 0x13c88543e18cf60f829d4c13325894d8635282c70d514d3610d941ea563013404152158c761a9a8aad42f0e7943ee2be85988c5718ac95850778ae21662824c5a527553fce2b391089fc7015c02d81ac9f4f035406b863c9aef0394073863c91e3180c69f85dc83070d841b180e303060d74263865b0ca60b243058d77121a2524011894f11e219f47bcc36d24bd35de0718183098e196c16f8b07273235dc2ba85989aef521c075418381c61c1c5908183079e12dc2e1866f0a2604ec41088ab00652086047809508ed060e07187070a8a060c010806b00da053401188208307060c9e84d39812202542b041838b4a060a0c3c1612835060e0c180e316421c1c1e08fe309f6061c2b0843d08d22c1ca3780270b0641220c1c35d16423e9c13b81830b8a038c38383c11fc615140cd84f71a72048c33a4d3989ee009c2949421294a034c9a0867528ea520c69c833d1ef23fcc7918d7720590cb6196823b0665412651480ea83072c84071870707823f8c094812103061514a104fa786ba3e9a7f1c033294e3ea6048808f03593e0e048809501b23f1c9de48d187ee189c2ea470787a64d32283c0ab08e9038e1b180e2816b040c05a44b78b520f0c2e1439d81e61c1a071cb2106ba0e7425b8f8327a216947d383c301c6195432d860b0c4e18a426994a920ee141c2cb85651fc6233425388d08a0f141c2868593293e06b4a468091275251f2071c39d27a20f0c2d28f83096e2c840718fa91fc737cca3c4fa9819e5212071d3d1073a143428384b7078616947c18b210cb6521407192f7019e00cc87d81ac9f070f549a644b7873a0d7416f82d91f524f44a0f85a507860f549b08215048e08e41228f83096e45542eb44b7a97a18fc6f992d90bae51e47f181a70ca2189c06c8fc7071240b482481c3096d3e0e9e8839d0a1a507c1228239048e0b7c9b085a505b20b241ae85d90a4206b490a8f83066152362c981ad256a02449d480329f530b7c1ce835d0b4e170c2e283c307aa4d8410a8fa9291a22ac74b94791ca214340c381ac873b0e749e85215835a52dc90a54c18aca165aa59c36d219d48560d68d1102de271c4e492c30fa61f74a6087550722515c4e5c36d13950e761ce941f0b4a08dc2ec822124290e76878839d06ba507c110821511560f6417c802b095152c617c839ea95f156c2b0857f039203aaa53c05b02994fc6a538c4681c7034407184d696bf2d4c4178b5ea62f0b9c98b428584be0a12743c56f05b9344674393f11a213fa613e83909f6318743014faf8c1615943504fa9a91a52bca5681f929613e9e2d3861d0c063e9669f85d69c8339047d7827f1f4d396e6e78fe51c960a0c7d24e51812a52ca721ce431fd2396c1408fb09c87390c13e82831ca1390e721827f1f512ade1b8836d156d530e1b68344a9831d04587918d15f152fe1b48b0ca8df061ca3754bd856a09d2a5dc2b50576180aa5cc5a7283e18749a28602a8330ad4138503d81a650627e5d00d1cc20a0c7da4e6983f209da25bcdad1ef23f2c734903d1fe6412482080ff00c6022415484870b1e116c25b54b7838a04840b254b5838e42e2410cd39104152ce1cd8032a96303a41384d399a7234740b58e90a95f169c30186070c4252b6794844c9a73059c0b68d38a927524c55a54ab87461132a54c4c725ed5246a488af4a94f304c1b48bdaa94b073c2c580e9071152362d392d10c0e07e4a4654a385ce0caaa50c4f70255527e2ad855d089e061c870549d830a1572412c08d09122092a42c65b290a1952a4dc03b1b3551fea41867497232e44a3f549986da2e22a4bc7b10be5525606a80d30711524e58d825f16fd5246665825f1825523e200840d1b4d5236303862304e1522e17582ed0065520e1789482a3db015c8f654898a3619d26bbc3411aed521e2bc8598a90b125c26b548385e600ca85bc67d216d129e33e84a6a903198c27f547f97ce0dd45ce469f86da1a7c8c98346a8fb060c075547b89ee0bcc33a5479a15a00cc09d85109c631f5c2c581cd06652f7e1b68e31068d27861b489e08dc701a43714b9797be0dd45cb4b9186e20db45c85477985e159c61b47f78e761fdaa3ac11d023e19d2a39c5a71cf151c625692f8a8d312aca3452e78ace4b9aa37c4fb0ab951b60b1852ea8d72be41ba8b0e969b2d342558b3ea8d30ebc83e5467894a4db277fc4751dfe10ec86f546587664782a31c52b24a6149a5ecc67d0cfe2f62a30c0d501a60e2aa2fcb830bc22d02a2ec5a10be1516e12a9341049d4a361f98537085142969f0873d214a0dec94650a5a7c2189439e857b0cae0dec85254598a6e50ca947d28f0fd1515e1b88390a8ab19e43f254538c1646caa23c3b5288d51462bb93e0a76b14dc9da544f8aee5132966c57125994b7629b92dca01719e480591b29df71e8c77d544d8a72165aa25c371266d51268878f46a88f0ecc6295441876a5102a22c37b288718b435354418766312a25dc4c9097603aa7c7c4511f1d50fe2f18b1ea87b19d41dcc5af0771448e1e29122a7f316c49fc43bf877e144aa1dc6792671139e27385bca87314cc96c5437842608740195435846e16bc1f785d8a8670fcc2125431898a11e2a01c4f5262d44a63069403225217caa17c62527c2195491d8652a51f1e9494786610b79139e3d384e6851f0a8414753b385be) (ReplayFast.packedGroup 6 0x23ae04980951b1202446a880851aea176c15481f10d4648c46f047b3812a023c92d40a5911e1ccc04a808f010a024c048897f13121684684860b0d4618944c785e1014a35446808d890be237843d981bd09161f0c4758d75055207c438e80f301ea1932475c095011e024c11d823f11d64e1a052c88f1312342435193bd12d2023c242839707c61d743b186d7225e345c8b884311ac215246828d7b047608fc6b380a51b39358604780911a8633c411d823f1a8202946a34d17812a024c0488d451b161524a9f4d09811e024c2ed823b047e0a7444b8d171a1217bc699ccf51ab60a0c6bf4d099a1236841418d6a9a2f025404780931a0223ac6c4488f8b5a545a399c88f1b4e02446a780931b0e036c0678dd70e66345c35186251b6e263c1a0890706b624bc17088970596365a399cdd71a6602446a780931b0e1ccc4838d611ae70d046db47338e660ba446647338cea16b439989889a67036c06c866f0ce6345c2ec8d330d4635ca699c0911a9e024c6c38db706ae34ca6b9c31f0715358606d80d9071134ce1a089069a2f024c6c380951ba2376c2ea85ef0b5a262267fc095011e4e4c4b4843112aa130c23a47338126361c04a8dd10bde376c4bf80dd01b6550491c93990e662554aa1894d0762370a447c68f0126361c047833b067233fc11f823b111e365c14e8d6104fa202a67fc0911a9e024c6c380db01b200640148d7303e245c438b917319fe3584111827b06b609947764cff8126361c0f880911a9e023c67f80db01b20a047df8265067e3bb2447c0d9004e0ce40b28d330676024c6c3808f047e08ec6cb829d1ac209f444785b91b86009c00c81671a2e44746ea5543805600644aa83df08623a5c4b4473380560064266939908561ccc213554181ba036404a80911f8e375e0488d4f012a375aa9fc96909e6158a6ebc55f1bae25a2a9ec031005e0be2a9dc02f09f253762b094dd0ab554e60498095244154de2c086a4a4c314dc930553588d6041c24884d8a2cf459c1f5552f83da0a8c1154f2d885210aca97846f88de3cb2a99c58724b154c630594108c5b18b432a552f820e040c215552d8d020dd488d552b8c3e194c05a8654aa5316b43178602aa4f509478e46878cf21a1aa92d3fd0b5a18bca88950d0c061a9c11a834b247d548e11a923eaa4314742ed551fa8ea00caa8ed35d04e54f1e9e38390aa3716b4a8cc3f32a2f18bc2ea5515846e4f22667cccf0d49544e1e7850eaa2318bc352550f8b121aa2745c3af0bc63a2aa86c62f0bad46b627994aa8e670f7c29e83da85a303e415081ef007609f41688733041937ae8d691aa816b1a9491d86a68097012c05a4be380aa4bda4eec341091217bc6f58be303be27723d0c4e30b420ed42dd84310f41542e9d0853100b6143aa84c37505ca0d0aa83c4a329d9541633d89ba9f6316b47d8550388d6014c97b55018236047c2ae54ff8c3a49fa7b1c08b01123d8aa7ed3f907ea00caa7dc5fd04e553e624686ac95530a0422e8aa8a9ef0b0413c473fa1520da439f54f58a7e1a32a79c5df23c138be0ce81a31c5d3a7e74f8e06a9e338340cf8ea49d3b067c74e4e9f833e3a7a753ce11033e3a9aa77c86d111e0a0449a54ed858e18f2791cdad02d63c8aa75c11702f953a69ae82709b5f15246d74dd79bae15246e8470d806e1c32a73c547032553969ae90f2a35b46b416854e38d461772950c4912541538604f89aea9af006ca6b54df85ca0d12a6ec1c903213a0e741816b1a19536e298859ca9b3022c0448e288e4707bc13e8722a9af00bc1ed54b1806200bca5854d582ce3802a69c04d029930e694483e3152f003450dc0130e3926964d28c3913da076453749a5934a2a5c0eb8a1a934b07840ee89a49adb123c24185908d6f1adc6b64ae1888a158256fc5710ab92aa64418aa8910b0174111488391065034571488391062212569cb0707052af61b890b6910b4cec55e488391062b8c19b868e91070cd41738883110a08dc195832f0396412456f85df0bc62b84569943529a60584a1b43f58b5e0fd42ec54d386b2093c16c942f07114a3e33c928ea9a3126c22654cf846e53362d685d6a99742b428754c98896156aa63c4f70a55531602e8e50a5fb11ac97e4e418b0249d2475c25905023902062c67911d5029e1cb848500d202340dc86e90dc21dcc8b986d70866465c0ba80a6802b032c06280c1002946de03191b6844f116411354a9890a0e5c1f154a584ea09c410386008167041c248846b0166007c226549f8b4e180a85ad0b50cb1523630f8654a8fb187c30153e9844609429e5c0f900f14a7e07792869e4b0d9ca3e4e938b5a4a7a4bdc06d27d205b40b58e9292ef3c940b58dae92e710bc300496b87fe420249fc07100da13cc2c0852e89cf24fc4bb807100de01ac2ed8df32392182c2cf8f8b12d615944bd89730bbe139c345820b0fb2094436093caa90f01bc0368671065d24fe8d48565004624fc29d9330a90b0b941b48316a8fb01c4037806d0bb219c4199547987521294213497b80e201bc2ed939d0c16129c4bd539f87964f426d2c2a71b4936560b38d94814b03cc052415580ca05529a4c08d273d455e0329156a4fb0e6c9a45279836a49f26efc71b0d9e01d4002822a802305ac6ef840321c61f2c008800324f15086044913ca757131c30e844e809f)) (q (ReplayFast.packedGroup 6 0x3c7c1ab892f120e0da439f90271e3639847e28fb5072e054c3574219886625fc3b78733131e023c0498771053a0864466477191ce023c049889701ea241c497836905963f9480682491b9d1dbe07a876d81b603641c147338126239c047873d125e264c1b88733048208f414e8e5b112d1cce33c85db0c165122393c5db012222e42ec46b7811e02440d688df10da385447e44338032033c8f98082883b023c04881ad012a3aac76a85b929de38221bcc08f267a0832132cdf90b723812106c095011e11cc0498ead1d76382c5548ed6814b4ff40524155925e1adc42340a5802a02940aa88cd066a08dca51415581b603641c480f586b22332052c0a527fa23ac19a88cc814b4ff44bf8095011e024411b85db0bb21894351866f131e158c2f08969129a149c29984230842257c86c8473076a255204dc09301220de41774099812a024c303401582aa029404d8151277e176404c801501b6036407a4155802a026406d80d9012a02442b0866f0bb203d611b838a8137026c9b980a582aa005439980dd01b200ac00c858b0fbe05fc05285370b260f746b2894c814b25fc07a80a482ff13ac298852a82ab026400a80db01b2023c048851f26e61f7c6818d55033e492443a40f5a732263c2f0894d098610aa052c95f12fe00ac00c83df12aa0ed46e4409b8132005404a80930122026c6a28d891a52362c2a480f48137026c00a809901b60364052838b012a0c846d440a5802a026439980a501eb036c06c838b012a024419083290bb219bc2b1868f12d102961cb848501b6036404883eb0ec644bc1c5830f0652474c6a185491af5026e3998d3b012a34d41cb80911a46122c2a4808f19de029421c843308ae117404d95431a610296245908d0ed9026e04a8d35011e33bc015801908ae117469883db0d860f7a04cc0150e6601a404a808f010a00ac00c809301220294106938912f2055477c809b1a4633bc6948d3b1a6a1524155848b072e03d469b80990866115c22e868d1a6210741ed4099855615241a087710ede1dcc393914f0dd2261c0bf8099001e099207ac06901ea45220aac20d271225e406e80d9012a02443ef8e9711e605547e38093012a36240478cf5005600645a2868d07ba164c49b8d8482ab1f7c74b8095011e00ac00c8091068233c46a88155168a1a341ee85931a9a24de2398d65126d23ce3ef80dd01b202540488fc71d2e02540158019012602445a2868d07ba15842c986731aca0d5c47947df81ba0364991858a81370834347938912f2023c01380930122026c6828d571b160d0415587df0eba45cc3809319264a359c0cd81a1235e347a3efc0951bc20e5c24283ea813706fc04a802b0032024c048848b013635446c4834105561f7c1f583e907260fe46e28cb307b91f7e04a80931b12023c680848b00d202143ae916922e645bc98c80f31ac609146cc409b811e02443ef875d0e02342404d8cf10682045c4c34d098fbe1d843ca90e3091606fc04980911a8a045c2a489531a2e0dd42b6409b8fbe45a424581bf00d2037406d808501220aac04d916f01e603d46a38d53047e487c2ed4979812a023c0428093012233ec6dc8d4b1b0625e4697809b1b7d25e604a8db9011e33ec015801902aa2d14a7a868d07ba164c6b28db508e624de22e893682ab025406e80d901223f1a04dc1b9022e0e5c24285491afa1f7c9ab875d0ec21c043b590e3130e05f4219815904c2098c04d809d02a9083619c88ea814b00543998095012602444c980a505de241c11b892f06da36e46c18d6f090a0e5c8b39170814b029400a89930e66239c4978371012a36e41cb84850126360c0478cfb07d61d743b18713225e45c46b7823b047e357c6e7804103de0832052c015132623ac473892f06e2368a00ac733111e005405248eb846e17643d9c67106551ade0f089788d5f0aa40f880410d6d029639e80a50d1e0cec45e88c70bc247cc45740a592fe2624466898f0bc224bc357833501491abe0488359120e01a404a808f010a024c473938906d233ec6dc8d4b1a5e360c2428397022e097c13183e3112e1d7410c86af0082357a052c0db019e08dc1af82e104a9005644780150d1e262404a80931b0236a405285ef1b65029600a80951b5202446a4868f0d464ef46d78968802b1ccc05287b30d2e01a406d80d901260244475801506720e0c684833f047608fc69586a31a8235146bf8d8f03620a9c6ad4d4183de35046b58d5d03620ab46adc643269134ae00780911a2e07bc6a089831acd345e04980911a8a362c4c1c7df23ae261a475cd09047e023c07880fd19ed00563d98397090a01a406c808f004e024c04888eb1a8a33d468b80150d46176c6c7823b1ab608fc02081651afe34a41538046802b024c3d988eb0122351468b808f19ea0e5c242806901b2009c9f089830476356c0208165002a34a268bc30f063e0c842ed8d290d46045c6be8d8a91d71ecc1cb848511d634262ed86251307036c06c80cf003200a419d833907060d6c17093e891d701a406d80d9011e009c0498091063e08ec1c1823f02ca0a744758d4719ee35746958041002b045c00a804691d7023c475827f04fa33ca475c33f101621fc0ea828e8f67036c06c8095011e024c6808d890f6623ac18f823b1ac608fc02081ef05020e0c14e8d99067e202c43f81d71305) (ReplayFast.packedGroup 6 0x10c412f92da8bcf075c41c441d84be179a177c0931f6105f610680270032024c0a38fb10d5d02761068027003254e404e81470d5d027604e9539041a0d7c0be8609100e2194437843105de024c04a835f109e54e4437835910b6097c00a8677019e006420e808310c636243e6840d081641a2304c6091016075c43f460986b2182435b881b03ae23ba35bc25f107a075c492460986b2179c41381d71225179e04a808f0126024404f8e4f1c5210c40ba88fe82fb20b443381d712350276a9c820d004e00640a486af06b20d7c04e8867110e05f449a409d841a006401381490d5e0d6406c809501260274403885b10ca21bc427843104be3ae40b38f0f1fde0cd40b2409d86b2023c04889350bce182404e895b12a223fc4488133013e05d46fb409d86b2027421888828d5f22dc42b88b1118210c42f3420d802a1a0c0478027003202449cc86af10ae051c16686b7117a0f842a284c504191ade00a80950bc622bc89188b5271a4e42357c095011e11d49cc84c50d5e1adc41181d910c51ade00a9399098a1abc2f1904910da076441c42cd859a53c2357c0151282178c824896e8c13024c416882708623ec441e45e7812a023c04891f10bce068c71945e7812a023c04891f11d4110761e5930327450f861e7882086f3005446385df0bca22f479b88ae869300544b385df12c1098629e85108433198c9d34155802a24842ef892a808f3a5c013801927d5005600a804702a9083604a808f078e11ca07ac0dd1f05005634780150032023c04881ad004e1a3429a93e4802b3bdc9fe8019004e052407a80cf01060054023808f0052083410c863f0d1a1a3c28c833b271a0f8432a85d30b9a094433a82f906b621e411185b70bce1eac8a591711d6209fc6fd421981b2009c0b280cf01ba1374a068019004e05240678083011e02449c6821904c2382c7518e8f23950986206890f1046075c4314219811e02446868ced1a1e346c0cf864710e5083600a80db01b208341c583830d1a4cac28c8348841b011c00c8027029203d40678083281a4e341f080d902ca00ac00a82190d1a0b6c347851d048a1824a0f83dd083a208490d83790ebe083210cc0470032009c0a480f5019e020ca06938d07c203640b2802b002a036c047802905c20d6c17c868f047e091434685190a3a19d435486090b4a08641ee82650d6d086606d80d9071202444d282191d36229c357836d1035086610c82608c13025404780911a3234346768d0b1a3e344c24380f1033e019408b8dee87c324d440382ef90be07844354261833e216a12dc3b507c103d61f9801480e70a0413f8ea8808f4c8c0238609112e03d49cc895501263ec44c4890704be01cc4b4843128a2241c49780db01b20254049899307120db47fc409b828e4e82039c0911d0d011e4c780dd01b60364067808f012224bc91b898900e6011c4c9863d07124924306835b10ea225c17082cb1cbe067c7b84047808e48dc4c4892f131e036c06780950126026c483826104b600541f982ee8d4319e4896460986be2332177c2ef002909869c98969008e026c4838015246e26244c7826119fe0bbe4a685e1236625fc2e68e7884c324bc4c780db019e024c048889705c20b2c12f8f5102ea21d41b088cc80e7011c91b892f01260244177890724aa01ca12dc89705c20b2c12f8fe680e726244c780dd01b6025404889930c7a18341b68ce720c23e14887860d01221a842a48e8712d1011e47380732a7209744bf860b0c5e19e4023899280e7263c00a80db019e0fcc4a685e112fe169473c8897125e0b84165807324aa31041b3895f0cf64cda039c92f1312239c4c780dd01b603644c9863d071618341b89016808f5124497401584c250341308359002a01cc0478093120e1ca4473804706be225c3b6892f06d209744c4825f04b6392a12ec0950126182212dc03701de02540498ff9250e3fda023c01500e60984394835906be4e24473890700c6036c0678095011e024c04888970eda24bc1b4876f131e0b841658f671fca404472c90131e2a097412d8485072e03bc01b80468edf182c0498fb10c4a26244c9825f2a12464c7a3472986b2241c19a823706be176c2ec825504a6225c305859f0b5a0b241058989050a097ca4b872884c3005413088cc88cf027c233473382d63c6a393c1691d851abe039816d1d05098604780270032024413081ad1dee0532219c405100109863468019004e051c047809110ae029c20282610a76208a130c40503ae14ec487421984320d041304219812624d410c8e8484c3023c9b38e89043305ac4034173890a4eea0b8c17102e6450a0bec8f704be258a04ec25f11ee10c447a4015813a425400a409d802a0274a0f823922e9029e44a8e9e813b005404e80db01b20e0c1ac82191199029669980a519e609f467b40a584fe0a046ae409d802a54e404a808f010a024c04880a50d5e200c4738989125e1c9c9c4890708660da46a58d8319f636e46c98d2f04c2097c13180f3090a0e5c0dc8117014e03348a18431229e02740be4727aa72023c049835b0e4e225ca0f823b1b0233e413f8d908d5f086400a4433812602446c38d731a9d08662d285d92506507a0a9c23b22e902968ba823d283d005600a80a501b2009c0b28433108e239c04a808f012602443b782190592091c120824b1112))) (q (q (ReplayFast.packedGroup 6 0x18c158871d0f3e0014802422d80e20054075931f053e0b0c15c8dfd1bf637fc04581f1045603e4648871f045a1d3420692231c1617bc45b8e0881f70ac423d849f0926126430c8e0f1c16382420680fb0f5a15a425c45e9817a4a1c01d896086df12bc0f4836f219d0e4e70283930bd1243e120890f1bfd23fe1218e008203384c322848302020a7c4378df500ca06fc4738dfb057a37f49ad87970c321a6415648e7837e019418988b522de1acc38c800f045d22d6004800b22c522563228101053e0b0c15f8dfb1bfa22d46fc917121ce23fa37cc29f056e0ae46fd8e0303e20c4c11786f912a51b2e709844f891a123c70382ad92be383a133c08b0ba6381c0348e1101da035c06980d5019e099c676810b12ae382c6ff847f0c8e0a8413e9121036e383c4738e0c84cf07bc10585d31c0e384407680d70076101403c92870d921b2c3688e090e420ab438987371bfe0a8413e8267041e0b4c2f682650c8e0e6c7058469089d0ab60868e0b055a11fc2418e070fe7174c70942ad821a382c01d82ad1b36381a156c0ed00c6022c2e98e13055a1fcc3cf8df5036e22524b7c16b02ca37d24b3c2a104fa47f48cb4963882e38324b0ce01047637e24afc51d1c1925762f6827892b722c46fc4959801e08aa4abc06b021203aa4a8c4031c16164c7064941867e066c0c8493785460aa46ff91d11bf924d61cf931a91cf06cc473492b88023842492c0fb00f124866ff891b84963802489c1010c8e12e2487c00d1c2123fe13e82d286470c8c70048fd891a0fa22f4ce0504ca0ff498a91bb0bd123de2f7935691eb0c7c70048f381163f72477cdfd261e37da473c51f1be922d647388b491d7004c5fd48e782020ac420194f891bf3814463c469254122be00a8e108f5f11a4702422da2e21c7c3a6822d0bda17bc70488af21d908b61b386430546488c309848f0d2e383c0e787af03e237f415f88c7045a0c3c1c547af8c860a8c668822b0e3e1ebc88985ea918f1c7c3d791790bd522f632182a3117a022c044800b1bfa37dc874822b06aa0afc13d871f04ea1d342f68614917b0a8c38e909703e237e445cc2931bf922be0d881b7115d22de24c80710c860a8c98f8dfd03e245c4874871f229609f43a686c91bf218542f6902108d2381494088b599da22c61248e00915f383c2ab8df6914337d444ac5251c1d1eb6046847d0dbd0dce917822a801b22546d28401054e1914080847f00d2334400683e30ec645a43d687970efe17a42f58d790c3212e4a1287e30fea1ec4945916f06e615a4866400d8c8a0a9c080840108fe01a400683e90ec645a43d687970efe45bc2f5861909720dcc2b49178912b100423f873522d20fa2443c887112308ec7004887a93637e2441c51f1c1921fe351838a90f311fc2468e0b1c26436c351912b099649c2439c1b1296e37da437c5211c1921b600a86410c86382c6ff82b90f9d21ae1c9848d07d5219e1a5836321e5219616f865b0216095a2cdc537099a166a431cbcf187e0da4606485f90be2e641ba8be090bf0dc41b68b8c90b7146433a484f909e2ae4562837515a1213e55b8ac306d22b22421c80113c227b2400c80113ad20f65c893f088bf03dc8bf445d88ba0a0413e8e1a88bb385c13f8f0288b31164773845d1c15116622f84591c1120e62bd9258904f071c095480b87360f72401c61d299920064e589cc8fbf473c526476f8d1a1dbc28e89568ee33b440b38f2e8edf1a3c30e90f48ebf049c0c8472982164ac235bc37129311abe5de8c0506d230aa304d4bb0bcf188c32a441da61220ba1bcc10900a2020a1a4c4031a29083697983d682fb1a349bd861f2a561a9432985650b2646a20aac677219d027611b825481330b941b4935e808f02643378d38802b023c04881552a72005404e817d116e230402381ad10ae169449a8e7904be21e204ec09d06b20d8442d820d11dd0276450835d10ae10744534015804e00642a3801502fa2284771809c802b151c00a817d013b023c04881ad02aa54e404e83790d5d05f68248154802b02740be8015118e0d84439401582fa055400a8027003217949f58349273e22ba1a4c14310c60bbe10f83cb23ed05f6096833f02aa005433b80270032066c0ba814702920d7c1f087cd0e1206940be8827013e202a0bec3e10a8e54e40eb817d06be21fa0aac09d002a0bbc2ef834910e60554421434986c21822177c09d0bce0d2430480150cee023c04886b710da06b4096814326de0bba35bc09d107205560eb81548a03138c09985008bcf027400a808f0122011c0d681550d6e177c2f3886c8d6f023c0488047035a210c0eb88728c13027400a88c70bbe22f2177c01512ba177c4ac409d813a0d840478091013a06b402380150cee009c00c88b706c6053443c835d1142229c17788c104be1f243f187b70dee42a444e8609117a0f8445890c10c164992304c2ef1182005404a85e3271622bc89188b0883b075c408420d86b21ada04ed373013905f6492891b12261074477409d841a02740be82ef0c120d7c1ac80150cee1f243db887f124a246c4898921271623ba304c20d013a05f41778359002a19dc1af86090f921edc39481d710151ca63af87290bcd1d7e0eb88268e531d7c39481d710791d7e0eb882c8e534e2c35bc1d710351826433885b10da2194437884f0b42) (ReplayFast.packedGroup 6 0xd2c31880eb1c2218742b58e07018e044405e85fb236a33b22fdc2430482042c0408dff1c165354323840113f102f6013829f0042004413384b91c2618c40758e110ad6381c06580bd0dfa438c3b286cf00f610041f4407b9c16042c676816b080a01ea2b5c34b0ba6384c25cc4b90695099e1a582671c2612e615389ca84cf099c2508e07093a38241cb84a31c1e125c705834b01960444017801b0042009c708840107c61d7438084b9067e0bd44c384b5025237da25cc2670c72127470484a31c1e1284703834b053e0444016801104f237f41558e03071a2b341878d7d1be9099e1a5829f0042009c016801101d612e413c8dfd04ce258225cc02700420d2c017801b05ea13dc25ac5cf0ce90d2e6fd82af0552380c6fe834b1bf6004414f82af1c060aa46fe82b11c2600b413c85fb28f60e0a241c2b11c26004424b8936875717ec33a41f3853e12042b2801103e60c848c38df70222048c27b85211c0e19d420183ab1c121524a54875d0ec21c043ca89870ada0cfc34b838c8757461c01781f3075637fc2278e13056208fc6fd444f893a17e49a843ab854e0a8470983ab1bf90b560e188730642380a07dc2b104561c7c3c0874d01f50a36241848d0912382c7038e09012a1f3a113c2a301fa06cc0f6822b0e3644bc3ca851d1c1e1204482858f11e602346fe8e090bfa43b42a3856a83d70aec8c540df8216020a008c1eb19da00441fc80df1c16034c04180511c0a101c70841eb8022037c70580f9881a3842008c0df1c1603e42408e0f002206be4af8e0681f338341468ced0022381c20d80df1c16113c70181cf1c1e163c07f82d501f237ec0d780d32682020c6fc805103da381438e82b11c26384411381ea889f0044703844f08b321bc6fa444f81f237ec06f8e0b01fe0b540d782af23cd0b5606f8e0b01fe03e46fd8089018237dc0e281c71bea239c701428d81be382c07f80f91bf60a340448001001237dc0e281c71bea380c0b5880f24d50a3606f8e0b01fe03e46fd81af19a20b5436f8e0f055e0a8c2c78e03089e01ec3678711219e07a2132c41b1c19089e0088e07074203e46fd82af0552380c6fe81c7039e0eaa0f5c0df1c1603e46fd8067035e03947048459072a12d43bf877d0ef61d643b5879f044e10d415482a31bf217b46fe8dff03f20a34139401181f237ec0088df50396380c15780df1c1603fc0f58ced0423100c23f86ac83d703e46fd806701be382c0088df501fe11fc0e28df7011206bc0e58e03055e45bc8b480d303d6020c0288e0507f648220f5c0df1c1611fc0088df5038a37dc04481af01f237ec03380ff0396380c157916f22d238341fc842124123812008c0df1c1603fc23f80f91bf6019c0d781eb1c06071c6fb8089002208368b7916912560fa2008c0f91bf60a8c6ff80df1c1611fc07f8011041907ae06f8e0b08fe03fc07c8dfb055e239a06fc1eb1bfe037c106c91b19d907ae06f8ced1162037c676841f1c22099407c8dfb1bf207b41518e05009208ac38b87130421056687187ca81bf384407b81eb01f237ec0d780df1c0e101461c82af1c06113c0ac913500f5037e07c8dfb05aa383c0f581af041a382404680df1c1a113c7018d9f0e3212e42908df489730abc189822f001e1aca227c1cb082f05ac6fa40df92c60834704808d01f237ec16a8e0f03d606bc06f80d90972384c7068417234e46ac03a8e051bf200d400283990a32173433a871d19220bd41548dff268a37f220bc08d01f237ec03381af01ce034c36486cf0d9a454c37f934f0e22367c15482a31c0637fc0e581c712f219446fa8df709ba4c742a4858d03021cfc0f4420d92c60e8407c8dfb05aa039c072820d1c0a00f420580790d92452c8b88dfd082e43b49a884f3031a4d7413c44178b5a17f42eb420d88d240f481093a10b5a08320f5c0e701a602fc2278e1305aa383c24584871c0e38241d081eb07f2102c7028469207a4eac26c41eb889e384c05f82d51c1e122c70381eb0d92121c70483a100f2383401a803d082e3814234930b20790b5607c8dfb035e07340e78df510a6380a0f5d14b0dfe454c06580f91bf645c41158dfd03d6003c16a87cb1be90b560d780e701ca07140e68df71c1e121c70483a10bfa0a9613c8455067e490207cc9cd01f206bc0b58e0d01ee37d470081cb038a073411d823f1c0637dc7078e111bf237fc1528089007614847038405091646da07cc9cb01fa0b540d780e51c02090c11d8ced1c2237e403180f9116e1b447078737156e380c152934f1c120e3c3ff915f056637f413d8e1303fe53ea55bc2d522a605660d781cb038e37d498e815885ab1b2407c89cc85670a9c16a40f99c22272c07c807b080a383470385d31c2614841598df492f3072c0e389791be922de0e788b695531e543b049e1891a123c703897f8a3a383a159c97f056605ac4e6c8ff19d925fe47f8ced02d625fa4e5c5691bfd25fe45b8e10856723fc0e78e0f091e071c6fb8ced01ee0acca1048b78ad222da4bcd1611bed22de45b8e1301ca37fc4a9cced1c060e3c15280f7112237e401d8deb04f609f46fe81ff0ba609cc70385fd250e382245bcced01ee380c2b48dff0c861fb439a88910d9a46ac6fc4569847e380216ac64305a90ace67680bd05660a9c7018dff0396071c6fa931d02d608e46748df88973)) (q (ReplayFast.packedGroup 6 0x9a61348dff09ee04846fa81111c1a147470781c102ba438c0b580fd024237d405e8ddf1bf60d2c2e981271c2637dc247942084d309947058021004e00441d5810d03d61b2a132c2ad01fe13dc0908df5017a04440e084810d66022445a8df71bf6049c1a54005886e438c367826519da00146fd828d1bfe383420982691c090a3600883ab056e0a343f9400584ca33b421b90e30d9e1bec89783f9017a15ac0028dff017e0eaa002c3f9017a001403c456ba7960016002822e886f04846fa8437097307041564437824237d4088815c875704846fa811107560adc15c82b51bf6380c6fe924511c90eae0908df5017a04440108027002203ac3e7895701da382c676816b0366055c8ab90e300021b3c07c8076854b15a46fd4279893e126470785491c1109a69408e1084cf1c0c38c81f1024b0c4c1174121817a04440178121024604946fb808904ce09e41528e1305760b1c16082c51bfe380c6fe8dfb01fa0d0403382691c0e1494707875d1c12261c243914684d3099c1528e13058a37ec1608dfd03e202f41158267054a384c1628dfb00ce04846fb82c71c060b046fe834103e20aec6ff80fd04f203a404480bd022200bc38b871922e61c048b78269030212142f683aa854b099c1528dff056a0adc6fe8dfb086e1c5c8b84437824237dc13382a51bfe0ae470182b51bfa0d0415b8dfb03e209e407480bd022200bc8b9870104d206042f685ef0757151c22a8e08854b0a941cac86f1c0d0a961528dfb072a33b403181211bee099c1618e0301fa09e404480bd091a1b9c39b838f01fa0acc7084395824237dc13382a51bf60b0c70182bd1bfa0d04701838f01fa1c8c11e8df8854b03f44418e0f091e09e403381211bee022405e86cc8027004c5fd4279824237dc0de843484cf0e5470985fb024237dc0d884371c120e5470980270042004413c80eb01da099c6fd8067011202f4088802f005a0334373914f0f2e0eac479861b1bfa17b415243ab824237dc0d8869704ce37ec03381211bee022405e80270042004413c80eb01da03348a784371c120eac701812502460444017915111e60c3c6fe838d067e06042a384550bfe19d2009c01307d510de1ca8e13004e0084008827901d603b41338dfb00ce04846fb8089017a04440168489086e1a5c0d880cd0dce220c479914f0f2e383c6fe89870972186a21bc3951c2612240138021002209e407580ed0756380c1338dfb00ce04846fb8089024602f408884371c0e0584877838d1c1e0cfc0de9147130d0e5600883ab1c060e540b0838a886f009c010801104f203ac07683ab1c06099c6fd81211bee02f40888485086a019c04481bd22a20334187914f071a0cfc4c34395804e0084008827901d603b41d58e0304ce37ec03381211bee02240928123017a00bc34b86a30cea383c0de83951c12121c2a480cd0f2a15b21cac5f90ec109e61338dfb086e09e46fe81f108f604846fb8089017a0e54703849f1c1e06f438e43958ad6382c1338dfb086e09e46fe847b00ce04846fb8089017a0e5470984a3093a383c70481bd125647721cac1f108f604846fb80bd00362fec38f88f30eca06f41ca8e0f072e126c704456b886e09e46fe847b04ce37ec0908df7017a125470781bd11e510de13386fd086d10e607b8cec886f03fc70584930bb509e61d58e0304f23804190887284f311ec1338dfb00ce04846fb8089017a006c06686e722de1ba48a7912f22d21dcc2b58e1304f212642488e071c1623ac1cac47b01ae0f8c3df83f9010633b213cc1211bee022405e847b04ce37ec03380cd229e1ba43b9856b022200b4704839504f20cfc4c384359106383a1cace091c2611ec04480bd00ce1ba43b9916f22d21b9c3cb85ed25a20e542a48e0f093e12547038e0b072e18541f184ad08690e5623d802f003610e421b8397072a115c7038e0507b6104c706456b88f6044401684a1094612747038e0f1c1215244c383970ad50eae1338dfb00ce04846fb8089017a044401681bb0dbe1bf438d914f075611ec25084a3093a1ba47038e0f1c121dcc2a48987072e0d043ac843887571c6c8a786df0dfa04846fb82671bf60494091802d24c6381c3bd83ab1bf91dee0dd80bd022200bc0f8834111e645c40c084850e2e151c704917308aa17b413443ab875630b23b0c55d08a91d7622786748e37048c09286df024237dc0dd8089017a099c6fd80670dfa033438d802d24c6381c2428e0922e237f42fe8c2c8dfb0084013801101da03fc07584971c151b7e0908df70042009c0088e130dbe03b407f80eb1c16124c24a84911c0e383c70485490df91d662f68c2d1bf91bf69a98aa90fcd1b7e70981211bee06ec1338dfb00ce022405e85fb0d9b45bc8b4886f1c0e194650d83ea8bf7048c090848f091a383c8778e0684cf0c8c092812304ce381c1a5c5d10ce9099e0928123096a384c0908df7017a0d2c47f8ced04ce1234088802d01fe382c24884951c12383c70883970a9210141f188f70eba37f4380876b130e15ae21c84b9867e2572133c8ff04ce33b21a5c125024612d47098021004e0044075834b19da243c0858e0a8697009c010801101d603b40928123024237dc05e8267896a384c24680891c221014439916c817b0d2c25c8e13017a37d40918125096902f6013829f0042004413384b91c26) (q (ReplayFast.packedGroup 6 0x239c6fc830f1c06089c132415b8a3a381a094c58f0869048619f837681c30c3c0ad40df836e4d3a05fc10d03d502ee676816b017e032406580bb00de37ec06f8e031ae20c3c11440df817e032403780bd99d637ea05dc8af002202ec15d91e2817733b46ff80bd1bf602ec676801302d6254c70840bb99da02f46fd80130d46037c05d81f51c1212140d740bb80221a8c009931d1bee02ec19f88f50719037e0a8847b0022164c25d85d31c0e121470491ad0a5502f600980110f8e407c187887f1c0502ee06487d70a8e03843e54013858a0b1c6fd901f1c05001601780051c0e004c6fb8127025202ec23d848d091612147098e0f1c12155c22a85f90ce902ee05d820d1c1e099c1348dfb000a381c0908df5017a06cc03d40bb84d237ec0028e07024237d405e82b301760adc70988e71c060ae415f8dff1bfa22548b88e0b0e3e1d949a9886b1c12434470240bb81d209a46fd820d1c1e04846fa8111017603fc07e8e0b1bfe037c15a815d248a37f215bc2691bf604846fa80bd02220b1c1608e031bfa06fc18991da856709a46fd820d1c1e004c6fb81211bea02f408885571c12023415982b71c260b1c70181bf237d0ade15980131bee083470785571c12151c1348dfb000a381c0908df5017a239c9ab8e030bde0afc6fe42b381d2083470781211bea044405d80ff01fa382c6ff80df05760ad40ae8e131bfa1bd43b582b284d309a415e8dfd011602f415b8dff01fa04846fa80650586380c0df916f22b6044489d87cb29aa090c67642b3802637dc0028e070a8e155c3f58e0884d3004c6fb8129024e09a425a8e1284d309a41598ced000a221c70342b3800a243c7034269841a383c13381211bea008401380111c16125407581b3021633b40b5820d1c1e004c6fb80051c0e04846fa80bd022244ec371808d07fe3824702855721a1099e0108027002203b407f80eb092a382a132c6a5231d08361068dfb024237d40e080051c0e02f42b48dff1c0203f4121823b04ca33b46fc803b00f21b4c8db876527ed09961218e11080a33b2106c20d1bfe001470381211bea02f4700826701ee0992133c1c100f509961258cec841b03f40908df50382001470380bd00f74a2454b83ea8027001470381211bea019405e8089037201ec6fd82671bfe03f40098e0f09161ba43b28650802709947018027004201ec0028e070026121470488790bb1004e0098e1304ca380c351802704ce37fc1068021002204840b7802f003609a4187838d05ea5282134c08900f637ec0908df50372099c6ff80fd017a4542132c26704ca37fa133c0131c2604846fa8089000a381c05e8021004e004415d86fd04ce03ac4ab810d19da382c0b5847f2279099e0098e13024237d40dc8089000a381c03280bd08f6127424b86e91c12382c3b2839712560f8a132c20d01fa01ec6fd81211bea1f840028e07024237d40108027002211ec23f80eb1c16042c80f8cec841b03f40098e1300f637ec0908df50372001470380bd022200bc00880e9058e0b047018dfd06260d0413382b30302122c242847f0a8e383c7048e0b08aa18dc8c484f72305004e03d8dfb024237d40dc80051c0e02f42468013041a37fc07e82690626104c701420d802604846fa82b50df237f2009c0051c0e01ec6fd81211bea044401080270022099400980ed01fe08340758e0b062612542488e031c1e38248fe898280270014703848d00f637ec0908df50372022403280bd0dce1ba48978765002509a60028e07091a0aca132c0051c0e123403d8dfb024237d40dc8089017a0c3c8a8820d800a381c0908df502220084013801101da03fc0758e0b092a12447078d7d1c1101ee0b78121000a09941068e0b02de09a4161834b024237d40dc80051c0e044401080270022125c70880eb00f6042c36486f319d908360b7826905860d2c0908df5037202240028e0700ca02f423f820c8697001409086fd04c909a61348e10856704846fa80890372044405e86b284d305bc0028e07024237d4010802700220994162826908f611fc0758e0b021a042c6ff8ced02d6254a134c121000a05bc13282c50dfa04846fa81b90112001470380bd1c02090c8d88cec84cb470c2ea866f025500160908df500ca02f4002826904ca37ec2e98e131c220d2c6fb8089037212e437387370f2e10dc70185691bfe190c15983710c3110de0908df500ca09a41328dfb069637dc0dc80bd011238442e98e13046a1744002830f005e006c0108027005a00444368ef3086d12e61328dfb046a0084013801101da03fc07584931c1510de1c686970d4a186424f874d01d603b4374434b824e04a41a54265824237d425c802f004e008400d81211bea00141898e03017a09a4209830f002209946ff838305ea1f3c70580ff11e637f498794a084cb10dc2e680bd04d204846fa80050626380c209830f005e006c0108027005a0044132443781fa09a40908df5000a0c4c7018e13117a3842209c2b9057e37fc6fe83ab81fa23ca146c8ff1bf509a6002830f024237d4017801b0042009c01680111c1a278470985d30b9a37ec1898e03058e0996779838281bf04846fa8021004e004491d810d1c06471c1898dfa800b04846fa80bd0222001423d849f0932124c7078e091c16070404680ff0d65001600d800504ca382c13480df19d9) (ReplayFast.packedGroup 6 0xc22007c00d1bea001c076804f19da380c0df816b017a272c00380ed009e33b4031800d1bea380c0df807722de1c648ad80131bf60c4c092800f11c9004e009800d1bea380c0df804f19da018c00380ed00ee1e7c364803d1c0a01e401a803b1bf207dc00380d1019e013c6768005006639441cc8e091c0e449c7084079802600346fa8e03037e013c6768063000e03b403b8005002225bc88f403d809e33b401e807880ef004c701800d1bea000400580771bf201e4364914b024a22446fd4079800e03b40278ced000a00444b7807480ef013c6768009001a37d400380ed02d633a2009c00d1bea380c0df800701da03440278ced000a0c3c0098dfb00f2022c04680091bfa38240ff80771c0a53146fc816b02ae44d48d5407780f20024000830f001a37d40df800701da013c676807b1bfe0434705840902d64d8c03b407b80f202246fb8009061e00346fa81bf009e33b4002801102d60e3c0ab81e50df6066c3a5812080f30c3c0068df5037e001c076804f19da018c3cf916f0d921c2c8ad807b00f2070c702407b801a37d40df800701da013c6768063000a0044705810d1bfe45841c792791bee250422f4079801a37d40df804f19da001c07680d1019e0014700831d00f237e401d80f9236d01e60fb8934802700346fa8e03037e001c076804f19da33ac0278ced082e003600682a5000e00340868e0b009e33b470685210a3e381c707847f036e004c1578e0103e6380a006c3951bfe00346fd84350546122c0db8013800e03b403d400d800a00441918164800f001c703800d0026127c05f8e0e802701e4701800d0026001c7038071009e33b400880fb1bea06e40e08df71c1e024486d81291c2501e60068007035e381a006c1eb1bfa024c0ad8e0b0026001c703807100f200346fd82a3009e33b407e8063002206048b7808d1c121264080418183d637f4049815b1c16001c703807100f200440c08101a63e03ac70182c10201060638c804f19da018c03c80fd002600346fd82a3000e381c24c8e09011a1b8438080e903d637f400881f51c06083434b838b25820c3c19f8355045e37dc00782790301083603c800d1bf60a8c07e804f19da018c00980071c0e1264704808d0dd21d340ad8e0b0942384c322912104f603a40f58dfd0c2e38342f685192a3907d603c800d1bf60a8c07e804f19da018c0038e070932382424f8e0f269e1cc40ad8e0b0942384c32287ec83d7004c03c800d1bf60a8c1d541c3807a1024492415b8026001c703807100f200346fd82a301fa0044249815b1c22005407582c11bfa23cc0ad80071c0e01c424980111c22005407582c71c0606be0df81c31141056e00680071c0e01e4709815b1c06004c6fd82a301fa239c22c415b800e381c2498013009e33b40088129845a3842009ce0d01f637d40038e0700e201e40278ced0022278470981291c1e12042438e0b1c12004c8ae4129800e056a07dc395000f03ec064800681f7013c676807901fa00346fd82a3035e3842003c12900da03ec242848b1c12001c70740fb80f200347318dfa800f03ec7058495009e33b4008915d000e0fe41ff89510f5e135a003c079001a37ec151804f19da03f4a7c8e13058237f48b8871f22961d9436483e7000e4f2a094c0fb1c1601e40068dfb0546013c67680fd1bea04a47098e11035e122c05d41bda83637ca094c079001a37ec15180fd091a01ea05dc0bb1c1d03ee03c800d1bf60a8c0278ced01fa0842006c23500de00440068e0b22ba382409480fb1c0d04a60068e0b00de0044249812881f70034705806f002203ec7078495025322bc07540fb801a382c0378e1100f2013c6768011002a03ac24b8e13054e449c05fc0bf1c01003603780111c2200540758e11001a0fdc703400d809e33b420680790c8e003470984a3093a383c70483e522d21dfc3f740bf85aa07046fa40799bfe38440278ced017e01bc03880f71bf6381c2028e01048a37e40f6803b00f21b243ad914b0456032c1f440bf817e384c00a804f002204a46fd85db01f647340758dfd08720ae404591711c061c64706851d13c2367c7074129802a013c6768011238e0fdc70382391bf203dc0278ced080a00ec23d91d881f70ac400a804f19da0044074847b025206bc70387cf093e12647058e0f1c12190420687ad01f606f40e181f11bee380c6fe8355268a07b46fc41af880a1ab2094c04f087102fe00a804f19da004405f82bb1c1603ac07f847b094212742518e071c12383c1f2808d0ec645a48979287007637e411c8dfb1b3e45c445c8e02809f24844588e11035e384c00a806b009e382c08580110252124c0758df9051a3844321829f01fa07b411590e90e3209f439a8dfd0fda0afc70141af9c220054035804f1c16042c00881ae824304840c84129809e382c0858e11002a01ac00881291c2606be24b80eb058a0b041638dfb1bfa380c8b887190e6a1ffc4ad41299c0e013c7058e110c8622c420f8392809f0a34708804f1bea04a41ca82a308fe1004489877f22d21c64913404f854603f470881b3009e381c23f84011871013e0d982a300ce384432380fd009e38340d786e70e6e1fb47018e01117a092470982271bf106be240897e809f38340468e09074202246fb808b1bfa030c0d982a301fa384400a806b000a147428c804f116a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c8c72685cd23362c9a2e6c1d90b0b07744da457383c228e22b6cf511e963bd43e38d448ad70774594449989e616043e884990ad649cc995852e8ad713cc2c087d124e614a22b4c1e1187514ae35481c703e5145676181671e350eae1d58c331522075c50a450f942e27a40ee89a0897332ec71b8a9e8943266453281e114ed126627985810fa21aa433a81c70ebd124e2b78598891b147c93982dc8917217c43144878ade165a241c61f2a6d120659481e1138111fe7ed8a9888f7161c997446f8ce219cc9ae8e3f29ee175a236c127032d113e1ba9108874b0e94227434988020d22232c4412a750fae1f5873c873b06ec1ce41eb865207aa006c10d0019117e351950688bb16b4a86445989224bf221cc4230e5110de04394d8838b13aca854199838a066221ac10708dd105e33d908a882719ec336404387f6010a208c4a31c610fae9ce942e87d316148cf42f185e2408a02cc05922150f9e02b839b08da0f6a1f2c55721bd0f8e0a0813b07710f461cc8410878b4f84a91873c87570eac0ec81e114d10eae4cf89e6872b19dc3f493690f4a19849eb41938bc6064a1c9c5912232152a18ec385205d0c661e784b70b8619bc2d585131f863f82071c9c301c62db40f08b2a8627159c3fd4193a7a63c720a9c153283d038e0718192845305d418c40e384520c4c0718b7d0cee08a42b286971d8a177c5ba831d15662cac99b91051e661fd4a989264871b128c31e43778b4a4b5218ecb7d0bbe0c721b7c3f31e990b5e2ef8ec4845308a4a2682d686ab19ec9d4434b9e624f3a191cf390f0a19ec3f442298b2e08a495285970d4a182c0718b7d0a6e4bc467e868a863b4d345ba42298a722dfa071c0e327c208a216bd09316fd08a68498193a6462dfa071c57901c615bc5b140e391820c7426088bf03260b5c2638b4b099a2cf40718b57075e4c8c5bf8565105e1e0c859857717023b4ca084193863a131c5a580e316ae13342529323156615dc59e83af16fe19dc5c08e8b279e2dd40c18a4681c70c742668b3d098e164c9918b7f0ade15dc2bc93a109d62e04287867d0752064c071846516e9064e9918b7f063a131c5a58b630b26130425286770aca22fc4608a4703264f3c559835b05ae2c640ba8f6d04520e3c595431d8ca6182c9918b7f0cee15942bb926717010c4e2bb8b8086130f5c1ee805708e90b563998da285a752bc22480eb0587160ca4e428b813e42f414542bd8c5e49fa15bc6790cf6316214ec29d06b653da159c5a7260a060a158c60d1df64f62157c7c10c910836106845d1c310ab6295811928c50aa602d850d21e20532152c67b25890a362c0827d89e64b3a13cc04f0cde2b82134d1f50c0d099e2f085df190109968ff8c5d0762320a117c16b1a0508b62bd822b8c721a92114d0cd044f1fd43a0878f2229032624d80c884233b3c7608e911a3a407c75941918322065c0e4855a841b025c22e8f0105063c220ffc01d005a052209fc02d00624dd488183dc827304fc09c83b883ef016c91441f5a90244020f9d20b0d5107ae0e582c3070507961b483751841070e07e838f06821c8a0b9c08d02e5070608f8f58837f17cc9c183428327046c0c941afa91619d20c0c5732939056e018827104ee0b040f341598b6a013a0abc3550a1104a62578648824b4a7402e924e8243187c353410185b218b207dc623246503e61e8851281c3178ca0340d18cc64b12065c47908ea03261cd8454818f1624a3640bf96b204cc52440bd96a204cc52040bb95e62bac2578ae28023004472e8e4504fa3952048cf211d8e05a46d5407b839242e203cc4eb2a2501de1e2851480eb182ca4f406384be5422027c4450c0d00f623884770077041c05840358cf6431a009c80110860dc41ba89d8802300447f582811f650046141827f1f55003e0e381ac801b0aec925400788d64bdc00f906e800b015c7284003801e37ec2b4800f1bf600346fa804f19da05ac00180cb000e03b46ff810f054200146fe8e071c2217a4704927b194a237a007ce0100060aa46fe82af1c060ac4709800701a2120c70582a3001a37d40278ced02d6032c06380ed19a2003c6fc803b23561b3c36987110f02384420680111ae24c3c7078df70b1e1fbc8a6836f177d0046001800d1bea013c676816b000e03b40078df923561b248a980c701c1003e00182a3048a37fa002c003054e384c15185d31bf5000e027800d1bea33b40028dfb00061b248a9914b12b21f2a001c0051bf600346fa804f19da05ac00380ed00ea000c0ac8dde800b25840068df5009e33b40b580351bfe00f400380ed01aa00448d586c90da21c8439b80051bfa1ffc0078e02800b1b4439b86c90ed200d46ff803d000a004c703800701da174c7098e110c860b4c3f6827b1c0651841c386970bda184a01ac005000e043401a8e0a807b0014187803d1bf600d40068df5000e013c6768e0b021a1f1c6ff403d861e03240068df5000e03b40278ced112237e40b58c97235500d60098e0709020ab2009c00d1bea013c23f848d0916382c05d8e12800b00346fa804f19da05ac002400f83de259a002c00f006a37ec0098005011602246fe8df703fe4d2c1b1930c806b00346fa804f19da05ac007800d1bea001c076804f19da06cc114830f0026022c04488ee802700346fa8007036603b40278ced00c6) (ReplayFast.packedGroup 6 0x36ac123900f208a196c058902b073a0e3c7f88a6b26860b04321904681630a4c0f58ff10dba3f22050d1d31f91019e1af836106b2024476380a102460c340768e6700ce072c906851f2081019e9398f77034200fc08a8089205606ec0588703229e1bbc36d813700ce3fc41ce83410556403c42c8a4f0472091c7e48dab03e20c4418a80ef0e0a1ad405185a309ca0eb42094067a4e63ddc04493451a7e4d0c160900f1f920a7c82380f300ce033424790410a3e410a058d2731eee40ac0dd923d02f63fc4024934305821a9a050c36106b202449398f771d8e0674048836106b2059492981cb2a1e16648158065134902467638f210226338c0b381b306be0244733803f034603c409a91330dde1b6405080b1036240ac867829304fe3fc2058c3591f6e0c348f7828105d6403ca0c8ff081230d7c1b083590d7636ac0768fb7061a4b5c175809101aa034c08282710706403c7f8902b071e0b42048c35f01da0c3417686710ce64b5c1b086bb1b5603dc7638f2102ce0d6405880b701f2015c03090330b9202440ce8f770ebe071c434902b0d52004a048cec71b5600e41b0899d01220ecc4cd40ed86c2015407680b0836306d4089813522661bac1c79153201e49ac11c8fc881db0d8476381031b5605b401c8105201e03b41ac828f1e4249cc7bb8115033a06c409a91330de20e3c367902b22fa07ac7e4428f82063b1c3f88daa812336ac7638f210122044c376426b81160a848b7422f898e085e32d8475020a0182108c26b293d080e33c869480c311d4030847083df127454541e989e2051a088c2db04364a740888654812f025c0d2417383be05cc0f081df964e466c521417f82fe07560ec857283a314d403c411186c6086c73f865b042e04420cfd0f92591065635b8bf8808b0654022835f033e070e2c289be833f0654022835f033e075c593419f83b206561af8363008a39320bfc9b502e707744cb41718bc60e52098c1a3033a38ea097c1dd15f104760ba8614822310d414e40fd858e0e2205ed37910e902ce3ef8b5c811f18cc93f406982ea138c5f294de80cb2974024c5d114de0dd452840458b1a0d8c1af835b03be18b402281c5274249740a381110232046c0248cd71dfa1674368841f0aca35540b580f70f9606cc8ad870f03d2191c4d9404986c60d7c0ea81df040601149d08c01274207140a3811d02320444013925d09d6165c2ce857921a2107c21a804928ea498c2d283d109760a7c044819f0362388c73d8e811a0608bc24480f7227501269d081c5028e04640bf40458406077c0ea836306be0d6c13d814b0dbe15e42ba819500ca01b429280451d4a3b8404480690b3a0b34059829505360a6421a81b11dd23af47578ec11db212141cb82a103de012407e8171051d01161ad8363032a0d7c04780bd02ea3e4c034835b06be0d8c04780bd02ea4e340ca814b0b3a0b34059829505360a6408380eb053e3e547b68f5f1e9203f402281ef026207440978172826301a44da89bb03a604c40b940bd817a26f2032c35b03aa0d8c36f8579032a0d7c0a5862d0d2e080c0ef8065070a0e2415c830f053e0b1c2ce82cd01661ba47528e911d823bc477480890362045c07e84890d65019636f85790aea080c0ef80650b39023e37389b280cb0d6c0ea8363032a0d7c0a582cd011e02cc14a829b0532041c10880eb053e070c16286050dd23a947678e911de23abc7748ebd00ca07bc4ee46e9833a3bf47ca8f6d1f3e059c41241c38386067477e8f811ebe491c7a741c39d4a3b3c7578ebd03863b02108c14b00d601bc90882108dcf04cc589462d84060d7c36f85770c5a2cc2101c1df06c60d7c1ad820326d62932101ca371472080c9918a4a8dc72a6c2f08a9e8dbf077c2cb46d189d614a2101d4c126e1077e1b1835f0a72080c0ef92eb1495077e10181df0a720d7c0eb8613938e1a5c36f45cd8e9e4e3a101c1df0a6214dc29c81d506c60d7c1ad82030b9a075c4dd45cd8b9a484436587df02664e342bb86a50d5226f44d989b7058e0d9c0ba90d90da20e044d8861329bd1b461d789b90d9b12ec2cc45cd8b9a075c4d945cd8c5a15dc35483670b9a1b32316c1d7139117362e681d7137917369c781750f061e2c37b87db256e0d12101c5310a6e14e40ea836306be0d6c4308a41149a292c51f8a37147615dc35286a9058e080c9c7878b0fb61732101c997147e080c2e6c68b0bca4f84524420386ce215c3e9874f105e0ebc0b38a3d0b3212ec1c082031469121e2f2940683bf07541b1835f147214c45928b23136a138c1aa41d586c60d7c1ad85cd03aa126459892eb165d0756316835b090e16341b184990a8e0d7c36881df03aa1b7c09986d3a5d62d720eac1d5132d077e368862d0b9a0d7c1ad84871db60d8c24c86d283ab293451b885510a24b0c1b693710fba42dc24781d503be1d547e082a723291b7e97589c88da7121c97592bf16b91b461b185cd06be292c366c1d7138d1b2e4e38a4b02662d6a243c531090d1b261b8836d15ed1ab6a5f8b1c8cdb07748014651986e3e8c536462d8c5a0d8c2e6835f1c3d191e1b687e322f61bdc33294c28c5b0d8c1ad849925d6269230dcaa1197a077462346198ce2175a30bcfcf0f7a3ff230ad2172319184e3a990ae8bf70da4a6f45e99fbe517a2e8c36d06d2296a2e6c36306be)) (q (ReplayFast.packedGroup 6 0xa1456a87c52156182c25282cf04162cd4173833506c24b5c539812d03ee05d404b8478859f1cb43d390a70b7a09642cf8602850b0d7c59a40ff856e03fc2078c6281ff098c07f82b709c611f41d681bb078a16843e487cd0e5a1edc3c583b718fa0b3c5d7823708fe2b74165825f050a17cc10585b90c16140c5a08619025a0cd4186447f86be17a21dbc6950e9244143e985df215e2eb411b85e905ce0cd41af832b15b60d9c12f834702ea0d8423f43ad856e098ca038c7d183e0eb427183b6859f0b941b4935f059d11f62718c7518e6306c63887c9220a1cb43e990af17524b140968b3b08270d7c19a92d715b2082c12f90a684d708dc63882e706be0cd456c832b04be117c0374263856e09ac5f840ff856e098c07f840f98ce1f9463443d1975a177c5d743c5983a177c60f40ff856e03fa0f3c01703ce4e9435386a506fe0e042b284bb219210bc1848470876f2d0435283610aca08a453e43ad8c161f14167cadd06be2d02135cbf50fca2fda131c0ff18c507d611b845c81ff0af421784e3086a432205ac0b501fe4f849fe868d0c4a0f14a9041a3857e52940d194e480eb493403a947c816b03fc15b80b51892312c2718be927c215941148a7106c22cca05ac2b7016a318c62a8c6928821fa43c290ff03e902d607f80b5075a05e649e83ea816b03fc15b8c5909c602d46389377219502d630f8945291a194c00b80b481ff103c07f868f06762cca07fc40f01fe05de347833b166d03fe23e83d108260adc242849b18ba305424d8939127610c43f187c90f9a1a84712878d0f621b043ce860b0c1e098c2a786a502ee05e42b2854b09d246cc62b87bb01fe0edc16786b104d5126e21883b509c620bc3c487830f6e1e34a2e94170a95121623e83d118b6313c86c447d87a2104c15b848518b1104e15b8bf317e22fac5f68bf508620ed424483b508621e84a0b87b4881f103c6298c51189231342ef940e881f0f442078c5518b6316421886a10c16317462c8c5f0bbe315462d84310d4a46cc22884d518ae12bc84d440f87a20adc23e8485081e0adc1e8847d090a0ed42098c6929e63192209c2b707a211f424283b5082606ec21884898f921a843bb848888270ed48f08c7b0f921e9c20944898c821182242cc7118c6138c3f192ad21961bdc3d881750aca29e4037825f06c62b6223ecbf317e22fb45fa8bf709c6177c3d444358aca5442209d3b10cc24da2207c3ad18cd068ea5581a324a10f4e3e2941721910f4615e90d5111d0eb61da90d887470cec348439da10e41ec2a48f8c872f005c2d384450c0e09bc1cb812307a6493a1cbc4450b4e181c1a88ae0872b02a423a437da976041417043498c4a54da1a1cc5f288e31d21a0c0170246532401943318ae219bc2ad85f903790b4600b91f4859b18bc74941bd8ae21a920a6c3b5182901d62d994d080e3096403a406f8d521a941b3860b068619a42f9406b82de17ea011c6730a25005e00b802300d6252419d88aa80d7008c0de82cd0a7614dc0a6884480470b340de802300e201bc2ed860b00d64e746f98f8b0aca129c4a78331109101ae037807100460b342ec859f239201ac4a18331106901ae168806f00e2176c30582cd00d620fc198c537029901ae2ef868b0fa61f643d186c100d50b4601182d1129e37cc7c58577276d01ae038806b0bbe16eca3c86488637087c94e4315885e49a2168c06f00e2176c3058023059a2af485b8f2511b105360f084e680db0da47f490a880430ea49274017804201b441480170a664fd2036c0210d1e01c4037806d108a05349d3867d0cfe21244098331290e538a0a6c67b029a4ce4409414d80e201bc03688190a5d008601093ed27e5008600b806d00d614cc7914017859a005c1b0886103ae4cb200bc2d10042005c0a68023276e4cb4036806b0a623c8a168c06d00d6344499642cd85a2249c166939d12610b461668931062a15dc273881d03b20b4442e4315a662103c4868341125a0c5418d43418a8646a218dc2cd126224fc48b890d266214cc40e868b12f624543e9812d0b990c56038806f0bbe45d448f4311931a19bc96742d186c2228a166c07100da0b4427382cd05a20c44486853b125a508c25343118d2e4c4499842d1921a14dc0dec07100da06f2166c5650ace245c279852e855731bc2f08cba853b0a746f4896b211d0a7e3008607058253a214ec7670692376214dc2e516050a663178cce852b41b482f85ef1ff90a4e9428ef2851f51d4285805883e3511435386530caa1a941be91e283d730442f08bf6837732fc6608fd1199106d651d8a490bc229120d9d41f07b906c6043808d1c65068e2a9849b2955037e2c780de834319e433d8ca2831742b4289417b87de470a09bc675024713ec27c8032822b0e8c98b41138fee0c6a07fc4af0c9a182c35285651a4903de60e8a7b03ba31b2079c7271b4503c627d812a81bf11f407f80df240903be0e383530ebd019606980e709b90126032804914c503b601292b4819b01ac026951e817f062c2c182dc816301441ef40a1817e2712048c55d0cde180a039c0730005019e1ae8384807f3b1c1ac8361012249cc7bb811506be019c18782e725ae03b4733803f034202c409a86eb0dfe452c066829303d602847f840cd83420454815923d1fe234fc19540b1a4e63ddc0d0803f02da) (ReplayFast.packedGroup 6 0x307c5fb8baf06ea1a041a787e322f631a437b856500d60b7224ec3a316820e8c63a80f71902307c5fb8baf128e252c1b08a7d0b1a19e41ba8681023a433ca96917b03a6076c153848f1f810f462b292aa875b14c492e43a3a67603dc9758bb0850b097c3fc426781ee2ec45d483d11d89079607b8c7704ce31fa0cac195172a06540f28bdc832b06541b486b71761098e9ae827680eb187c03a812081ef03dc41183eb006908a60eb8c1e81ef03dc24e822903b23062114c1d701ed068e12f93d481ef127407b8b1f03c22ce207bc49d06c2128203ac1a300e900d607b8b1f006a0e8c11440ff89d6122207bc0350d1a127413180ff093a03dc25f426384c603fc53c8679075900d601a8535045303fc24e84e5050a03de07b822889cb127425fc0ff280e08a207bc5df01ed12ee00e8270895352d485c83c58afa1aa2115c58704550aae15589ce81ff03fc77b8034855707845d3411586fe485204bc097183503fe24e84a9022a0f1425d80ff055512ee2ef89f903c231b2254c361280e2d0208ac1151835129e31790c4801f07cc00786a88213094c084824e86f3094c1bc824e82130424041449d988200d224dc24f12ae094a1d6ca7d0fca29ea147d3e10afa0eb20f3c105016d00d60f38035163d005e00b828e8317005c0c54137802e04da091c017024507c600b81f08527005c1494059802e01621f1c01707c50b4e00b82d28633005c18c4499802e4692134c01704d104fe00b813e8383005c0e043b9802e0ee2244c017287906be00b81ae81f7005c07d4005802e0012242c017126911fe00b947e88fb005c95c4435802e3bca209c0172995103e00b94fc87a7005c31543b7802e39421d6c01721490e4e00b948a8693005c25d4345802e520a1a1c017286d0bd600b82f4866f005c8814331802e12a218ac01723990b3e00b90da856f005c86e40eb802e03aa152c017097d00ce00b80328543005c85641e783ce00d451d81d7136d00d61ac803484d716cca094265876a27ba131c1dd18d5079e1ae8034809f17a49b44035806a0d24027417989e649540c091b8809f013c24c8034809f013c0bc868f06762cfa0bcc04f02f21a3c19d8b1e82f30adc01a817906c6079c1b3929a83cf4cdc56b81e1135505e6a27804e82730b942d0825f037d0456635809783c227da027c115006a0adc09c809703ce307c0278c6f01ff2d040ee836114f9013e62f8571009e29f43f182630dee19943548367068a0674068404f802e15c44a68179183e2ebc1b4836315ba013c07f8c7a809f15c422283310abe013c98786a881ff168412f80fe84c7005c2b88c1f129a1fa43f186f704c62ebc0de86a9058e0e0425d907684c70b942fd90a902de096456f827909c231ec2d087b883cf00d42c081e7022a04e401a943b175a08dc22e84f318f2156c2178e25167e097c1af8ada83cf515409c409782720adc04b8c5d0fca317a04bc13903ce025c63e8265043308643c34097806a0adc04b8c53068631bc3dd842f1c81079e0f38c7d10e24e9a0f3c139056e1f9401a8571056e314c1a187e90f4a544463d93d9062a122209cc139167505e6354837f07021b3209ccc1b006a045415b817918d6005c63a8c7326762ea417389450d2a1cbc19a823706560cbc279845d244a31c420981dd027229e20bcc035022a0adc2b88c750fd21f8c3c286f70f62544435290af04d62ea208ac115281a2c4208ac0350692098a04bc2b70fc900d601a93fd016a025a06fc1dd174d02d600b91550eda1cf201ac09702f2025c06f81e7016a00d460b8c6103ba29d201ac2b709c600d408a8a64806b138c15081dd006a28ea150c11514ed0a1660d8c6b03ba29e205ac361166e02d404b81e7056e138c86c87e30f9a0ea43c6879d06c22ce49bb83928453307c53e81dd18dd00d61b0822914ca05d49bb80348453138c1b087cd0f3a08a4252811514ee4ddc2c842298d2a1d5431290b50e79079e04b80b527320faa0dac5ad11e104569bb822881bf2fdc5ee811517de037c5884115816a025c5f684e3098e06d45888bed09c64cec3c38b89075211c49f0811521bd06d65f68097016a0adc30f81e726762e2206fc36103ba297a04cc1750a024b4ca6f4097812e0264a068b348133025c04c868f01be503459f82b7281a2cdc34781b506c62c7c553933706720da457d41b589c61a3c0da82a106722bea06fc33b1621026604b80b5056e0a1404c80df167e2c7c8fd8aa681bf0adc04c8b3706c6037c60e8a7b03ae27e206fc2b70132037a150c1750fc608a437b82ce81bf115c15b82a502ea138c3e487e304521b043c686f70aca154435286a90c160d9c9c2864b068e0a8445480de854b0d8c51d409986be026460b836114ea075c4f94099875a0edc60e8adb054a2eb41b4809918f20d8453d843500d10a9619b84e3054a04b41b092d714f6082c11490070aca544463c43b789c61f243f187a70f1a1bdc1db8175045215442b2842f0d4a1aa43058367270a0d142528669254616ea1dbc4e306c243645168a650752505488c83d2875b31cc60d91fb15b10b3e84c94de850b2fd45ee8b1106be47ec56340ff85ca514c0df4097816a03fc62a8c5d182a2fac62c8c5f0bbe0adc3e486c1012e316c8f083a9008a2b5412f90ab2232389204bcc5918be177c7838ba3056e1f3438487c90d82))) (q (q (ReplayFast.packedGroup 6 0x43aa149c293267600d497581dd17910a4e01a933b25d62e7a145c03505160a3e99d8a348517005c99d8035002a2be40d2828b03ba2c0a145c73d27c2073c266828f15a506969758b0c815b0f3c0564017802e4d342c24017834a0d842b9801705160aac1498c4107a22a9a149c0350d06013c33b801505260d9c92a85e903290aae33b8017051644143e987e30dee06941ae803509520aac0718aa71f3a15aa155c2ab17290f4600b828b0cee15ac59f944b16850a4e55d8bad266e2e520d2d33b0ae6005c01a86830516013c844867717562aec5d68a53174244143e687f50e121de40d28ba7052631045d8429387a24a4a0d2c09f095e4a449e7842f08620ea45d292e509da1584096816f03490a2e2c2941f043e1a0c00a858507d6060c00b85732112507c10593d107aa0ea425b80350cee0a2c2d286770fc61bdc0718aa71686018c275829316210a2e55d8a5317420a2c82d93ce8b0b005c01a83a281df15c40774017806a179400b85850b9a4e9a2f4c5a509d614c40e2925d07860a4a2e6c87117b103be07786a88b0b16149a680170bca00d42e6933b1789173600b85e5006a17341ae8677220a1f4c8578b9b03ba295a2e6c5730bca005c2c285a5201217a401a933b0cee2f445608bb3171e12ac12f939b0fc644343a487b10b9917a601a85d197b24e9a2e6c56500dd10ce2198d651b86101c6e945c9a91e36ac2029036802f01142b985cd0b924f4425b941f002a169400b93a08b9b4cec2e4857327a20ea42d290090d0600541f58183006a4bac33b8bb71792296c8e08ac28b9300541f580350bc6168e99d92eb179d15ce2d18573043e1722254d0af1711061625481850ae207ca2d1c5a3006a17322d1c0350b4617942de45cda6762bea2e4d41f0ae516f699d8b088b4715cca0f821f002a0fac369857327a20ea410c459184be1e1c33386c68ae715cc07b85858bca178c01a858526762f2a0bcd34702f116162b980f70bc600d433b80152a6618949f094510aca162424c8657094a441488687d3215e2f0a2bec3af191915ce01a92eb230a00d42f1933b17610fde31383f70bb515ae58f85e51659103e20780ea8aab51d40a4455386fe510a0fdc3c303f502b697085cb027602b201ac0350b4a08dc1fa947b002a507c2a8cb21044200ca2a7c11f294d07ee2d283d503f5152e29b93fa815b12dc00a85c30cde02b2281c1cf0b1513e658a836d164d13a613982b51ced105620a823d22e903f60e380fc89a30f5423e44bf806611f4215c3c10b850cde2e583c1066d104626584bd01d50f161c083c4881f126408743f1893203ac265865a858713cc161438da94a18121c4c0d301ae162a194c4ed0ce907ee150847e83cb0dfc0754187828a12fa04ed1c5020a3bfa01ac035013a07940c38329071207840fd41e5806a02740c3945125d60792194c9b70bc627020c3c23705ce0cd40c3862527c215542ed410f89a6196a056c0590a25027601a823707e650a419493f911121894314809d071a0fc400a80eb010200d42688499084e10ac2998251090a47ac44280ad021d0fc62bc858308210e36a1486292a2a19bc11b832907e60054772946d081e03ac24c807f09a2094402e8426871350fc5944187846e061a194c62707e2176a0c3c2e7066a061a0fdcb390bc62daa0f2cb430bc62dea04ec23705ce0cd41ac832f013a0caa04bc4ed012d061e1ac832b065e52540e5919928b502760e59199071202743148b0708323d0a063d3a7014304cc06840358d0600d42f180a106520792050c683006a178c0f28187006a177c063853303f6028464d8a8703b2282a050c5df0cee028495f41fb846e0fcc44483f5002a0cd40fd832f0a06152a0c3c361006a177c5b78b2d03c22712063d5150cde08dc1f98889285200541c6818709f218ec063848901d601fc80d8429021a13a20cbc11b032d152e11b8015068b0d141294035806a152c50e8a9903ae30ea2a5c03506c22dda01ac0350bca1a0c0f24035806a0ca629b838d07e614dc92a85771e7614b419485d8871b0fcc00a8237286a5454a1493f90b5a061c79d8033071a01fc15d842909d3017412844bf827a00ca01ac4bf006a0d845b54035806a30ec0f08a1c806b12fc1b0803483f708dc1fa80152a2a0fcca1486710b5a16c43d9845f29da125c77290e100fe094c2428426812f22cc0fd4035812e17940fa80350a9619dc58b80e32a2a50a42cf860b008a4dfc55840978a96179404b854f165213a41b681e113b5153e61f81e1144113a60f084e88a970d7425f44e98a9e288225fc4bf09d20d645b544e98a9613a4533454fa852182c85b454b897e0d642b544bf897e14065338a8f09d307844ce44bf897e32d40ee8c3a897f179425f84e903ba306a25fc4bf142630c225fc4bf0ad60cd411b82e7065e50d400a8501068a094c281c16106850d1627c9435046e01fc040834506560cbc1bf92568a0308dca8a94290f6635dc07e44f987e218e47a144bf8d0612fc27c85e503cb4bac0f244f98b5a08dc2eb860b03ea302466290b706da30ea274cc6b0bca32d2273d2eb16f5139616594b2897f08dc2d693c88943117424ecd3f2a510d3e0e0867484cf13d4244404f84ce0d3c59d867f009d0d3e1ac806a844f16b49ef417586ea3fcc2b38175044d01ae1d1849d18de03dc63a86791902) (ReplayFast.packedGroup 6 0x192e33d8cdd0c96327a399cc0b179a330417287328eab00bc225812329b919261eb84d5191641447fd86490e9a1d3c32546f389aa0f5c829906302e215f425886f28ea7181c33486008e9f0ebc1d98c8e8e9b0ec41d98c848e97225c12f89068e6f4f14660473398164d7c57747118e222b9a369cc8b0da505c62f181710c5a3b146434689995632843448a988e630684393d2eb0e4d1cbe51189df144a26bc7ff8a268e4f004c86789ec8e4707640eb8c368e4319e427745d18bbe174238fc3f30baa003421343d185420f4213fcffd202a09fc738471d870a0694385883d05a903661c28e9701b11c6e1fd90548d6f10041fe905082eb05d435b4711994e4d7c601470fa0a636f4205906a82eb17942f18a1c81b34e2406e80d90b1605d416a897711ae23e49b2890a82eb205c419884d1036201c0ba882c8e170694384c9df13aa0b940d28013135e277c50f8a230e0b19e49af4701834a15fe4d18a1903ba27aa174c2e90726056c2bf46ff9f6216b430e8fa481cb039406982e08dfb039417082568aff19c4221839289b3331c3068cc087db14dc1f644438886181a224c4490afd114e6d8816b1e4d111e26c8cc6887710ec22384528df72bcc6648c1117ae32a49e28ccc8df319cc8c840f381e63c6a2bec57d19411bce64c83af19111bc657785e115e51b6e0f58c0a8d6b48dc37444d9953632b4605811d179901a66658bd31dbe01a2052c6b517a501ce24a84d8806f029410686db006e366c0b480731d6d114e7c7802f08a51bbe2a48de28ddb05b40b58e94897b196c32a84cb097a0b1c8fc882701d51bae42d829c8d9b1bac36683ff08124162375d0511b6a100c82646e98b5a1b72373c5ad10b6176236fce2f1d3a000a36ec6d504ce00ca36dc6db02d2000c75f827f1d751b6e7108f1104fe3c62157c681055d1b6601783dc807300e457846618cc21b6420384091bd91b666f2840b213d1b4e63e8c53095e31ba368c1671a791b3e4fc89ef095e27d2366cdb707f636ea363ca5903b22f1a359c6b3142e12b44ff46b59996330454e8c0f0d6a32ba35bca250bc2287a35ac67902391ace25584b114051ac612088888d4304fc4fd4691991632546549469197519a616082708ccf37b40b58f408cc3420c83e840d1b91196602d83dc8c9b275476289d68c93329c1d78c9280d32a746538c0f00d232ba219c02f003e052201ccae70c922bba01bc039006e000a14ec433053917262e4864c855f18341574657879e1352326cdb1208a100c81d43a78ce20e9a325cbff04be2b92324c3b321224f6a320ca89141a076464e463989563252233c4ad075e119a316c3b30c5719ec3e487870f4e199c2dd45f18932196a2f4c0f716850d1611b83448b7b1fa49b487a5257906de00b8ec4825312bc0948d250c9e35b415381b7227d05361d8814c856f126432c409d813a0ada1bbc20b06ed16a60ec8aca8b13075c278454f828204ec23e40bf817e1152280c02f04cd13e627c8b7287db0a2c1f6839289e329ac0f08a9289df140480089e5186104fe341804e805300a409f442b8a16153a20bc5a9085506c604481b0834319dc0d040d18cba03421f0c3af082d0b4e27982d2827f007409f431987c20c62267c14501fd12de82e8dc107fe4152077c67301de2b7a244c3b3076227f220ac67309e213bc1a1830c87a308c49d143cd89d64e840e2813d09110eee1dd83c9035d0efe1738335046e0cbc0b0940306850d2e87680c90a5d03e633983bf01f10bbe3ee87550fb21b0416593c7280903e6175818701f20e4a147c2cb2329098633b91050fa61f549b486630cfe275c5de835514b508c61e683bd030e0a841304209877204ba0d2c017280d04be118824f04a6082415a808105c1005e097801705de06941a5412f882a0bbc01a933b002e3cdc57e80e3002e0bbc9ff860b07e619dc01a933b051e1054581812f277215941e886770fc61ec488287d3006a440433085f108622c0220ad04905df00d414785df26762c1414785df002e105401a82ef0b45031e33b80c6882b4cec14785df006a2f0c4e881d906c229521a5c01506950a3e14781a506c216f21a5d3e327fe105431684cf24c10bbe29b936a851f005c097828f05de069401a85e9034a00d499d834b17750a3e25b81a5006a0a3c2c485e9a676295a2c4c1a5006a4cec1a5c677018e274a097c017069604bc20a80350bd2177c99d8b04896f12dc00b44158a96516420a941e851f4cec2c4412f806a0a3c99d8035025e2c0a2f9c0350c550d2e00b834b09863cdc2f9434b806a0a3c2f485df008a00d433b933b094a2c14551834b15f918b616285848c5742bc58446158aca4432267c4cf07e649542bb91b30a6e47e429645f3806a17a42ef93a70cfe2f0c5cc81dd14a917a60d285bd806a16f22e6c66f2425162601a8bbb0bbe2ee22c2c4970c790f4e27583d28ae716243524419883248722b5c18d0ac1069602281a487a714cc1e980eb24ae162429443d3aa1e0f4c35344cda40e0a5c23c44b7806a0f52254c3cd077a0e4a1eac3f30a6613ac156943887a30b0c279946f1a0d0aae2b29274852700bc27a9462851719cc1769462834b0a2c1b0801507d600d499d81a485170a2c824801507d60a4c01a92eb2676296a149d2eb05160a4c1ac8017006a4cec5c98bcf17aa2b0c12f80c50c16)) (q (ReplayFast.packedGroup 6 0x7dc091856f1d0e49cc079852f24c61cba0fbc4910a0211520c8c2410885053e073803906164e8206ed4b70a3e12ca064c8c70192166206dc1a501b6037431e403981ce50341ac807d034a20f41af8361283e06440d080390752053c0fb830d0ce60b8c17694dd014a111c7ea87590db507de18081f6829f0e6c32c83dd061a006c33980738736231c2498f91069500e6a0f940d032206841ac807d034a20f41af8361029e00e4186867305c60bb4a6e80a5088e1f2438887a728ca39b408e8a9e8073053ca0f80e7281a06440d0835900fa069441e835f070a0d8401c86bb08ee1d348278e6b0d2a1d2438d845b20a210e408580730b2d00e6180940d06be0d641b0812d283e07fc13b826700a611dc3a682810de200e2133c1ff04ee052408c811f05aa0424397414f829e0d641b0835f01ce503403e941f03221aec133830d05c609fc08584910ce6098c041801f08aa069441e83851d0e49cc9368d770a2a1cba13fc1a1034a20f41c284790e9a408482687330e221adc316426786be0d840a786bb0322039c03e872908f216642199400829f0254073940d06b201f40d2883d070a053c186867104ce54d4248805f07260e8490942678d9a090624990ec829f0644073940d06b201f40d2883d070a0d7c1b08241092210cc837845509923a1c37e814e84831b3481082571fae11e2011c0230619062e20a851280fb48dc03e80cd8426087417f86e8815309fc30b407d863606441ac80e7281a16b491b835f06c20334186867305d60bb414f818b05d21114236844500d616b41c2817100fa02a469f86030ba60904868805104ae1d7c072817502ca3442120c385204902a603581710b1a0e1405483e700a2093407281651c5a1c32054c06b02e216b491b85ed070a02a47e686bb032e09c416094cc80fb01ac0b885ad246e0e141d480a90d7601f41488d3f0482180c3058e2d04ce098685b82608523533415d824e84cf2a6c1d98a8884c33f2c519418b86b20c6c0c8940d06c20f5c0358385032a40940b8c0490d5e05c43a740cd863606441ac85ad06be0d84066815b0cb216b4379818b046a0ee412b418b8de616bc0c5419785021ef47fa40cd863606441eb835f06c20d64a06806b025a1d3c18085ad070a07fc2198195019a19d469f86070c0618c48d640cd8b5a48dc36e8675019a014c279824d032e0394a0c913905020b5414841958e9a06542be85e504c1065624483b10766308c0eb8a7e8323039c0c893a0823b19e42f181eb0bc233345eb811d1961023e2d6808f2686181a0c8d40d0329062e1dc86f30499042625a810881cf50341af80e7043e19241ac821304ee0694105838500d620f40c5864b0df610943e485e10b821e9c9cb869c83170d7c073821f0c920d64109819126660874185820b06c2062c15083a904ce14422e0c6790b8207f40dd426784ee099c0d2883d070a123428a870084cf069441e8385014a07f433c8cdd1816097c57741fd83fa1cca0c8c0e705fe087410f8213061619241af835904ee06941c28361281a01ac41e8191017a062c1ed94d704cd1926073819385fe087410986b481cf064c324830d05c6039c99980f906b206941af940d283e01ac0d086fb084a20f42f0862d0e21064e07393330c920c3407c8359253a50340358193087f0e143b440a9887e017c05486fd01d652ec12b4193907a122c0c986ae8de71aec39484788c930d64a06941f00d604b41c281950e9e1da21dccfd705c2043423c41958602089c1dc40e78d1e039a0b8c1330025039e26a8359070a0d7c1b08195061a19cc17582ed02e20694131883d283e01ac07381918c921bea073c1a5107a0e1428980e7279a1c2c39094dd03221b1c3f180a51c5a186c8598a6d28122a7a2d7d4bb049905c61ac835f032a0c343388673053e10bc17682eb09aa0e141b0941f00d605c407383d7034216bc3a69051191602ec54f90c3192916bea0f835906be13540ca830d0ce60bac1768671053e01ac0b880e7070a151437940e7870a144c1db805101ce0b54359803e82e301ac41e848b02e2144c1db801300a23444073d4b724a60594073927c832b06541ac81a5107a13541c2835f283e01ac1dc83d70df61d34645905087730694180835f06b24f7c0a2813d0b620ee42d790e101b618f20cac19506020d641c282270ed315148164195860204b41ac8195283e089c3a7471b8e362ff23b3c74d20490a067fa8fb9050239aa142ca2313be287c5138285135d1d967d382ba8e1b368c78d870d1cc11cde1c2801302ea41aa31ec63d0e6d0a5600a809501260e144c4883d05291cde04983851312225c4838993131e20f47ff471b984e2ed45718f9d19251a761d98ca6874f19cc1d3469ba0ae16e47dd444388861adc826840720b1110e82e871b20cd10966058cc7179a2bbc39b8ca282b7056c2214043907a0e1402194911fd90aee15d82e08227109424b81128c9719e4325411389b6020421440438d02044c34d4011870a0044427906720ba41540218e708d371a7434d8bc128ee159c7a38bc68ec7327465484af19091d7e6e0906708064172148cdb51cd63dec148475d9cc2368c7da90272052010494f474f891620f435785e3076614143c4878b0f4e1f6c95e86848e9b1d343a78ca28e67069441e87328eb34d7c37846af8d5e2e5c1b683711715) (ReplayFast.packedGroup 6 0x13140309181160e189c25a80bf093500f61b0940d002600440028359070a0d7c86981a1007a01240d2870b107a109428a87e90d2a52dc3d2874900860c34105821d00e613142664073834a02e438d8e2d153a1e64544404386c20d641c2940d000a00f402481a5107a434c1af80130e161454a5b81510342186c00882e305da11bc388925307e60b7444491c3044a182c021911b01422962024c35f06b218747d880230caa4d14175830c807b004ca06800521a60684008835f06c20d6418581ff0046069421286950e9200f435d94310342069434a8749084a04b438d825b0c8100f60d2883d07f218fc1c2825704a640bc7eb85eb07e61c7c3d585cf28621d6c34d871b11fa19041da904c804718747d894190ca9004e1ea8011a81a00141ac835f06c21bfc0088013004600f4024821f043a0f5c1ee839b045d012637f941f061a0f5c33982ed00e608ba01ec3610616016c21981b280470d641af8005281a1bfc0088013034a20f41c290d300d6434c1af83590dfe50343b384c7032211c2009c1a5107a10fa008c0110046004c9d04023875a00460028011004600e6028841f1452020a011c01100260d841ac838506be001437f81a5281a20f405e83a90046082c109821f043a0bfc24286dd007200f432a85cf04a900f611c83f7093100e60d2872102be34440fe8a2280475034008801306c20d641c2835f000a1bfc0d2883d017a10542888865283e0c34035867101f2234438e84d70a421722009c35f000a0d6437f81a5281a0c04185805b027a142c084829501fd0046a06835906be001437f81a5107a0e141b08011017a062a008c00506c20d64180830b027a0514432808301b203fa002c039002200f400990d706be0d64011800501b60124109821f05fe152c24284c323d5012686b80db04a6095c11a80e5054a152a002d237019a0012009c421083e1672002c31b0b5a48dc01e80230072435c0088359070a0d7c1b0807f061a19cc17582ed053e00141dd839b0162095c16480e524da059468880130e6238b44d140238072435c008835f06b20ef402480db095208c42d8802280930ef491b85ad095208c4011c213004500f601c8693209200f41b08081034a0d641af86fb01b60e1400883a9009200e40d084250e161f343f491050c361e2c3d287f507e64fe405d851501a20a2c149830d0686082ca1686d481a3069424680690c82520498340bb80b605240e082ad0232108416a40818326004401e83a900920c6c03f81a10b5a48dc01c836106b20e141af830d0ce60bac176829f07760e6c00280b104ae0b24072926d02ca38b428a8727134501fe2d6923706c20c0402d81ff069d01261b0835900921abc41e8013026614143c587db01a2440201ec3d50071008e186812f030d004601c8693002200e4869835906be008c0d280db107a00f40c581a100fe084c10e82ff01e6020411e91050d2a1fd43a480e70dca0fcc36e80bb0bb501fe01e835906be008c06d803900220c34338928d00fe0e4c1f7817b24320e9a01ec35900460d7c06d803900220d84180830b007a4a3403f808109be052408f86e523d100f629e80d6804700e4079807f007a084c011403d80720044079807f246e00f41f6830c81e700e49468010807b16b491b835f06c20d64180830b025e03cc089807f01020524120803d023e12d412741138b5a48dc1298257046a34fc07282a50c06174c21340f3828a0f4203ec385205900f612086031a7e093a008c03921a60d7c1ac803d0022069406d883d0316068488286950fea1d2407383f300fa50cc21493f9051601fc18686dd083202ee7d78f3a80fb0d8401e835906be004406d818b0072434c0d281a10d2a1d2438587c90f4e109403e820b0426087417f86dd0176167c35d84230b7e11e438d8723076a2a22073c1a515ea06946658c13188e3e745ed40bb8342069488287f50df620f41c283f3084e1c2c01d80f30c3652dc2468e2d014a2964a048a6c80fb00f41ac835f0022036c01c830d0ce619c403e807f08360e4c909843b074d01f601c803d061a19c41af807c802300f401c835f0022064c2d69237061a07dc339807f035e0ba41f7811302f500460c9801080470bfc35a40118b5a48dc01e803921a60d641c2835f06c20c34011867305d6068414f80e70d7601fc20d84230d620e4c2ea8ca50eaa182c2368011220a1fd405d8e2d04c229645368f47154102ee24585d1107900f601c835f06c20d64180830b0246036c05d80d7007a01fc26f8149023e47a206bc145027a08240a740bb86b2048c0d2883d06be00e4869830b070a0d8413381a1084a1a543a4803d0d76108c0ff8479205609dc38d80bb0ec60ed4140403d84ae094c11a83b905c2035c1f9803c84cf14cc01c4241a9760b820fbc42d04ae10a407294bb0f9d053e0a2841282470d7c1858039060216b4097923701ce01fc1a740e78b5a01f638f8256807b109c9aa825680730d64a068039209201aa01cc07d034a50341af836106b200e4105821f043a053c0d08123007a0ea41ee846503fa029201ec35906c20d7ca06807d0072082c10f814f02460874073803c824706840d2874d0b821cca073c03901ce50341ac807d034a20f41c281910246042c9a0412386b20e14073807d281a069441e803903220d7c73482ff043a084c18580db06c2)))) (q (q (q (ReplayFast.packedGroup 6 0x1fc0d28c4301020d7c5674081907a2e745f382e50e0a30f203fc35f00a101ae222850705a5018e30e805e80a300341ac86fe801b4124006404fa3ca1d42006c35f0019008e0d28c43173a2b3c0318be6801b00141828361000a0cec0288359004600340358533044a013a034c1d71461013e0d2883d00d219e437d870b009e441434a87390fea1d24073807f06aa2a745188a5914da3e74530407f8cc619ac983831717a501ae0068005067601441ac802300d6092c35d841b0bb6182c03481a5107a0e1429b870b075603146e780d880d709443b28e74801b001419d805106b2036c0348023060e0034121823507e601ac9fd8429296e231c2c2872506de073424a82a50b15003600686bb034a20f41c283f300d61764a5b8f3b1c5a159454e8a3114c2097c03f400d87e600349fd4069834a03740348cc315de2f346638c3d27ce3d1a03fca9d14b22a7c55085a1225101ae1f991e90a5a506c2ea84a30b9901461b0805080bf16b49f7405794c2277c0eb8be680a30d7c01180510a660fcc145822680a303e40118005067606841ac80510c1618c402b806b0b5a001419d83f30a6e4fe42ec823b0486017c1d4807f107a0864357407f934a42dc88d9359009d017e1f98427100a136c02f80cf01a61ba4176839302ca1d541c486f880d70d6400280f9004616b41f993f90bb21d4c11d824300d60f24213846b00bd01ae91b82e90dd1015e02886310c660d642d6802300ae0fcc14586d528c64fe48d682712471015e1ac80f90b5a008c002815b246e0fcc14586d527f217641a1803304860f24796805e80a316b49f78022809f2a2461481d71419008e1b0835f000a0cec0528023049609241218057009e014420f80831f4e1664a90859c809f0014011824901f20d6419d80a50496090c02b8ae9034a20f41c280bb2742068403f806b032a013c82a406b87ea3f6474384f324e6098c3b881bb0db61bc412f820d02ce3ad202bc35f0b5a023c1ac80810ce60bac17686190c6653a402b8051076e181a02bcae900d60e142f693a102e202a402b92ef032a065c7e6405780ae01aa040c5ad0dce19d42ec85230b2d015e02b8080811f013417e8083019e0f342d6855480470d840114069987a2f341b88cc680470d7c03480a500464e84002833b05fa0d6406d83cc80d30294011800500d24e82040c6e30de220f41c2811d1986111c61e82cb19c100de01694dc804700dc002833b06b203e4047802301320d7c05d84a5017e0ea40b88385034202040d0804f20d502661af80230752023c07c8359070a001419d8037017605c40d08099017202060278ed11b8202040b4848d1e5d02e60ba864d01ae289c34082848133001419d80bb02e20e1405c4023811e03e41ac8385000a0cec01b80bb02e2008c05e870f0a32148407880cd081606ec36d835f1a26098c378825f01a1023e1ac809901920f5c234835f0b5a1d4c0478028819316b41ac8385000a0cec01b80bb02e202ec17d80ff0045026600282fb0131013e02786f0817b05d405e905481330d7c002833b006e02ec1ac81710b5a03cc1eb80a50342056c1848445088e042442d80990bc20322084c6b90b2a148c33a40bf82ea02fa027c04f19864cdc61e407f817a28944f589af059605d480e404f8bc201fa01bc0a501f24e84002833b009e03e41ac838502e2069408483d7014a4e9417d803680af05d42f285e317b21a2201bc3d70b5a0cec36a839f24520d0c1af801d00ae1d4c23480b90dce216ca44823f1a7e1d7c0ba85e50bc600dc5764109800a0cec027835902e20bec1c28023034a16b407fc85b0e1d0036128800d0bb503e6183800481e71bac33040f19d9605b46da409998222a7c5eb8a251952026465840dd89b2330a064c38500d605c40d086cd073e0c2424980c9088e06d4316860b195230a43e28ae68103068404040d99462075c56740d7944628943068a26817f288c5128a1f144e0ac405eca1f0766283205dc6a1016308a453e40a586c2001419d80b106b201ac05d82fb06be0c1c96c84eb044e4f7c28981a501b61c042cf83a900a220f419886c70e42029406e80f102de02f205dc06b070a15140b8906b09de02fc05d40b186c202c2068cf0b02d2360a066c6ed0da2348205fc1750bca178c2b48cb48163001419d835900d60e1405882fb06be0c1c96c84eb044e06943808263107a1b1c39080bf0a2603741d480a4817f02fc0dd86db0de2097c75a81671e1502fe3768dc0817b069434a87e90e661d243d280e7231a1b6c2dd40a5888e029404081eb26fa1bc205dc5e1097102e68318dbd081a41aa058c00506760d641b0854500d61cdc1c281710e1e36f4008816d1d9d0286348874d20f902062238fd5014901fe54f807383ae3112034c2fd044d0126a5e86548047008c25b404380a2202c23a403da682091c0874023804636d4202904c8047102c1fe8db6802727c413289f6802310cc32c4005800a004496e8013281a00141af8359007a0ea40118049034a010c105821f034210940fe9165194d010e1b08359070a00140118049034a503441e80bd002600f41d4801106be507c186870b084a19cc33882ed0a2a494ca5b83f305ba149c1dd80691a4e10849e6875d1fa9008e01e8013002200141af836106b20c04185805b086607fc824886502920f7c0118027023e) (ReplayFast.packedGroup 6 0x19c412284bd08f9088e408946f029d087e1d7940b07c245ac86c84e1085e15942ad89bc843b501c4e3401f8062007c1114213800a2d4a106c37124bd08262fe90c483ff151c22a41fd8a8e43420fdc531029507e6002814a83ef151c54541f1940e07744cd41eb8d4a48fc3534049a18a01220a4c1490b0244420cbc1970a1d02960c780a4806f169c22284f3024600da0f4c41d1fe5062e0c58fb083b7001407141d38cde19c409541cd8a1a529a09fc679027d072e5938b6f05962aba0e0c18b0b89054e28e815283774b442d38653249e1dbc32a849108d2434424c92f3031a12ca0dac22d078a045407540cf8032033a0d7c2f506ad06869a28654832f13c40ec85891869037628f80dd0d510656a03803500c5064e1ae827480ab07e42628193030e0f2402a84788327131498285a709d10646310865283170d740fc8271268a179c734418783f2001411140578c3e4dec02b40ffa20a1f343e1877901fd05ee002833c82eb0fcc15640dd839603720b8c90120dd05a600d86d882cb035492141638e9626220afc2c70ca903c653b80f11525056e2b39107271d01e6298807882a30f1441c8553081d053e5908707097d051627190d9221a43241d4911881b3134406c413f8cf62d5209ec0fb0ca504a61798119025100ee02a803a82731b4c65d863918f904a611b832e81030f1404040778d8a07a403b40638b6e549c2f183a3034a018c0d285b72a4e16b42f1813f2a321742089d46f0225042e041810b21ed037e3ed879d0fb21b043e98775252e04a205ac005034a501c05a85e30b6e04fca8d813d01be501c2ef80b50272069209ed4070bc6177c09e41398bda231452488c3029e2e1206fd407016a177c59640b5a80e178c0d280b50b6e037c09c80f681bf069405a861d22ee018c0d294070bc6177c2f68b1f01be28ec5a188a9115a053a06fc0df14a504f609e8b0881f3187c09095330ae60dec07c41398c3e460205ac5b7000a02d40a281391fbd05369d6861d0b5a08e42eb40b5816a082c94740c7885e096430340b5800a031c05a80bd2281015e0f88056818f031c62080bd016a139a063c0b5017a29145aa80c7138105260228364823b16b423f40b580fe047405a8005017a178c09f81398bbe06942f68b091186292459688c50b5a053ca8c8b84816b3c1c05a800515f2001458181dd1469047608e81390bc600140d280631665047605e811d0bc6069403183a2828b178c0d2863f000a17b409e80630bd228ec45688a9029e2c7a09ec1a500c62bea08ecec5000a02f40a483b5076217a409e8f07034a001444e8b0d0c3e04049d9811c816b02d40028145017a05320a7c67706e2433c0e981db216e45e4153848f112505362f1813f0bbe06945848b2d00a2017c5c2860b1579052633b85bc828b00140d2868700a2387209ecf0715fd02d609c85e3034a02f405a83a2827306940028ec5246e0fac7838b0c813f027c2188e7c826f189432a412f940228241d789f6802712240094123aa720e5a08fc67b0b210476a9983d282274ef41a0410faa7a2402084ce9709da4bfc17881fa81ff4f04a0e860b12e50366337854f0a2502d630e90ea8143498c14e842701ed026623e8136811f18bca4f40818b260d241bf86a880eb28442188a0480e7309c6218431185d01a631b863501d500469278016800b0d64a068361000a01a403a80d905ce0cd411b832f02c241241af8075077e133c04c823701020cbc0b1808f04560d141f580eb002204341dc92af014101a600282e7066a0d7c03a836125ae084c10e83bf0d6a21d444b8907272a2622002c35f000a01a405a807280d3001403a94512366495462080510c160d9c8248361034201a407f40d38bc218b2039c07520920d84069406980d201ca07fcacf187a2e745f38139188503e630f937b08220ada01cc03904a1033e067808281430f5c07b84d50a8a0282079c67924010036006865081e312c42568a8081cf181c300863726850036006857e81a713bc33c807301a6194206ec51f03e5036e86291250d4d034e0698069a66e01a2039ca9f00e62892069c00d01a5036643a884703ae24ba06bc6030c0a16cc22640d393be0da44ea406980d226ba03ac35f00e9034601981c1023214a2064c6b30d9d02fe2b2926e817b4a740d240bb846e200a04cc2e706c20cbc8d18098817300ac04a80cf1042018426283dc81530b440ad8032814b00cc225826881330b9c19592d706b24664040408f86fe08cc1954081865e137c126402383c2008a01bc0370ea501d603a807f806a501a03ac005034a18bc2d68359093a175a02bc61f090601d435240518c5e46ca011c1d7145d00168248004801b07840eb8a94800b0d7c002835900460cec41e80810019008e1af836100a2008c002833b0132015c0eb8a5880af0144011800506760d6404c800d0dfe015c0eb8a9d1462023c54d4051800a0cec04c8359001a1bfc384402386be0144002833b013230f45678b9d06b22f9c1728c470d0219e4497807f070a003462180230b42097c3a181bf0e761ee4305831709c2089430c85db22ee0f341f98263184e0f5c0a68ff481330d64006835f01031bfc0d2407f800a0cec1ac807f034a20f40408cb9180e2f1c65b808f06be2baa047c67926f90206002833b00fe02041b081a50cd90206002833b06b2)) (q (ReplayFast.packedGroup 6 0x26dc2f08099012e26fa04cc01d138a272499f879b0c1618342b2856701c60c444de4039a3e600e2010c9bb0132008410f89b4804326f401090d88133038c04c8363134e0d744d989c9003a271430689bb1e62047a04cc039132e4c8c0e1403988ae26ec4e4801d138a271c049867d138200e419189b6803b272404f809b003a02944e0401d8132007204dc09f1392026c052c0190439027e4e492eb1dee271a00ec093138e027c77b801c813f47cc309409d8aca159c04e401d937626dc1d989bf136a027c4e293fd13620dc40f489bd003a01aa04fc9b701a626ea04ed2b31379026e4e08093138e026c77b89ba8137270404989c70d1a26e429c89c1013a026c4db409d812647cc4e3409b937e026c97389bc813712ac1da8679252a1184217861524e902660499323138d025604a80978126271c04b85430a7e26dc31689ba812f024c34689c6812b024c4e3868d0126271c29a821c81270694a2a89c5012608ac4e4409385ae02ec4e24075a9ea01ce11482230c4a271202ac2ef0d15011e02380498bc20532023c4ad269a270433c83b10562038c2d680fe805700aca034011817a086c0238011137226fc2578997017a082c33b89a7270a34b43e4860b04b21ddca4f84630bde038a023c3a9008e08644dd4047807a4e7c4db403da4ee1f6436089b9095a179405e864f136a00ee165821b134d00e679b89b8805717942ef89b71e6e270200cc01924d23ca402a8039280241bc2cc4019a646024c023801928a2060a00cc02b003200e402a807300e9006602a8039210a00ac002803d003200ec955814b0d96346201dc03900aa00640238005005600ec84289c702da05ac05884052556052c7748edd0a423a3201dc09700aa00e48428049007a378c04a84d30056001408880b71cfa00ec0b68eeb03f6427204ac02b000a011c0c18099067a05ac42381508093025c01e802b000a011c01c809d012a0d741b1818300920cf46c6816302a1025601e8019013a00e402a802b00ea001404d809f012a348204fc12d033a033479a8d58813b00e402a802b00ea025c0b5809900e7026c0eb807281372a745468431150902660158005008e006401c835d06c6060c024833d0d52054419081631e25025e01e8055007242140158005008e00646d8903f00ea114c0b6904b1d920aa404a81190b96060c620932680eb01d45114095a556052a049c0190b3101860028b40807b011c00c803d0b96107c2cc40478b36006600c91df283e169411c93c8803315e42ba80470cb6195426980190c5203aa015c0390349006602a93230aee060c0028019004e00ac9e8809b07b1011e01c8055264615dc0c181110aea15e4228849903ce011a02ac4c700aa41dc87d9031273200e404e4055a64601549da818280ab507c81884c7007201542498efe80ab131c14b865a808f069400a889710ea26244aa809f12d100e62d38039098e54e48188047000a0b6c2e187070ca60b7c1e092990ede04f416782b30392085c1b285fd035d011e8e2803880772814a7089a2807353fc9d6801f2a7200e4743818d0892126201cd4ad09820642012c1a1293d007ea5c93ac803b0d7400e835906b6009422280470246061c02a801f11660252012c02500760d6c01c843d00c2024a01dc35b007200741ac801f042e025c01d4095807647542384025803a0d6c1ac8039003e00940768217007713148ea803b08ed00e601c93bd20e6053a01cc35b003a085472384f3082e00741108d3905ea053c0c7856106ae10f40e7849902be0fc200ec35b003a048c2e285cb0e0e19bc33885ab1c8e34e404c818f20e615841ab843d118e073c2f8401d803a00e4023c445008e09e40ac8605014a063431180fb08220e5201cc35b012a0d7401c810107d2085c208806180323a5c05c4039812a0d6c1ae822f01ea00e416f82d900c210440c6872480730d6c00e835d012a08bc07a92070caa196c0d9820508220b1412886bb007211da102c18d237a15aa0d9c4cb059e0b1c2af818d082102561ac8025087a0254049c58307e212648ce401d86b609042228441048a391c1038387087a024c32d93c9040e081400e8583062a04149ef81b308f1024e1ad8241088a0914723826d0126160c208424586b20092120c3510e4906fe9af865f19be336c32181be847b19ec57f423582662bfa119c6bd0fa617cc34542318456271210ec9b5043a01aa115c81107d508a64dd82230c1647cc4db933f289e26fa035c9b500d626ca111cccf138226ec8f989b7076654dc86c89bc829b4d344e040bb8b5a02ec0a685c500c6270210fd2ef051a27242798ae102de4b3c2b295050c8e26cc10ec35d02e505168f989b680d726fca8291050fa6051434681e12a0a44143e9806b0a7605164e3821d215e00d44d8406b83c254143e6879d137605cc2a289b7043e26e40a2806b221a159411489bd21b20d8c2b383b3134e27244e086a50446182c9b689c4845305cc0f087cd0f3a087c4dc806b221a159434a874905ba05bc2fd93fd136101ae40884a5080e12c486c89c5137a2c1c03583630ca6038c4d3860b023d05163e6879d136e087c4dc91050f86204431689c106c6269c97489c50446051488689bd094a23841618b0707e1088e34787cd0f1620442b28223137a43649c78567075204b44e485cb249e170c35493350cde) (ReplayFast.packedGroup 6 0x214075830f0112022c21b8f5302060414190831f0ad9000e00486a700020d8c04e8003086e4c4c00280852536543c03d80231e2e54f486f402380d2008c055844c80f7022c04483391ea500260008363013a000c21b9313000a02140e780090b024c8478690df01560794a9e4009813a0d8c00086a3000610dc98980850112022c2c0860301ae16d405780a90356074c28f8f5e800734fc06d85ff0bfa1a9ca7285230bb9000604e83630002036c2fe86a50d4e055ca724001813a06a40cd80090002021c04580a10aae066403d8e190236000c6ca81670dea44c409a40a1810e022c3549361038e0e0c04fc3391c9102761b1809d0352027c1b18089011a022c7ad80db057e0e34046808901163d6c1b184a6813f0d8c04e80050112023404586a7013e3d6c7be80db1ad204841be8f69071e229204fc3630352027604680870116393c0d880db013a1aa435385091ad20a7a04ec087011a022c72781b1261e0ce4732409b8c863e6204cc0051149025e044808d011624a44c8890312ca067c97140959e7a3e1c85c40938d021a7a041c1330021014e00288ca805b0d7405a402baa360692013c00d016a13ba011c0050055006e0a381610046006c27b91e88047006c29981f88037006c28681f88037008c00d816105e60cb200dc005005e009c00d802d01a20584a63849f0046052c0418053021200641f5850280a700b402940838036009c01784f7023a00b4068845f0106006c017926507b5020e01683cf00a70114442402385e6006c01680050296143411381290126107c12580530106011406a814b04e6536c721802281270bcc0028161298e00bc0948027003600b406882370666073c1b3833904a20b2415c87cf0b3a024c01a800c8127199c4e386bf1369020606a91a080ef26c411a8a3480eb13cc8584073800a017a038c005006d008e0118995135207744d64023804616a4515406d83e2278a029c4fd00a6052c03b8ae880d74ff41c240558c3a0152031c1b929d5017e1198b8280bb1caca4f8259214d011e01a868a8077082c05e4025804a4a7201bc045003f007c01b8b712a4a011a00fc047006e2dc401d801f00ab44dc401401f8076007c5b58679164e2dcc0238aaf16de533ca258b028077011c30e8b6f0c16007c5b58679164e2dcc01b8b71155e50943fa8f4716060ce499b8367141e13e200fcb2716e6011c2d6803716e22abc927929d0752082c00f8f3707962d1c109867b25f6441401d872d0fea290c0c58b6f214e0964a4f860b1e8e4f74581401f808e00dc5b888bb00aa2dbc30e81bb003d0156023803716e24a745938b730b5a2abc165868f04760ce42eb8b030c1648aa024c60b284e1a9a023c0e3008e008401b8b71155e4ff4581829b164e0da477b920f0425011e1ae81de807b1a143e987d90e561b0401cd0a700e2501201bc03716d6018c45d8039008e0fac01e8039806a07d401c404781c62dbc5578035039648b45b98055164d00de01b8047007900de0238037249d011e02381a50c5e012402f92ec809301247838b02809306943179264808f22ec1f593d1006f00dc01ec1b716e500de1d48aaf0cee169c01e8a43006e2d1c05e820b007500de01e83a916e619f41e78037258e2d7a01ecb730d0600f45a382b3078e4bb4762403d88ae00f4023949f03de182c05e805d16e619f433b8215017e044a023c0bd04162abc2d3867704b207040e590be807b02f42d392210c0208541ae8668807734b406390c280733b145b9402baa7a09aa010c0051629007600e8005029100760de863b0ae25444354939328de41dc1ae801d0ce6156c56f8181030a0d2419390211ddd007600e939306ba41dc9b5857124d20084040846b001d008693490770ae254440b8401d837a18ec2b886a92726007495a855f038e41dc1a4802a803b15c4a8886a926d64e4c83b801d010205c48108325111100760bc801d0b4a00140778329029500762b89501000a4dac0de8039039a00ec00e80ef028e052c02684ed0042028201dc0390ae2540400292b50abe052c0c48184804300140de863b0ae25444354939315be071c0f98349259a008201cc1bd0c764e4c1e2907706923104015c0050ae254447b9906f24d10086872906e803b13cc0d38ade802f0014008c01d002208c400b802b138d005e00b86c30041005e00889b7002e27040e88021803a513c10e4017803a08c42f080948023007400889c10126271c00b89c5012a178403986c3136d005e00e80111382024c4e3868d00ea4ff44d889b9136a19e40be80e3043a16842a087e3136e50940b986f707621d441b1835d01e6269c03689b28023204400e801107d62712008c011138e3bdc00889c71372007414c91f301c626d49918173002e01ac9a39320802f26dc4dd801d137e4ebc72089bc8023004405e801d24aa0d9c4da803b02a900464dc89bf095e02f44068011033600f44db80170d1620ac01d80de802f007400b85a72a31007601c8ef7004226e4a8289c9003a27140248097136e011c4d389b5059651c204bd1f30071012601c801d138a025c0248144812f00e400e89c5004226e4a8289c9012e4c8c4df806b013a4ee204bc9a7007226ec01089b9003a2714a8289970f921ddc23381448073271c01c8035267626c201cc9c91d8a271a010c9bb003a271401089c10072))) (q (q (ReplayFast.packedGroup 6 0x21a011c02b0b45001e0028b25000a001c00893230041001e0448007005a06941b1835d0dfd001e00381a50059001e00381950059001e003800516c1001e0028b25004600b4003808906c600145808aad008e00d43e987d90e561b0401d8038800f00b40448363000a19fc02e8007017a082c5b285e5007a2ab202ec00516ca0dc4016867f01120d8c002808d155a4aec106941f0ea2182c105805c811b02241b1800505962ab2000c6d700010226044801681170ecc0304089800a02240eb8b24811300145204025834a03e40124085800a2dea030c08526460182042c085001201c2042c005163d01ae1658f7880a7014c01b406180c201fc0028afb26760182015c02b0b4a0694317825d011e4b443ab83a100d609bc21a8221017901ae0d284a1269a00ae01580f70112022c0358085000a00dc046806903ba28fa046c0470fa600d49e9408b80d602142774089800a021405a806b228102161ae8084810f12840d24085834a0d8c250407b86921662035c051034901a60028b2280af00145ad400180021b82029d3291699012e347823f0d1a1894a9093e08063071c0e486a8805b00145b3402580960692011c00516c9002e7948434800f001c002800b16ce00ac59b402183c200da005d1f302ed001e0028b68800707841094001800200843e9804700421f4c011800100160094018867f0d0a17940018007059a223c1f98880800f001c0168003004651cc44c4007813200c4010802d0006002c3fa80231e8e182c1088006805b000c0128001013200c401087d30cfe1a142ef800b0fea008c44682cd1d2645644c040038002026401087510062009416587d328ae001433f86850bca008c001951b115900960058001004a014c01688dc80a70094471801911b602640f088148097523416d80568017000404c800b0096234c01087d30cfe1a14484875100a60e441b380690e7a240a034c0010016012c46980210fa619fc34289090046177c47d934d0941014e011809900020b24a4689030596177c43d947311f5012e01087390046000404c80310cfe5214112845d000500c6002889a801700843e9800100621f54005808901160264000867d17be182c0108751232a0b24321865511c5002e044808b0132000433e8bdf00421f4c39c80230bda002c06180c1290a1cfc02587d48063234c012c0210fa642bc0004023834a0002010c6bd0003000404c4007800a21da000c007000207740eb8830800f4c8c02940018002001442a4003800a233a000c05326460d7400080030672022404680871cca06a47ba400180060004044808d010e0e1400380211212234c1b88022804300040018007070a02240468087004223a41b480239efa06a473740218002000c0038385011a0db4672808901164c02003c089011a23b4499891d11aa0dd48c687470e921e4c3fe92c922120aac48c40038112000c2b2800727fa008447688d5231a464c2274021800a4ff400380030aca0224045889f0126226a003c00112fa24cc0f0884a8007021c04580030046001c0d48e52800f0d8c003888b10fa07844044007800e23b4010800983c2005a003c025004600041b18089010e022c1a387450e5a1edc00480071f6225c49458289228a25b2004c3630002008c01280690ace022404583470e8a1edc3bb872d0e920d8c035803100f6002448c8929088a4a5c48840098112022c1a387410ea20e440f0800880f7021c04589852552248a035cfb10062248c0f0883a80630234045803080d302240468087011624cc44c8909068e1d143a4872d0f6e4aa44c88fb1131600c62fb865f0d2900960118003004a06a4035803100d101ae1b8837511d901a646a836d11a500c6043808b013d00960008087011606a401880691c96027c0124069810e022c04f83848063242449980870116395c07e8e4b06d2027c474402380060d8c01180950ab2098a012c699126624241b488e8804717fc1b182091f490026404881f05962102001c363000608241b180030012064c13b80e900624d42004c00300020d8c04480870bfe009471c8cd91f4200240348f970ca60df47b78645004501a62ff845900d6182425d402580060d8c69f802500d20ad4086805505c101ae23592f680d317b4034865508b101a600580c3018202240438e271c7a38ec715804b86e6488a012c0030bfe00041b18089010e009471a8cd51f360024329802306fa026c7b5400980020022012c3630002163c003802512da19e4004402385ba025a003c089010e022c03440038112022c21b8f610006001c011804b1eb901a648e897d0042222c4ba92e3254e4aa2025c08b0112334c000858f0011008e23584910122035a004c089011624744be93010041001e04580891eca0004003897d0d3201ac7aa40078112022c21b8363000e163c7ae40038112022c7b0843700020d8c044808b000600242c78f5d08d64bdc5f191ed2a06012c0928f451eae3a647b18d450b7205b441b40098112021c045891d12fa008444592e30e8a1cb402a92a912e9000e30584370112022c0038f5d0b1e0224046808b123a25f4010897125c64e0c2fa400186c602240458005013a4c4c00080030d521a949b083a500463d84004810f26a210dc044808b0c3e11641be8f5d1ea2163c48e888b059625d2004c3810011008e2fe80da8013) (ReplayFast.packedGroup 6 0x31c6f4401d803a008c01280270172023c6a94027a0f215247c44025818202f401640238046030405e8dca8047379c05c907e803b037c1ce80c30079006e06180c520e900363478008800701a4001806c80130004004400b8116006a004c00501a6002400680a5000a002c0228086801703a41ae80250046015c027828e80130094004800b000a3b6c02280d480170014076400986ba008c0048363000a014400e800a804b01cc004c00501d200240028edb009601fa00fc56501990036006858d0119006e05a862a801b012c002805f001a009c0ed8071004a4d34005801b007d00360138005006e001404a802503b6025c218800d067e02840438049003e3b6a024c04925bd0146025800500a20252013c045000a00dc006833f000a012c04a80510016169c012929d249e039c0fb81fd0af61662006c00d00470014049401b8862402a00cc05b270100361ae802680033bdc00c800b015e000405a80731dee008c2988019003601140068005010e002c1ae804b0cf21bfc0ed809101264f0c044403f800a025a011c00500463bdc00c800b015e000405a801b00be012c044803f01d60d7403e403f9dee009e00280d280473bdc00d817a8003001400d8ef702f6009c00080af007e008c01b403f816e017a013c03f06ba016477b80190036009a02ccef7003605ec011403f80363bdc03c4001800a006c77b817b0002008c006400180363bdc0bd803f008a005c1ae80591882000203cc04b02f6016604e831c807f3bdc01f8059015a02bc81e816509aa012c00d838b1dee0d740bd809d205d016601f8ef7015e006c06b83ac800301ec0258000807f3bdc00d80f2807b3e6485085492135006677b801b02f602bc77b801700324e849708059013e135401f8ec719c6411400d81671e424104a5b851f0a423ddc01e9043206e017c01b80970a9202ec3dd4059815e3bdc00c93a100f100660578ef700b2006403cc0ab0019016677b805900f2003418c80599dee016427580db0276050c00d8f3f06ba026c17c80d90ce9016606d813b1dee507c057801b078614341ae80e101de03440bd805881df03bc079c17b208903be00a855081c33bdc057801b013e31040bd8385013a40b206dd41f09d60c0c9c040af8a664b642758533003605d2047cddd0a92379a046c017000a023200dc0051dee006a046c0af006d01ee03d808e8037006c046814109d6026c1f1823707ea11fa00dc08d00360eb4056c017015a00da046d3a1006e50ac057801680f70784046405180f6025c04386790fc61ec4004802500a24e2c0ed407b80f619e402f80d5810e0224272809480f70254043833f000219e43f187b10aee19e402f80d5034654440ed401d810e0cfc000805f013600742b280db1db61a94354860b058e01ec04a946721f500768448087067e0004012809b1db60384077842f057a076c04a8365003a1a5404887491f3903be864802481b7021c19f8c41000101fe044801900fe034c1ae80db2236182c851809481b70114043866501b61bfc0ed407f812a01fc1b680ed86ba024a004c009006d03ae0488371012903a6002809481c3138c02b40078a36001a009c013025d037e6f886ef1ab1035e0bd80d681b73eb49af809281af14c402c40d18796195a02cc41f0046005400b8dad017e40e41cc93a1038a13ac79185250232034402c820106f1034e04a807f81a601fa06ac60b284e1aaa069c1d70021033602d800680c30fec03040cb88020182063c3ff00c1031620180608187102403040c1881a018205fc40500c102f6203806081770ff403040b98816018205bc4b100c102d62f080608163151c85c40078aba001a054c561000d02662b1800680df13ec003405b89e6001a00dc05b003501ae12f81be802716dc009405d8aca159c02e4001800209ec250400180d6017c0ed86110c1e182c13d80a1012600dc22b8099012a0b2c0378edb217e0a1c020933703ba0dac0f1800080df017c04a82cb04f60284049923500c212c403790a9012202c497c81dd015201fa037c7450e921cb410190a706ee002a035c27b0142076c02f809300d600dc062800b016a3b6c3f187cd0dee1ec43ce806f1e6e159488b8060816b0314844800a803f09ec620801f002d01ae049805f03b6022404a806b06da1974332935e816349947d6401f803e02be0f08094815b076403f40ab8096060a054d23500c202b42f0800a814b001404440a3800a52c41ee404b87d604dc002804b013500e625580608017002c01c40578016015a006c00b001902860059492813f002c09c409d801620f204dc00b1199026600588c8812f002c5a7409580162cba049c00b163502460058b0a811f002c575408d80162b3a044c00b170d021e0058ab480ff002c525402b8b02001a005c02b00fe002a015c02b00fe0f52000c001014500ae975802b000a2d7403f80052069017613e8006807b12cc003401d845a04541e2801d036a0d2401e4047875e018201ec0ab019500ee3e88006807300145bc40358cb207342d39474801f0d74007402d9a9a15246e24025803a001a011c5312095002e00580050d060184243805e801706940119539253a085410d82210b4e53fc00586fe80470184070802326762e62011c0230b46310499d85a300c22f0c0228abf24062f2c0168025171900b62d18045067e)) (q (ReplayFast.packedGroup 5 0x22c9e884ee80370114015803b0d520d340f940138002002486c8002801f001400480370012007c009801b15d2003c00e81ad004201e40388073004e00a47e99081203239cc7de81ed2a5e0a8c02040298116172c2774027803e002400d8ae9001e004c00e81ad016e065a010c00100050076000800529a600749958f0480270004007801b00e22ba4002802b002606b4096804d0b96042c09f8021000a4e3c87f8001027e1fa2009c001003e002428e802b0aca003c00d8ae9000a052c01e8013004e11e401c8047217600da009c001003e002428b800f0026147c002814b0256006c574851d007a00a42b280cf00e20cdc01c910d006d003e009801f00362ba4022816f296e003c337932b0a5e4e04000802b0aca2ba4002802709c615343c890ff09fe010c02340278002001409f8ae9008600860008009042601a42b281e101924432007c031008a19d400e8517001e01d2009c01b00f219c400985d8803b0004002947529a5004e0008005003e002400d80710ce2171c3398ae90a3a01f400e809908e6014c01380610042004a029c009000a014a00ec01f0a3a11ec03f401b803e006c23d85190a3a4cac42d807d003a01fe1d080230ec1007600e809880fb1aa402283530a5501ee0248020801b054c006407984860032039c24b001901c6124800c8037109c00d4023911e1474a88401b8036008a036c03101620d74a7340678b0e125c35240478116011c5a44057816601dc1b88a39010601a2027c0570d5a2cc201cc0f1007202dc54140298cf6013a012c2150051008e03380250045019e6e39081017e41c2031c35d01450186034808b008e3092013c02720fd0026a27800880ab0154004405fa3e60022020c04105061c5c38c87130e6a083c05a871480b700240068339000f0014003805706ba018200fc68d0011001e003805f003e00147668f2b02ce0042003c06100be001402d800700c60d7402b4063a0ca147c8314007801a15942b3835d00ae001c17b4061800a018202fc00500be01860bf805a80bf002434b805f0019007e004801f000a1a5c006814b00bf0ce4033401f8012003419c80050296069c002805f00ae00340a5805b025a017483180071e56066c7bf81b9022e018c381915b02ba1a0400f87fa80bf00141ae814a80bb056c57f80510d020c4a02dc00500b3012401b40578d9251aa028c06906e22bfa003c009067252dc28f80068087010c23c404f80124c8c0014049a6460022022d3fd001100fe02e84d4807b1b7c05380bb02623a9a014c0291e7d00b696584d4804b02e405d8dd28037006c06080bd0196370a00dc01b1b9a01846ec4023a11e) (q (ReplayFast.packedGroup 4 0x140008003000e0114004805706ba013a003c05f009200dc0058003001a07840008037061e2cb459880b70d020abc00387fb007e038a006c001006e002c1878003002a07845968b31016e02d4340800709020c4c006400b801201140008b09047a2be403b933706c62a8a004c0050092002c1b180088017075401b40098012017c000800f000a04fc0228003001601a45558b5d00a24cda005c001001e001409f80450006002c0428b29160a512c558400f800a017c03d8001008a000c00488a71662012401b80b700b60174006c4d5029e01bc00c93d1024e11a40544009800a012401b81e11659000e02f800f001a000c1d4800900764364010400d8002000c00f8045001e3f8c031800d0002000c0078fe3008a018c0128013000a13d427b842b1f5200ca009c0450006003c00f803b06c60ea41ae80dd0a5e4364000801f0006003c00980451fc6018c3548005004a219c910835d03e603941b3932b10b60b8c0718aab16b201ac58940138002001497a931307364d4401a81ac801f000c0008031003601b40b485a521f9000e0048045001e019404080670036000c1ae81f303d6004c036802f21fa00b42fc83e48027000400f8009001e0194001801b00ce13740838005035a00b47b9802303fd000e0008009001e019400d80130006) (ReplayFast.packedGroup 1 0x14000807b0021000602c800100d200440038aa5008a2be4001804b1662076451c805506ba038c9e28b0e800f0044024803703b20d8c51c4003802e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30757 : (runProg 6 (evenMask 217) (s30757,get4 s30757 0) p30757).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 51] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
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
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h16 h26 h28 h30 h44 h46 h54 h61 h64 h76 h84 h94 h96 h107 h115 h116
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u115 (R u107 Z3058 107) 115) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s30757 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3947,(R Z7663 u44 44),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R Z4853 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1824,Z5548,Z1824,Z1824⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6891 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u84 Z186 84),Z4207,(R Z7810 u116 116),(R u84 Z186 84)⟩,⟨Z1082,Z5005,Z1082,Z1082⟩,⟨(R u7 Z1986 7),Z5707,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3031 57),(R Z7033 u44 44),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4410,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u94 Z1320 94),(R Z5319 u26 26),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6725,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3443,Z7203,Z3443,Z3443⟩⟩,⟨⟨Z625,Z4691,Z625,Z625⟩,⟨Z1598,(R Z5414 u26 26),Z1598,Z1598⟩,⟨(R u107 Z2439 107),(R Z6819 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3696,(R Z7366 u44 44),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4002 u76 76),(R Z7716 u116 116),(R u65 Z25 65)⟩,⟨(R u84 Z906 84),(R Z4893 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1859,(R Z5597 u96 96),Z1859,Z1859⟩,⟨Z2854,Z6912,Z2854,Z2854⟩⟩,⟨⟨Z268,(R Z4260 u26 26),(R Z7846 u116 116),Z268⟩,⟨(R u7 Z1132 7),Z5056,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),Z5776,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7062,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4448 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1373,(R (R Z5341 u26 26) u96 96),Z1373,Z1373⟩,⟨(R u107 Z2224 107),(R Z6746 u116 116),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3517,(R Z7252 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z657,(R Z4748 u76 76),Z657,Z657⟩,⟨(R u65 Z1698 65),Z5443,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2512 57),Z6838,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3775,Z7396,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4039 u76 76),(R (R Z7759 u28 28) u44 44),(R u1 Z41 1)⟩,⟨(R u84 Z1002 84),(R Z4944 u26 26),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1902,(R Z5647 u96 96),Z1902,Z1902⟩,⟨Z2884,Z6953,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z309 7),(R Z4300 u26 26),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1171 71),Z5219,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2064,Z5858,Z2064,Z2064⟩,⟨Z3335,(R Z7124 u44 44),Z3335,Z3335⟩⟩,⟨⟨Z484,Z4488,Z484,Z484⟩,⟨Z1461,(R Z5361 u26 26),Z1461,Z1461⟩,⟨Z2282,Z6765,Z2282,Z2282⟩,⟨Z3591,(R (R Z7288 u44 44) u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4793 u26 26) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1744,Z5486,Z1744,Z1744⟩,⟨(R Z2586 u54 54),(R Z6854 u116 116),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3826,(R (R Z7562 u44 44) u116 116),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z88,Z4074,Z7786,Z88⟩,⟨Z1038,Z4977,Z1038,Z1038⟩,⟨(R (R Z1945 u46 46) u54 54),Z5680,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2939 57),(R Z6992 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4358,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1232 u96 96),Z5265,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2083,Z6497,Z2083,Z2083⟩,⟨Z3384,(R Z7154 u44 44),Z3384,Z3384⟩⟩,⟨⟨(R u107 Z535 107),Z4628,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5391 u26 26),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6799,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3647,Z7340,Z3647,Z3647⟩⟩,⟨⟨(R u16 Z777 16),(R Z4825 u76 76),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1764,(R Z5515 u96 96),Z1764,Z1764⟩,⟨Z2678,Z6871,Z2678,Z2678⟩,⟨Z3868,Z7617,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3983 u76 76),Z7672,(R u1 Z12 1)⟩,⟨Z859,(R Z4862 u76 76),Z859,Z859⟩,⟨Z1831,Z5574,Z1831,Z1831⟩,⟨(R Z2771 u125 125),Z6895,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4226,(R Z7817 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5019,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z5732,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7044,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4419,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1328,(R Z5324 u26 26),Z1328,Z1328⟩,⟨Z2166,Z6730,Z2166,Z2166⟩,⟨Z3456,Z7227,Z3456,Z3456⟩⟩,⟨⟨Z635,Z4716,Z635,Z635⟩,⟨(R Z1603 u96 96),Z5419,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u107 Z2446 107),Z6823,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3712,Z7372,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4010 u76 76),(R Z7735 u28 28),(R u65 Z29 65)⟩,⟨(R Z938 u20 20),(R Z4921 u26 26),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1868 u116 116),(R Z5615 u96 96),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u115 Z2858 115),Z6920,(R u115 Z2858 115),(R u115 Z2858 115)⟩⟩,⟨⟨Z286,(R Z4265 u26 26),Z286,Z286⟩,⟨(R u7 Z1141 7),(R Z5197 u26 26),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2036,Z5786,Z2036,Z2036⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),Z7084,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4459 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,(R (R Z5346 u26 26) u96 96),Z1384,Z1384⟩,⟨(R (R u107 Z2238 107) u123 123),Z6752,(R (R u107 Z2238 107) u123 123),(R (R u107 Z2238 107) u123 123)⟩,⟨Z3527,Z7258,Z3527,Z3527⟩⟩,⟨⟨(R u94 Z686 94),(R (R Z4771 u76 76) u96 96),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1712,Z5448,Z1712,Z1712⟩,⟨(R u121 Z2541 121),(R Z6842 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3782,(R Z7508 u44 44),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4046 u76 76),(R (R Z7763 u28 28) u44 44),(R u1 Z45 1)⟩,⟨(R u84 Z1010 84),(R Z4949 u26 26),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1911,Z5653,Z1911,Z1911⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6972 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4305 u26 26),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1182,Z5234,Z1182,Z1182⟩,⟨Z2071,Z5869,Z2071,Z2071⟩,⟨Z3351,(R (R Z7135 u28 28) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R Z488 u76 76),Z4506,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u94 Z1474 94),(R Z5367 u26 26),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2310,(R Z6769 u28 28),Z2310,Z2310⟩,⟨Z3596,(R Z7316 u44 44),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4798 u26 26) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1751,Z5493,Z1751,Z1751⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6859 u44 44),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3833,(R Z7592 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4094,(R Z7791 u44 44),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1049,(R Z4987 u96 96),Z1049,Z1049⟩,⟨Z1951,Z5685,Z1951,Z1951⟩,⟨(R u57 Z2946 57),(R (R Z6997 u28 28) u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4367,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1268 121),Z5289,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2100 57),(R Z6621 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3390,(R Z7159 u44 44),Z3390,Z3390⟩⟩,⟨⟨Z548,Z4644,Z548,Z548⟩,⟨Z1554,(R Z5396 u26 26),Z1554,Z1554⟩,⟨Z2411,(R Z6804 u116 116),Z2411,Z2411⟩,⟨Z3661,Z7347,Z3661,Z3661⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4835 u76 76) u96 96),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R Z1790 u43 43) u51 51),Z5521,(R (R Z1790 u43 43) u51 51),(R (R Z1790 u43 43) u51 51)⟩,⟨(R (R Z2689 u20 20) u51 51),(R Z6876 u116 116),(R (R Z2689 u20 20) u51 51),(R (R Z2689 u20 20) u51 51)⟩,⟨Z3876,(R Z7639 u44 44),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3988 u26 26) u76 76),Z7698,(R u1 Z16 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4881 u76 76),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1845,Z5584,Z1845,Z1845⟩,⟨Z2829,(R Z6899 u116 116),Z2829,Z2829⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4240,(R Z7827 u44 44),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,Z5038,Z1105,Z1105⟩,⟨(R u71 Z2007 71),Z5747,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3120 u122 122) u123 123) u128 128),(R Z7049 u44 44),(R (R (R Z3120 u122 122) u123 123) u128 128),(R (R (R Z3120 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z387,(R Z4427 u96 96),Z387,Z387⟩,⟨Z1352,(R Z5328 u26 26),Z1352,Z1352⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z6738 u28 28),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3472,Z7233,Z3472,Z3472⟩⟩,⟨⟨Z646,Z4727,Z646,Z646⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5429,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6829 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3737,Z7378,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4023 u76 76),(R Z7741 u28 28),(R u65 Z33 65)⟩,⟨(R u115 (R u84 Z947 84) 115),Z4935,(R u115 (R u84 Z947 84) 115),(R u115 (R u84 Z947 84) 115)⟩,⟨Z1879,(R Z5632 u96 96),Z1879,Z1879⟩,⟨(R u115 Z2863 115),Z6925,(R u115 Z2863 115),(R u115 Z2863 115)⟩⟩,⟨⟨Z294,(R Z4272 u26 26),Z294,Z294⟩,⟨(R u7 Z1148 7),(R Z5202 u26 26),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2047,Z5835,Z2047,Z2047⟩,⟨Z3321,Z7096,Z3321,Z3321⟩⟩,⟨⟨Z447,(R Z4466 u96 96),Z447,Z447⟩,⟨(R Z1392 u123 123),(R (R Z5351 u26 26) u96 96),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u107 Z2269 107),Z6756,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3545,Z7265,Z3545,Z3545⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R Z4784 u26 26) u76 76),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1724,Z5453,Z1724,Z1724⟩,⟨(R u121 (R u115 Z2548 115) 121),(R (R Z6846 u28 28) u116 116),(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,⟨Z3801,(R Z7518 u44 44),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4057 u26 26),Z7771,(R u65 Z65 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4953 u96 96),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1921,Z5660,Z1921,Z1921⟩,⟨Z2914,(R Z6978 u44 44),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z319 71),(R Z4312 u26 26),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1203 u20 20),(R Z5246 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2075,Z6029,Z2075,Z2075⟩,⟨Z3357,(R Z7143 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z493,Z4540,Z493,Z493⟩,⟨(R u94 Z1481 94),(R Z5374 u26 26),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6773,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3615,Z7332,Z3615,Z3615⟩⟩,⟨⟨(R u16 Z759 16),(R Z4807 u76 76),(R u16 Z759 16),(R u16 Z759 16)⟩,⟨Z1756,Z5503,Z1756,Z1756⟩,⟨(R u115 Z2655 115),Z6863,(R u115 Z2655 115),(R u115 Z2655 115)⟩,⟨Z3858,Z7605,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4110,Z7798,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1070,Z4991,Z1070,Z1070⟩,⟨(R (R Z1971 u110 110) u118 118),Z5694,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u121 Z2962 121),(R Z7007 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4374,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u121 Z1276 121),Z5308,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2119 121),Z6715,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3417,(R Z7169 u44 44),Z3417,Z3417⟩⟩,⟨⟨Z602,Z4659,Z602,Z602⟩,⟨Z1560,(R Z5401 u26 26),Z1560,Z1560⟩,⟨Z2430,Z6810,Z2430,Z2430⟩,⟨Z3668,Z7352,Z3668,Z3668⟩⟩,⟨⟨(R u1 Z823 1),(R Z4839 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u115 Z1797 115),Z5526,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6881 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3880,(R Z7647 u28 28),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3994 u76 76),Z7707,(R u65 Z20 65)⟩,⟨(R u84 Z901 84),(R Z4887 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1851,(R Z5591 u96 96),Z1851,Z1851⟩,⟨(R Z2850 u51 51),Z6905,(R Z2850 u51 51),(R Z2850 u51 51)⟩⟩,⟨⟨Z261,Z4251,(R Z7832 u116 116),Z261⟩,⟨(R u94 Z1116 94),Z5044,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u71 Z2016 71),Z5768,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3231,Z7056,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z415 65),(R Z4439 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1364 u28 28),(R Z5336 u26 26),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2217 107),Z6742,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3501,Z7243,Z3501,Z3501⟩⟩,⟨⟨Z651,(R Z4739 u76 76),Z651,Z651⟩,⟨(R u65 Z1689 65),(R Z5437 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),Z6833,(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,⟨Z3757,(R Z7390 u116 116),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4028 u76 76),(R (R Z7750 u28 28) u44 44),(R u1 Z37 1)⟩,⟨(R u84 Z997 84),(R (R Z4939 u26 26) u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1897,(R Z5637 u96 96),Z1897,Z1897⟩,⟨(R u115 Z2868 115),Z6929,(R u115 Z2868 115),(R u115 Z2868 115)⟩⟩,⟨⟨Z298,(R Z4286 u26 26),Z298,Z298⟩,⟨(R u71 Z1163 71),(R Z5209 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2055,Z5848,Z2055,Z2055⟩,⟨Z3327,Z7112,Z3327,Z3327⟩⟩,⟨⟨Z472,Z4473,Z472,Z472⟩,⟨(R u84 Z1429 84),(R Z5356 u26 26),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u107 Z2274 107),(R Z6760 u44 44),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3574,(R Z7274 u44 44),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4788 u26 26) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1735,Z5467,Z1735,Z1735⟩,⟨Z2576,Z6850,Z2576,Z2576⟩,⟨Z3818,Z7531,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4065,Z7777,(R u65 Z69 65)⟩,⟨Z1023,Z4964,Z1023,Z1023⟩,⟨Z1925,Z5666,Z1925,Z1925⟩,⟨(R (R Z2928 u118 118) u128 128),Z6983,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),Z4322,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1215 84),Z5252,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2079,Z6281,Z2079,Z2079⟩,⟨Z3375,(R Z7148 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R Z515 u43 43),Z4568,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5379 u26 26),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2339,(R Z6777 u116 116),Z2339,Z2339⟩,⟨Z3635,Z7336,Z3635,Z3635⟩⟩,⟨⟨(R u16 Z771 16),(R (R Z4813 u76 76) u96 96),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1760,Z5507,Z1760,Z1760⟩,⟨(R (R (R u115 Z2663 115) u116 116) u123 123),(R Z6867 u116 116),(R (R (R u115 Z2663 115) u116 116) u123 123),(R (R (R u115 Z2663 115) u116 116) u123 123)⟩,⟨Z3862,Z7612,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4192 u26 26),Z7803,(R Z164 u20 20)⟩,⟨Z1075,Z4996,Z1075,Z1075⟩,⟨(R (R Z1976 u110 110) u118 118),Z5702,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7020 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4396,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1282,(R (R Z5314 u26 26) u96 96),Z1282,Z1282⟩,⟨(R u121 Z2126 121),(R Z6721 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3427,Z7179,Z3427,Z3427⟩⟩,⟨⟨Z618,Z4668,Z618,Z618⟩,⟨Z1592,(R Z5406 u26 26),Z1592,Z1592⟩,⟨(R u107 Z2434 107),(R Z6814 u44 44),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3677,(R (R Z7358 u28 28) u44 44),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z843 65),(R Z4846 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,Z5531,Z1818,Z1818⟩,⟨Z2757,Z6887,Z2757,Z2757⟩,⟨Z3884,Z7654,Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3966,Z7668,(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R Z4856 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1825,Z5549,Z1825,Z1825⟩,⟨(R (R Z2767 u118 118) u125 125),Z6892,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R Z189 u76 76),Z4210,(R (R Z7813 u44 44) u116 116),(R Z189 u76 76)⟩,⟨Z1088,Z5009,Z1088,Z1088⟩,⟨(R u7 Z1987 7),Z5714,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3071,Z7037,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z361 71),Z4411,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1322,(R Z5320 u26 26),Z1322,Z1322⟩,⟨(R Z2161 u46 46),(R Z6727 u44 44),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3445,Z7204,Z3445,Z3445⟩⟩,⟨⟨Z626,Z4710,Z626,Z626⟩,⟨(R Z1600 u96 96),(R Z5415 u26 26),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u107 Z2440 107),Z6820,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3707,Z7367,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4004 u76 76),(R (R Z7728 u44 44) u116 116),(R u65 Z26 65)⟩,⟨Z915,(R Z4899 u76 76),Z915,Z915⟩,⟨Z1862,(R Z5598 u96 96),Z1862,Z1862⟩,⟨Z2855,(R Z6913 u44 44),Z2855,Z2855⟩⟩,⟨⟨Z269,(R (R Z4262 u26 26) u96 96),(R (R Z7849 u44 44) u116 116),Z269⟩,⟨(R u7 Z1135 7),(R Z5193 u26 26),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),Z5777,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3257,Z7063,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z427 65),(R Z4455 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1375,(R (R Z5342 u26 26) u96 96),Z1375,Z1375⟩,⟨(R u107 Z2226 107),Z6748,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3519,(R (R Z7253 u28 28) u44 44),Z3519,Z3519⟩⟩,⟨⟨(R u16 Z663 16),(R Z4749 u76 76),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u65 Z1703 65),Z5444,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2524 57),(R Z6839 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3776,Z7494,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4040 u76 76),(R Z7760 u28 28),(R u1 Z42 1)⟩,⟨(R u84 Z1004 84),(R Z4945 u26 26),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1903,(R Z5648 u96 96),Z1903,Z1903⟩,⟨Z2885,(R Z6955 u44 44),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z310 7),(R Z4301 u26 26),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1172 71),Z5221,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2067,Z5860,Z2067,Z2067⟩,⟨Z3337,(R Z7128 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z485,Z4490,Z485,Z485⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5362 u26 26),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2285,Z6766,Z2285,Z2285⟩,⟨Z3593,(R Z7290 u116 116),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4795 u26 26) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1746,Z5488,Z1746,Z1746⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6856,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3827,Z7571,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4076,(R Z7787 u44 44),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1041,Z4978,Z1041,Z1041⟩,⟨(R (R Z1948 u46 46) u54 54),Z5681,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),(R Z6994 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4359,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1235,Z5266,Z1235,Z1235⟩,⟨(R u57 Z2089 57),(R Z6549 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3385,Z7155,Z3385,Z3385⟩⟩,⟨⟨(R u107 Z538 107),Z4636,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5393 u26 26),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R Z2347 u125 125),Z6800,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3649,(R Z7341 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4828 u76 76) u96 96),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1787 u43 43),(R Z5517 u96 96),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2680,(R Z6872 u116 116),Z2680,Z2680⟩,⟨Z3873,(R (R Z7628 u44 44) u116 116),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3984 u76 76),(R (R Z7683 u44 44) u116 116),(R u1 Z13 1)⟩,⟨Z864,(R Z4865 u76 76),Z864,Z864⟩,⟨Z1834,Z5575,Z1834,Z1834⟩,⟨Z2825,Z6896,Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4227,(R Z7821 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5033,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z5736,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7046,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z4420,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u94 Z1331 94),(R Z5325 u26 26),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2171,Z6731,Z2171,Z2171⟩,⟨Z3469,Z7229,Z3469,Z3469⟩⟩,⟨⟨Z638,Z4719,Z638,Z638⟩,⟨(R Z1604 u96 96),Z5421,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2451,Z6826,Z2451,Z2451⟩,⟨Z3713,(R Z7373 u44 44),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4018 u76 76),(R Z7736 u28 28),(R u65 Z30 65)⟩,⟨(R (R Z940 u20 20) u51 51),(R Z4924 u96 96),(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,⟨(R Z1869 u116 116),(R Z5616 u96 96),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2859,Z6921,Z2859,Z2859⟩⟩,⟨⟨Z288,(R Z4266 u26 26),Z288,Z288⟩,⟨(R u7 Z1143 7),(R Z5198 u26 26),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2041,Z5825,Z2041,Z2041⟩,⟨(R (R Z3261 u125 125) u128 128),Z7089,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z436,(R Z4460 u96 96),Z436,Z436⟩,⟨(R Z1389 u123 123),(R (R Z5348 u26 26) u96 96),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R (R u107 Z2239 107) u123 123),Z6753,(R (R u107 Z2239 107) u123 123),(R (R u107 Z2239 107) u123 123)⟩,⟨Z3528,Z7260,Z3528,Z3528⟩⟩,⟨⟨(R u94 Z695 94),(R Z4772 u76 76),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1713,Z5450,Z1713,Z1713⟩,⟨(R u121 Z2542 121),(R Z6843 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3793,(R Z7510 u116 116),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4047 u76 76),(R (R (R Z7764 u28 28) u44 44) u116 116),(R u65 Z62 65)⟩,⟨(R u84 Z1013 84),(R Z4950 u26 26),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1914,Z5655,Z1914,Z1914⟩,⟨(R (R Z2900 u54 54) u64 64),Z6973,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4307 u26 26),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1197,(R Z5240 u96 96),Z1197,Z1197⟩,⟨Z2072,Z5871,Z2072,Z2072⟩,⟨Z3352,Z7137,Z3352,Z3352⟩⟩,⟨⟨(R Z489 u76 76),Z4507,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u94 Z1475 94),(R Z5369 u26 26),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6770,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3611,Z7320,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z748 71),(R Z4799 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1752,Z5496,Z1752,Z1752⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6860,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3837,(R (R Z7593 u28 28) u44 44),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4096,(R (R Z7792 u44 44) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1058,(R Z4988 u96 96),Z1058,Z1058⟩,⟨Z1954,Z5687,Z1954,Z1954⟩,⟨(R u57 Z2947 57),Z7001,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4368,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1270 121),Z5296,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6645 u116 116),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3412,(R Z7161 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u16 Z551 16),Z4650,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1556,(R Z5397 u26 26),Z1556,Z1556⟩,⟨(R Z2423 u43 43),Z6805,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3663,Z7348,Z3663,Z3663⟩⟩,⟨⟨Z811,(R (R Z4836 u76 76) u96 96),Z811,Z811⟩,⟨(R (R Z1791 u43 43) u51 51),Z5522,(R (R Z1791 u43 43) u51 51),(R (R Z1791 u43 43) u51 51)⟩,⟨(R (R Z2691 u20 20) u51 51),(R Z6878 u44 44),(R (R Z2691 u20 20) u51 51),(R (R Z2691 u20 20) u51 51)⟩,⟨Z3877,(R Z7641 u116 116),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3990 u76 76),Z7699,(R u1 Z17 1)⟩,⟨(R u84 Z892 84),(R Z4883 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1846,Z5586,Z1846,Z1846⟩,⟨(R Z2847 u51 51),Z6900,(R Z2847 u51 51),(R Z2847 u51 51)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4242,(R (R Z7828 u44 44) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u94 Z1107 94),Z5039,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u71 Z2010 71),Z5748,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7050,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4428 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,(R Z5330 u26 26),Z1358,Z1358⟩,⟨(R (R Z2187 u110 110) u122 122),Z6739,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3489,(R Z7236 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z647,Z4732,Z647,Z647⟩,⟨(R u1 Z1663 1),Z5430,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2485,Z6830,Z2485,Z2485⟩,⟨Z3739,(R Z7379 u44 44),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4024 u76 76),(R Z7743 u28 28),(R u65 Z34 65)⟩,⟨(R u84 Z948 84),Z4936,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1893,(R Z5634 u96 96),Z1893,Z1893⟩,⟨(R u115 Z2864 115),Z6926,(R u115 Z2864 115),(R u115 Z2864 115)⟩⟩,⟨⟨Z295,(R Z4274 u26 26),Z295,Z295⟩,⟨(R u7 Z1149 7),(R Z5204 u26 26),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2048,Z5837,Z2048,Z2048⟩,⟨Z3322,(R Z7103 u44 44),Z3322,Z3322⟩⟩,⟨⟨Z453,(R Z4467 u96 96),Z453,Z453⟩,⟨(R Z1393 u123 123),(R Z5352 u26 26),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u107 Z2270 107),Z6757,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3546,(R Z7268 u44 44),Z3546,Z3546⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R Z4785 u26 26) u76 76),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1726,Z5461,Z1726,Z1726⟩,⟨(R u121 Z2550 121),(R Z6847 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3803,(R Z7520 u116 116),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4058 u26 26),(R Z7772 u44 44),(R u65 Z66 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4954,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1922,Z5661,Z1922,Z1922⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z6979,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z4315,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1205 u20 20),Z5247,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2076,Z6245,Z2076,Z2076⟩,⟨Z3359,Z7145,Z3359,Z3359⟩⟩,⟨⟨Z496,Z4544,Z496,Z496⟩,⟨Z1485,(R Z5375 u26 26),Z1485,Z1485⟩,⟨Z2332,Z6774,Z2332,Z2332⟩,⟨Z3616,(R Z7333 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u16 Z761 16),(R Z4810 u76 76),(R u16 Z761 16),(R u16 Z761 16)⟩,⟨Z1757,Z5504,Z1757,Z1757⟩,⟨(R u115 Z2658 115),Z6864,(R u115 Z2658 115),(R u115 Z2658 115)⟩,⟨Z3859,Z7607,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z141,Z4112,(R Z7799 u44 44),Z141⟩,⟨Z1072,Z4992,Z1072,Z1072⟩,⟨(R Z1973 u118 118),Z5695,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2963 121),Z7011,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4376,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),Z5310,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6717,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3422,(R Z7170 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z605,Z4662,Z605,Z605⟩,⟨Z1563,(R Z5402 u26 26),Z1563,Z1563⟩,⟨Z2431,Z6811,Z2431,Z2431⟩,⟨Z3670,(R Z7355 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u1 Z825 1),(R Z4841 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u115 (R u107 Z1799 107) 115),Z5528,(R u115 (R u107 Z1799 107) 115),(R u115 (R u107 Z1799 107) 115)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6883 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3881,(R (R Z7648 u28 28) u44 44),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3996 u76 76),(R Z7708 u44 44),(R u65 Z21 65)⟩,⟨(R u84 Z903 84),(R Z4888 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1853,(R Z5592 u96 96),Z1853,Z1853⟩,⟨(R Z2851 u51 51),Z6906,(R Z2851 u51 51),(R Z2851 u51 51)⟩⟩,⟨⟨Z262,(R Z4255 u26 26),(R Z7835 u116 116),Z262⟩,⟨(R u94 Z1119 94),Z5045,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u71 Z2018 71),Z5771,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7059,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4440 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1367,(R Z5338 u26 26),Z1367,Z1367⟩,⟨(R u107 Z2219 107),Z6743,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3503,(R Z7248 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z652,(R Z4741 u76 76),Z652,Z652⟩,⟨(R u65 Z1692 65),(R Z5440 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z6835 u44 44),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3759,Z7391,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4035 u76 76),(R (R Z7752 u28 28) u116 116),(R u1 Z38 1)⟩,⟨(R u84 Z998 84),(R Z4940 u26 26),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1898,(R Z5640 u96 96),Z1898,Z1898⟩,⟨(R u115 Z2869 115),(R Z6930 u116 116),(R u115 Z2869 115),(R u115 Z2869 115)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4288 u26 26),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),Z5210,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2058,Z5850,Z2058,Z2058⟩,⟨Z3328,Z7113,Z3328,Z3328⟩⟩,⟨⟨Z473,Z4475,Z473,Z473⟩,⟨(R u84 Z1435 84),(R Z5357 u26 26),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u107 Z2276 107),Z6761,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3575,Z7275,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4789 u26 26) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1739,Z5470,Z1739,Z1739⟩,⟨(R Z2581 u54 54),Z6851,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3823,Z7538,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4068,(R Z7778 u44 44),(R u65 Z70 65)⟩,⟨Z1025,Z4965,Z1025,Z1025⟩,⟨Z1928,Z5668,Z1928,Z1928⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z6988 u44 44),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),Z4343,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1221 84),Z5255,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2080,Z6449,Z2080,Z2080⟩,⟨Z3376,(R Z7150 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R Z518 u43 43),Z4576,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5380 u26 26),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6794,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3642,Z7337,Z3642,Z3642⟩⟩,⟨⟨(R u16 Z772 16),(R Z4820 u76 76),(R u16 Z772 16),(R u16 Z772 16)⟩,⟨Z1761,Z5508,Z1761,Z1761⟩,⟨(R (R (R u115 Z2664 115) u116 116) u123 123),Z6868,(R (R (R u115 Z2664 115) u116 116) u123 123),(R (R (R u115 Z2664 115) u116 116) u123 123)⟩,⟨Z3863,Z7613,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4199,(R Z7806 u116 116),(R Z166 u20 20)⟩,⟨Z1076,Z4999,Z1076,Z1076⟩,⟨Z1977,Z5703,Z1977,Z1977⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7023 u44 44),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4399,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u94 Z1315 94),(R Z5315 u26 26),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u121 Z2128 121),Z6722,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3428,Z7181,Z3428,Z3428⟩⟩,⟨⟨Z620,Z4670,Z620,Z620⟩,⟨Z1594,(R Z5407 u26 26),Z1594,Z1594⟩,⟨Z2435,Z6815,Z2435,Z2435⟩,⟨Z3689,Z7362,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z845 65),(R Z4847 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,Z5539,Z1819,Z1819⟩,⟨Z2758,Z6888,Z2758,Z2758⟩,⟨Z3885,Z7655,Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3974 u76 76),(R Z7669 u44 44),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R Z4857 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1828,Z5550,Z1828,Z1828⟩,⟨(R (R Z2769 u118 118) u125 125),Z6893,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z194,Z4212,(R Z7814 u44 44),Z194⟩,⟨(R (R Z1098 u30 30) u54 54),Z5010,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z5715,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7041,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4412,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u94 Z1325 94),(R Z5321 u26 26),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6728,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3446,Z7208,Z3446,Z3446⟩⟩,⟨⟨Z629,Z4711,Z629,Z629⟩,⟨(R Z1601 u96 96),(R Z5416 u26 26),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2443,Z6821,Z2443,Z2443⟩,⟨Z3708,Z7369,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4006 u76 76),(R Z7733 u28 28),(R u65 Z27 65)⟩,⟨Z917,(R Z4901 u76 76),Z917,Z917⟩,⟨(R Z1865 u116 116),(R Z5602 u96 96),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u115 Z2856 115),(R Z6915 u116 116),(R u115 Z2856 115),(R u115 Z2856 115)⟩⟩,⟨⟨Z270,(R (R Z4263 u26 26) u96 96),(R (R Z7851 u44 44) u116 116),Z270⟩,⟨(R u7 Z1137 7),(R (R Z5195 u26 26) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,Z5783,Z2030,Z2030⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z7064 u44 44),(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4456 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1378,(R (R Z5344 u26 26) u96 96),Z1378,Z1378⟩,⟨(R u107 Z2233 107),Z6750,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3522,(R Z7254 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4750 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z5446,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u115 Z2535 115) 121),(R Z6840 u28 28),(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩,⟨Z3778,Z7503,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4042 u76 76),(R (R Z7761 u28 28) u116 116),(R u1 Z43 1)⟩,⟨(R u84 Z1007 84),(R Z4946 u26 26),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1905,(R Z5650 u96 96),Z1905,Z1905⟩,⟨Z2888,(R Z6957 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z312 7),(R Z4303 u26 26),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1174 71),(R Z5222 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2068,Z5861,Z2068,Z2068⟩,⟨Z3339,(R Z7130 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z486,Z4492,Z486,Z486⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5363 u26 26),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2294 u76 76),Z6767,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3594,Z7308,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4796 u26 26) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1749,Z5491,Z1749,Z1749⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6857,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3829,(R Z7588 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4080,Z7788,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,(R Z4979 u96 96),Z1044,Z1044⟩,⟨(R (R Z1949 u46 46) u54 54),Z5683,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2941 57),(R Z6995 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4360,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),Z5271,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2091 57),Z6577,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3386,(R Z7156 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R Z540 u76 76),Z4639,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z5394 u26 26),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2401,(R Z6802 u44 44),Z2401,Z2401⟩,⟨Z3651,Z7342,Z3651,Z3651⟩⟩,⟨⟨(R u16 Z779 16),(R (R Z4832 u76 76) u96 96),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R Z1788 u51 51),(R Z5518 u96 96),(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨Z2683,(R Z6874 u44 44),Z2683,Z2683⟩,⟨Z3874,Z7634,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3985 u26 26) u76 76),(R Z7688 u28 28),(R u1 Z14 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z4866 u76 76),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1837,Z5576,Z1837,Z1837⟩,⟨Z2827,(R Z6897 u44 44),Z2827,Z2827⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4231,(R Z7823 u44 44),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,Z5034,Z1103,Z1103⟩,⟨(R u7 Z1996 7),Z5740,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128),Z7047,(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4422 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1338 u122 122),(R Z5326 u26 26),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2177,Z6732,Z2177,Z2177⟩,⟨Z3470,Z7231,Z3470,Z3470⟩⟩,⟨⟨Z641,Z4722,Z641,Z641⟩,⟨Z1605,Z5425,Z1605,Z1605⟩,⟨Z2454,(R Z6827 u116 116),Z2454,Z2454⟩,⟨Z3733,(R Z7375 u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4020 u76 76),(R (R Z7737 u28 28) u44 44),(R u65 Z31 65)⟩,⟨(R (R Z942 u20 20) u51 51),Z4925,(R (R Z942 u20 20) u51 51),(R (R Z942 u20 20) u51 51)⟩,⟨(R Z1870 u116 116),(R Z5629 u96 96),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2860,Z6923,Z2860,Z2860⟩⟩,⟨⟨Z289,(R Z4267 u26 26),Z289,Z289⟩,⟨(R u7 Z1145 7),(R Z5200 u26 26),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2042,Z5826,Z2042,Z2042⟩,⟨Z3318,Z7090,Z3318,Z3318⟩⟩,⟨⟨Z440,(R Z4462 u96 96),Z440,Z440⟩,⟨(R Z1390 u123 123),(R (R Z5349 u26 26) u96 96),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R (R u107 Z2240 107) u123 123),(R Z6754 u28 28),(R (R u107 Z2240 107) u123 123),(R (R u107 Z2240 107) u123 123)⟩,⟨Z3531,Z7262,Z3531,Z3531⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z4777 u76 76),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1717,Z5451,Z1717,Z1717⟩,⟨(R u121 (R u115 Z2544 115) 121),(R (R Z6844 u28 28) u44 44),(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,⟨Z3799,Z7513,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4048 u76 76),Z7769,(R u65 Z63 65)⟩,⟨(R u84 Z1017 84),(R Z4951 u26 26),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1919,Z5657,Z1919,Z1919⟩,⟨(R (R Z2902 u54 54) u64 64),Z6975,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4308 u26 26),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1198,(R Z5244 u96 96),Z1198,Z1198⟩,⟨Z2073,Z5872,Z2073,Z2073⟩,⟨Z3353,Z7140,Z3353,Z3353⟩⟩,⟨⟨(R Z490 u76 76),Z4508,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u94 Z1476 94),(R Z5370 u26 26),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6771,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3613,Z7325,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4800 u76 76) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1753,Z5497,Z1753,Z1753⟩,⟨(R u115 Z2651 115),(R Z6861 u116 116),(R u115 Z2651 115),(R u115 Z2651 115)⟩,⟨Z3840,Z7597,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4100,(R Z7796 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1060,(R Z4989 u96 96),Z1060,Z1060⟩,⟨Z1957,Z5690,Z1957,Z1957⟩,⟨(R (R u57 Z2948 57) u61 61),Z7002,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z334,(R Z4371 u96 96),Z334,Z334⟩,⟨(R u121 Z1271 121),Z5300,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2115 121),Z6713,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3413,(R Z7165 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u16 Z557 16),Z4651,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1557,(R Z5399 u26 26),Z1557,Z1557⟩,⟨(R Z2427 u43 43),(R Z6808 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3665,(R Z7349 u44 44),Z3665,Z3665⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4837 u76 76) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1793 107),Z5524,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2719,(R (R Z6879 u44 44) u116 116),Z2719,Z2719⟩,⟨Z3878,(R Z7643 u28 28),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3991 u76 76),(R Z7703 u116 116),(R u1 Z18 1)⟩,⟨(R u84 Z894 84),(R Z4885 u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1848,(R Z5588 u96 96),Z1848,Z1848⟩,⟨(R Z2848 u51 51),Z6901,(R Z2848 u51 51),(R Z2848 u51 51)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4244,(R Z7829 u44 44),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u94 Z1110 94),Z5040,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u71 Z2012 71),Z5750,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7051 u116 116),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4430 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1359,(R Z5333 u26 26),Z1359,Z1359⟩,⟨(R (R Z2188 u110 110) u122 122),Z6740,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3498,Z7239,Z3498,Z3498⟩⟩,⟨⟨Z649,(R Z4734 u76 76),Z649,Z649⟩,⟨(R u1 Z1666 1),(R Z5431 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6831,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3754,(R Z7384 u44 44),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z35,(R Z4026 u76 76),(R (R Z7746 u28 28) u116 116),Z35⟩,⟨(R u115 (R u84 Z950 84) 115),(R Z4937 u26 26),(R u115 (R u84 Z950 84) 115),(R u115 (R u84 Z950 84) 115)⟩,⟨Z1894,(R Z5635 u96 96),Z1894,Z1894⟩,⟨Z2865,Z6927,Z2865,Z2865⟩⟩,⟨⟨Z296,(R Z4276 u26 26),Z296,Z296⟩,⟨(R u71 Z1158 71),(R Z5206 u26 26),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2052,Z5840,Z2052,Z2052⟩,⟨Z3323,Z7109,Z3323,Z3323⟩⟩,⟨⟨(R Z461 u26 26),(R Z4468 u96 96),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u84 Z1422 84),(R Z5353 u26 26),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u107 Z2271 107),Z6758,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3547,(R Z7270 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R (R Z4786 u26 26) u76 76) u96 96),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1729,Z5462,Z1729,Z1729⟩,⟨(R u121 Z2551 121),Z6848,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3805,(R Z7522 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4059 u26 26),(R Z7774 u116 116),(R u65 Z67 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4960,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1923,Z5664,Z1923,Z1923⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z6980 u116 116),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4319 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1207 u20 20),Z5248,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2077,Z6273,Z2077,Z2077⟩,⟨Z3372,Z7146,Z3372,Z3372⟩⟩,⟨⟨Z499,Z4548,Z499,Z499⟩,⟨Z1487,(R Z5376 u26 26),Z1487,Z1487⟩,⟨Z2334,(R Z6775 u44 44),Z2334,Z2334⟩,⟨Z3619,Z7334,Z3619,Z3619⟩⟩,⟨⟨(R u16 Z764 16),(R Z4811 u76 76),(R u16 Z764 16),(R u16 Z764 16)⟩,⟨Z1758,Z5505,Z1758,Z1758⟩,⟨(R (R (R u115 Z2660 115) u116 116) u123 123),(R Z6865 u44 44),(R (R (R u115 Z2660 115) u116 116) u123 123),(R (R (R u115 Z2660 115) u116 116) u123 123)⟩,⟨Z3860,(R Z7608 u44 44),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4116,(R Z7801 u116 116),(R Z162 u20 20)⟩,⟨Z1073,Z4994,Z1073,Z1073⟩,⟨(R (R Z1974 u110 110) u118 118),Z5696,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z7014 u116 116),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),Z4380,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1279 121),Z5312,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6719,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3424,Z7176,Z3424,Z3424⟩⟩,⟨⟨Z609,Z4663,Z609,Z609⟩,⟨Z1566,(R Z5404 u26 26),Z1566,Z1566⟩,⟨(R u107 Z2432 107),Z6812,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3672,(R Z7356 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u1 Z827 1),(R Z4842 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u115 (R u107 Z1805 107) 115),Z5529,(R u115 (R u107 Z1805 107) 115),(R u115 (R u107 Z1805 107) 115)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6884,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3882,Z7652,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3998 u76 76) u96 96),(R Z7710 u116 116),(R u65 Z22 65)⟩,⟨(R u84 Z904 84),(R Z4891 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1855,(R Z5595 u96 96),Z1855,Z1855⟩,⟨(R u115 Z2852 115),(R Z6907 u28 28),(R u115 Z2852 115),(R u115 Z2852 115)⟩⟩,⟨⟨Z265,(R Z4256 u26 26),(R (R Z7838 u44 44) u116 116),Z265⟩,⟨(R Z1125 u118 118),Z5052,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2019 71),Z5772,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7060,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4443 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1369,(R Z5339 u26 26),Z1369,Z1369⟩,⟨(R u107 Z2220 107),(R Z6744 u44 44),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3505,(R Z7250 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u16 Z653 16),(R Z4745 u76 76),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u65 Z1694 65),(R Z5441 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),Z6836,(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,⟨Z3762,(R (R Z7393 u44 44) u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4036 u76 76),(R (R Z7755 u28 28) u44 44),(R u1 Z39 1)⟩,⟨(R u84 Z999 84),(R Z4941 u26 26),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1899,(R Z5641 u96 96),Z1899,Z1899⟩,⟨Z2875,Z6931,Z2875,Z2875⟩⟩,⟨⟨(R u7 Z305 7),(R Z4292 u26 26),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1167 71),Z5211,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2059,Z5852,Z2059,Z2059⟩,⟨Z3331,(R Z7114 u44 44),Z3331,Z3331⟩⟩,⟨⟨Z476,Z4476,Z476,Z476⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5359 u26 26),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2279,(R Z6762 u116 116),Z2279,Z2279⟩,⟨Z3579,(R Z7276 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4791 u26 26) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1740,Z5472,Z1740,Z1740⟩,⟨(R Z2582 u54 54),(R Z6852 u44 44),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3824,Z7541,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4070 u96 96),(R Z7780 u116 116),(R u65 Z71 65)⟩,⟨Z1028,(R Z4966 u96 96),Z1028,Z1028⟩,⟨Z1931,Z5669,Z1931,Z1931⟩,⟨(R u57 Z2933 57),(R Z6990 u116 116),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4347,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1224,Z5256,Z1224,Z1224⟩,⟨Z2081,Z6457,Z2081,Z2081⟩,⟨Z3378,Z7152,Z3378,Z3378⟩⟩,⟨⟨(R Z519 u43 43),Z4580,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5381 u26 26),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6795,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3644,Z7338,Z3644,Z3644⟩⟩,⟨⟨(R u16 Z774 16),(R Z4822 u76 76),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1762,(R Z5509 u96 96),Z1762,Z1762⟩,⟨(R (R u115 Z2665 115) u123 123),Z6869,(R (R u115 Z2665 115) u123 123),(R (R u115 Z2665 115) u123 123)⟩,⟨Z3864,(R Z7614 u44 44),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4203 u96 96),(R Z7808 u44 44),(R u84 Z179 84)⟩,⟨Z1077,Z5000,Z1077,Z1077⟩,⟨(R u7 Z1981 7),Z5705,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3019 57),(R Z7025 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4400,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1317,(R Z5316 u26 26),Z1317,Z1317⟩,⟨Z2145,Z6723,Z2145,Z2145⟩,⟨Z3430,(R Z7184 u44 44),Z3430,Z3430⟩⟩,⟨⟨Z621,Z4671,Z621,Z621⟩,⟨Z1595,(R Z5412 u26 26),Z1595,Z1595⟩,⟨Z2437,(R Z6816 u116 116),Z2437,Z2437⟩,⟨Z3690,Z7364,Z3690,Z3690⟩⟩,⟨⟨(R u65 Z847 65),(R Z4849 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1821,Z5540,Z1821,Z1821⟩,⟨Z2761,Z6889,Z2761,Z2761⟩,⟨Z3886,(R Z7658 u116 116),Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3976 u76 76),(R Z7671 u116 116),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R Z4861 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1830,Z5570,Z1830,Z1830⟩,⟨(R (R Z2770 u118 118) u125 125),Z6894,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4224,(R Z7815 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5018,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z5716,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7043 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z4416,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u94 Z1326 94),(R Z5323 u26 26),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2164,(R Z6729 u116 116),Z2164,Z2164⟩,⟨Z3447,Z7220,Z3447,Z3447⟩⟩,⟨⟨Z632,Z4712,Z632,Z632⟩,⟨(R Z1602 u96 96),(R Z5417 u26 26),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u107 Z2444 107),Z6822,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3710,Z7370,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4008 u76 76),(R Z7734 u28 28),(R u65 Z28 65)⟩,⟨Z928,(R Z4903 u76 76),Z928,Z928⟩,⟨(R Z1867 u116 116),(R Z5606 u96 96),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u115 Z2857 115),Z6919,(R u115 Z2857 115),(R u115 Z2857 115)⟩⟩,⟨⟨Z271,(R (R Z4264 u26 26) u96 96),Z271,Z271⟩,⟨(R u7 Z1139 7),(R Z5196 u26 26),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2035,Z5784,Z2035,Z2035⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z7066 u116 116),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4458 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1379,(R (R Z5345 u26 26) u96 96),Z1379,Z1379⟩,⟨(R (R u107 Z2236 107) u123 123),Z6751,(R (R u107 Z2236 107) u123 123),(R (R u107 Z2236 107) u123 123)⟩,⟨Z3524,(R (R Z7255 u28 28) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u94 Z684 94),(R (R Z4768 u26 26) u76 76),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1706,Z5447,Z1706,Z1706⟩,⟨(R u121 Z2538 121),(R Z6841 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3780,Z7506,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4044 u76 76),(R Z7762 u28 28),(R u1 Z44 1)⟩,⟨(R u84 Z1008 84),(R Z4948 u26 26),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1908,(R Z5652 u96 96),Z1908,Z1908⟩,⟨Z2897,Z6964,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z314 7),(R Z4304 u26 26),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),Z5223,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2070,Z5862,Z2070,Z2070⟩,⟨Z3341,(R Z7132 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z487 u76 76),Z4505,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5366 u26 26),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2295,Z6768,Z2295,Z2295⟩,⟨Z3595,Z7313,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4797 u26 26) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1750,Z5492,Z1750,Z1750⟩,⟨(R (R Z2610 u116 116) u122 122),Z6858,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3830,(R Z7591 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4092,(R Z7789 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,(R Z4985 u96 96),Z1046,Z1046⟩,⟨(R (R Z1950 u46 46) u54 54),Z5684,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),(R Z6996 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4364,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1265 121),Z5275,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2093 57),Z6597,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3388,Z7158,Z3388,Z3388⟩⟩,⟨⟨(R u16 Z547 16),Z4640,(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1553,(R Z5395 u26 26),Z1553,Z1553⟩,⟨Z2404,Z6803,Z2404,Z2404⟩,⟨Z3656,Z7344,Z3656,Z3656⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4834 u76 76) u96 96),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R (R Z1789 u43 43) u51 51),(R Z5519 u96 96),(R (R Z1789 u43 43) u51 51),(R (R Z1789 u43 43) u51 51)⟩,⟨(R (R Z2688 u20 20) u51 51),Z6875,(R (R Z2688 u20 20) u51 51),(R (R Z2688 u20 20) u51 51)⟩,⟨Z3875,Z7637,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3986 u26 26) u76 76),(R Z7692 u28 28),(R u1 Z15 1)⟩,⟨(R Z887 u20 20),(R Z4880 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1844 u44 44),Z5582,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2828,Z6898,Z2828,Z2828⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4232,(R Z7825 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u94 Z1104 94),Z5036,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u7 Z1997 7),Z5741,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),Z7048,(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4424 u96 96),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1341,(R (R Z5327 u26 26) u96 96),Z1341,Z1341⟩,⟨(R (R Z2183 u110 110) u122 122),Z6737,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3471,Z7232,Z3471,Z3471⟩⟩,⟨⟨Z644,Z4724,Z644,Z644⟩,⟨(R u16 Z1614 16),Z5428,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u16 Z2463 16),Z6828,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3735,Z7377,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4022 u76 76),(R (R Z7739 u28 28) u116 116),(R u65 Z32 65)⟩,⟨(R Z943 u51 51),Z4930,(R Z943 u51 51),(R Z943 u51 51)⟩,⟨Z1871,(R Z5630 u96 96),Z1871,Z1871⟩,⟨(R u115 Z2862 115),Z6924,(R u115 Z2862 115),(R u115 Z2862 115)⟩⟩,⟨⟨Z291,(R Z4268 u26 26),Z291,Z291⟩,⟨(R u7 Z1146 7),(R Z5201 u26 26),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2044,Z5833,Z2044,Z2044⟩,⟨Z3319,(R Z7091 u44 44),Z3319,Z3319⟩⟩,⟨⟨Z441,(R Z4464 u96 96),Z441,Z441⟩,⟨(R Z1391 u123 123),(R (R Z5350 u26 26) u96 96),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R u107 Z2241 107) u123 123),Z6755,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3534,(R Z7263 u116 116),Z3534,Z3534⟩⟩,⟨⟨Z705,(R Z4782 u76 76),Z705,Z705⟩,⟨Z1723,Z5452,Z1723,Z1723⟩,⟨(R u121 (R u115 Z2547 115) 121),(R Z6845 u28 28),(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,⟨Z3800,Z7516,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4056,Z7770,(R u65 Z64 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4952,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1920,Z5659,Z1920,Z1920⟩,⟨(R (R Z2904 u54 54) u64 64),Z6976,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4311 u26 26),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1202,(R Z5245 u96 96),Z1202,Z1202⟩,⟨Z2074,(R Z6021 u116 116),Z2074,Z2074⟩,⟨Z3355,(R Z7141 u44 44),Z3355,Z3355⟩⟩,⟨⟨(R Z492 u76 76),Z4510,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u94 Z1479 94),(R Z5371 u26 26),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6772,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3614,(R Z7328 u44 44),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z751 71),(R Z4801 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1755,Z5498,Z1755,Z1755⟩,⟨(R u115 Z2652 115),Z6862,(R u115 Z2652 115),(R u115 Z2652 115)⟩,⟨Z3854,(R Z7603 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4108,Z7797,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1067,(R Z4990 u96 96),Z1067,Z1067⟩,⟨Z1963,Z5691,Z1963,Z1963⟩,⟨(R u121 Z2961 121),Z7003,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4372 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1274 121),Z5301,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2117 121),Z6714,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3415,(R (R Z7168 u44 44) u116 116),Z3415,Z3415⟩⟩,⟨⟨Z599,Z4652,Z599,Z599⟩,⟨Z1558,(R Z5400 u26 26),Z1558,Z1558⟩,⟨(R u107 Z2428 107),Z6809,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3666,Z7350,Z3666,Z3666⟩⟩,⟨⟨(R u1 Z817 1),(R Z4838 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u115 Z1794 115),Z5525,(R u115 Z1794 115),(R u115 Z1794 115)⟩,⟨Z2735,(R Z6880 u44 44),Z2735,Z2735⟩,⟨Z3879,(R Z7646 u28 28),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3992 u76 76),Z7704,(R u65 Z19 65)⟩,⟨Z897,(R Z4886 u76 76),Z897,Z897⟩,⟨Z1849,(R Z5590 u96 96),Z1849,Z1849⟩,⟨Z2849,Z6903,Z2849,Z2849⟩⟩,⟨⟨Z247,Z4248,(R Z7830 u116 116),Z247⟩,⟨Z1114,Z5041,Z1114,Z1114⟩,⟨(R u71 Z2013 71),Z5765,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3211,Z7055,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z398 1),(R Z4438 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1363 u28 28),(R Z5334 u26 26),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2216 107),Z6741,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3500,Z7241,Z3500,Z3500⟩⟩,⟨⟨Z650,(R (R Z4735 u26 26) u76 76),Z650,Z650⟩,⟨(R u1 Z1672 1),(R Z5433 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z6832,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3756,Z7389,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4027 u76 76),(R Z7749 u28 28),(R u1 Z36 1)⟩,⟨(R u115 (R u84 Z952 84) 115),(R Z4938 u26 26),(R u115 (R u84 Z952 84) 115),(R u115 (R u84 Z952 84) 115)⟩,⟨Z1895,(R Z5636 u96 96),Z1895,Z1895⟩,⟨Z2866,(R Z6928 u44 44),Z2866,Z2866⟩⟩,⟨⟨Z297,(R Z4284 u26 26),Z297,Z297⟩,⟨(R u71 Z1161 71),Z5208,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2054,Z5841,Z2054,Z2054⟩,⟨Z3326,Z7111,Z3326,Z3326⟩⟩,⟨⟨(R Z465 u26 26),Z4472,(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1424,(R Z5355 u26 26),Z1424,Z1424⟩,⟨(R u107 Z2273 107),Z6759,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3550,Z7273,Z3550,Z3550⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z4787 u26 26) u76 76),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1731,Z5463,Z1731,Z1731⟩,⟨Z2560,Z6849,Z2560,Z2560⟩,⟨Z3806,(R Z7526 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4060 u26 26),Z7775,(R u65 Z68 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4963,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1924,Z5665,Z1924,Z1924⟩,⟨(R (R Z2927 u116 116) u118 118),Z6981,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4320 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1212,Z5251,Z1212,Z1212⟩,⟨Z2078,(R Z6277 u44 44),Z2078,Z2078⟩,⟨Z3373,Z7147,Z3373,Z3373⟩⟩,⟨⟨Z514,Z4562,Z514,Z514⟩,⟨(R Z1499 u125 125),(R Z5378 u26 26),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2336,Z6776,Z2336,Z2336⟩,⟨Z3620,Z7335,Z3620,Z3620⟩⟩,⟨⟨(R u16 Z770 16),(R Z4812 u76 76),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨Z1759,Z5506,Z1759,Z1759⟩,⟨(R (R (R u115 Z2661 115) u116 116) u123 123),Z6866,(R (R (R u115 Z2661 115) u116 116) u123 123),(R (R (R u115 Z2661 115) u116 116) u123 123)⟩,⟨Z3861,(R Z7610 u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z163,(R Z4191 u26 26),Z7802,Z163⟩,⟨Z1074,Z4995,Z1074,Z1074⟩,⟨(R (R Z1975 u110 110) u118 118),Z5697,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7017,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4392,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u121 Z1280 121),(R Z5313 u26 26),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6720,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3425,(R Z7178 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z615,Z4666,Z615,Z615⟩,⟨Z1574,(R Z5405 u26 26),Z1574,Z1574⟩,⟨(R u107 Z2433 107),Z6813,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3675,(R Z7357 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z840 65),(R Z4843 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u115 (R u107 Z1808 107) 115),Z5530,(R u115 (R u107 Z1808 107) 115),(R u115 (R u107 Z1808 107) 115)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6885,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3883,Z7653,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3999 u76 76) u96 96),(R Z7714 u44 44),(R u65 Z23 65)⟩,⟨(R u84 Z905 84),(R Z4892 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1857,(R Z5596 u96 96),Z1857,Z1857⟩,⟨Z2853,Z6910,Z2853,Z2853⟩⟩,⟨⟨Z267,(R Z4259 u26 26),(R (R Z7844 u44 44) u116 116),Z267⟩,⟨Z1129,Z5054,Z1129,Z1129⟩,⟨(R u71 Z2021 71),Z5775,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7061,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4446 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1372,(R (R Z5340 u26 26) u96 96),Z1372,Z1372⟩,⟨(R u107 Z2222 107),Z6745,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3506,(R Z7251 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u16 Z654 16),(R Z4747 u76 76),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u65 Z1695 65),(R Z5442 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,(R Z6837 u116 116),Z2507,Z2507⟩,⟨Z3763,(R Z7394 u44 44),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4038 u76 76),(R (R Z7757 u28 28) u116 116),(R u1 Z40 1)⟩,⟨(R u84 Z1001 84),(R Z4942 u26 26),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1900,(R Z5642 u96 96),Z1900,Z1900⟩,⟨Z2878,Z6950,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z306 7),(R Z4298 u26 26),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),Z5216,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2061,Z5857,Z2061,Z2061⟩,⟨Z3333,Z7123,Z3333,Z3333⟩⟩,⟨⟨Z483,Z4486,Z483,Z483⟩,⟨Z1447,(R Z5360 u26 26),Z1447,Z1447⟩,⟨Z2280,Z6763,Z2280,Z2280⟩,⟨Z3589,(R Z7285 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4792 u26 26) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1743,Z5485,Z1743,Z1743⟩,⟨(R Z2585 u54 54),Z6853,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3825,(R Z7548 u44 44),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z87,(R Z4072 u96 96),(R Z7785 u116 116),Z87⟩,⟨Z1032,Z4967,Z1032,Z1032⟩,⟨Z1937,Z5670,Z1937,Z1937⟩,⟨(R u57 Z2935 57),Z6991,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4348,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1227 84),Z5262,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2082,(R Z6485 u116 116),Z2082,Z2082⟩,⟨Z3382,Z7153,Z3382,Z3382⟩⟩,⟨⟨(R u107 Z532 107),Z4584,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5390 u26 26),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6797,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3645,(R Z7339 u44 44),Z3645,Z3645⟩⟩,⟨⟨(R u16 Z775 16),(R Z4824 u76 76),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1763,(R Z5511 u96 96),Z1763,Z1763⟩,⟨Z2677,(R Z6870 u44 44),Z2677,Z2677⟩,⟨Z3866,(R Z7616 u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4204 u96 96),Z7809,(R u84 Z183 84)⟩,⟨Z1079,Z5002,Z1079,Z1079⟩,⟨(R u7 Z1984 7),Z5706,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3022 57),(R (R Z7032 u44 44) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4408,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u94 Z1319 94),(R Z5317 u26 26),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6724,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3441,Z7185,Z3441,Z3441⟩⟩,⟨⟨Z623,Z4688,Z623,Z623⟩,⟨Z1597,(R Z5413 u26 26),Z1597,Z1597⟩,⟨(R u107 Z2438 107),Z6818,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3691,Z7365,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z849 65),(R Z4852 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,Z5545,Z1822,Z1822⟩,⟨Z2764,Z6890,Z2764,Z2764⟩,⟨(R Z3895 u76 76),Z7659,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30757 ok30757)
