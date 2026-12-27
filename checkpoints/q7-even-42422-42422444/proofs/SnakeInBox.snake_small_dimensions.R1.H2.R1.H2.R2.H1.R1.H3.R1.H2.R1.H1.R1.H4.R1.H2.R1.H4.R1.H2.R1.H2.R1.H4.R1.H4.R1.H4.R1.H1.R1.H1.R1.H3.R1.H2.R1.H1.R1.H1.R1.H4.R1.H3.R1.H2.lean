import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s33751 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94568200732683) (lf 90117) (lf 90117)) (node (lf 11611185315) (lf 109959619084316) (lf 11611185315) (lf 11611185315)) (node (lf 117661570236610) (lf 9150485886046581620800) (lf 117661570236610) (lf 117661570236610)) (node (lf 16712016073) (lf 1103496268921569316) (lf 16712016073) (lf 16712016073))) (node (node (lf 1155211) (lf 12483387450) (lf 1155211) (lf 1155211)) (node (lf 103915460010125) (lf 125358554054740) (lf 103915460010125) (lf 103915460010125)) (node (lf 1827023) (lf 125358554316884) (lf 1827023) (lf 1827023)) (node (lf 16577781943) (lf 1103509465208782916) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 6862999526919656341528) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 8265096207105371308084) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106603593) (lf 125358956331098) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293455) (lf 7010429357724455305228) (lf 3293455) (lf 3293455))) (node (node (lf 120409073901723) (lf 1026940572009185304) (lf 120409073901723) (lf 120409073901723)) (node (lf 96114251527134608856825886) (lf 1026940574022451254) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1008928926440472734) (lf 1103503963892465676) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3547567) (lf 8781442902787499622436) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 102263909990428) (lf 1335435) (lf 1335435)) (node (lf 10847144912193109417990) (lf 125358687567900) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12101532535098593320968) (lf 8265123235300205346880) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 909361) (lf 1103496269055787046) (lf 909361) (lf 909361))) (node (node (lf 385035) (lf 123158993305611) (lf 385035) (lf 385035)) (node (lf 7449600047) (lf 1867948) (lf 7449600047) (lf 7449600047)) (node (lf 123709085524113) (lf 15302492286) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056381) (lf 138003608223832) (lf 2056381) (lf 2056381))) (node (node (lf 954846693886673028) (lf 100065759117336) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16577388695) (lf 9150593965840568942644) (lf 16577388695) (lf 16577388695)) (node (lf 53332287234073) (lf 1867902) (lf 53332287234073) (lf 53332287234073)) (node (lf 3490077) (lf 855760900920426508) (lf 3490077) (lf 3490077))) (node (node (lf 2080595991) (lf 15302230044) (lf 2080595991) (lf 2080595991)) (node (lf 12953559217) (lf 7379562422871689527354) (lf 12953559217) (lf 12953559217)) (node (lf 1859683) (lf 134700107235348) (lf 1859683) (lf 1859683)) (node (lf 3490133) (lf 1044931877553242160) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630814725) (lf 100067101990966) (lf 4630814725) (lf 4630814725)) (node (lf 11879620745) (lf 15435874332) (lf 11879620745) (lf 11879620745)) (node (lf 12175256455500754599946) (lf 136352327729216) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007267) (lf 1103509463463952426) (lf 2007267) (lf 2007267))) (node (node (lf 1187857) (lf 14630871130) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 7379535397975390371892) (lf 11879702701) (lf 11879702701)) (node (lf 14430134467) (lf 123159530176596) (lf 14430134467) (lf 14430134467)) (node (lf 17248821441) (lf 666607517547266056) (lf 17248821441) (lf 17248821441))) (node (node (lf 118209782161559) (lf 1026926278357811224) (lf 118209782161559) (lf 118209782161559)) (node (lf 1581209) (lf 1026922981836144694) (lf 1581209) (lf 1581209)) (node (lf 9224371956933029675162) (lf 1103478674856214536) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195179) (lf 882786896731209748) (lf 3195179) (lf 3195179))) (node (node (lf 6509797401) (lf 864791188308672540) (lf 6509797401) (lf 6509797401)) (node (lf 1613893) (lf 954875283671515194) (lf 1613893) (lf 1613893)) (node (lf 1099004218327990436) (lf 1103489670912180246) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490145) (lf 8781695121958818873412) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9739988966106397196292) (lf 12080021511) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 102815948431523) (lf 864793394579767354) (lf 102815948431523) (lf 102815948431523)) (node (lf 990904631520952460) (lf 963880279876485192) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007253) (lf 1130534360165761072) (lf 2007253) (lf 2007253))) (node (node (lf 14027202705) (lf 837753097467166744) (lf 14027202705) (lf 14027202705)) (node (lf 12148170899) (lf 9150449850652492824628) (lf 12148170899) (lf 12148170899)) (node (lf 1098995421161226388) (lf 123159664394326) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3383707) (lf 8560172030501967134728) (lf 3383707) (lf 3383707))) (node (node (lf 5972893705) (lf 13691453464) (lf 5972893705) (lf 5972893705)) (node (lf 9224218816401005428890) (lf 981896881167351862) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825498701903) (lf 1103463281961631756) (lf 69825498701903) (lf 69825498701903)) (node (lf 3424567) (lf 1044917583902081046) (lf 3424567) (lf 3424567))) (node (node (lf 2886000675) (lf 12482723868) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289221) (lf 123157785346106) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266394278) (lf 1103496268250480666) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424633)))) (node (node (node (node (lf 286727) (lf 900803497686532120) (lf 286727) (lf 286727)) (node (lf 11611185285) (lf 1671196) (lf 11611185285) (lf 11611185285)) (node (lf 126458200178882) (lf 13691781184) (lf 126458200178882) (lf 126458200178882)) (node (lf 8523735119) (lf 1130525563267301412) (lf 8523735119) (lf 8523735119))) (node (node (lf 1155085) (lf 981890277923356679) (lf 1155085) (lf 1155085)) (node (lf 846771849111306380) (lf 125358688272470) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750412361) (lf 117661435412566) (lf 53331750412361) (lf 53331750412361)) (node (lf 1693419988264484952) (lf 134703731114058) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 46731190542357) (lf 8264952076524132401176) (lf 46731190542357) (lf 46731190542357)) (node (lf 65425170161687) (lf 9150539922645040398388) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526963769431) (lf 1117012562812010586) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211543) (lf 666609716570521612) (lf 3211543) (lf 3211543))) (node (node (lf 981886983952621706) (lf 123155503644696) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 7084410014100092207262) (lf 1026943872557383734) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6510338137) (lf 1130488178797658132) (lf 6510338137) (lf 6510338137)) (node (lf 3539273) (lf 765703202024013862) (lf 3539273) (lf 3539273)))) (node (node (node (lf 1597603) (lf 116557561364508) (lf 1597603) (lf 1597603)) (node (lf 15503581351) (lf 125358956036124) (lf 15503581351) (lf 15503581351)) (node (lf 15638077641) (lf 981890280339488832) (lf 15638077641) (lf 15638077641)) (node (lf 860241) (lf 1130525563401519142) (lf 860241) (lf 860241))) (node (node (lf 81605370723245044590002182) (lf 1008922874092453972) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 126455380951142) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322190992) (lf 1671294) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007261) (lf 1103509466953613406) (lf 2007261) (lf 2007261))) (node (node (lf 954862087250813060) (lf 918836588765986840) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16711606453) (lf 125356406194228) (lf 16711606453) (lf 16711606453)) (node (lf 1794139) (lf 1103458883646619656) (lf 1794139) (lf 1794139)) (node (lf 3244321) (lf 5682272796012252938260) (lf 3244321) (lf 3244321))) (node (node (lf 6375596055) (lf 864790088797028380) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 8043645209526441345082) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 1130531059751780372) (lf 15369789635) (lf 15369789635)) (node (lf 3490135) (lf 909831584239665214) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221568645) (lf 117659288035414) (lf 13221568645) (lf 13221568645)) (node (lf 1450121) (lf 136347898544156) (lf 1450121) (lf 1450121)) (node (lf 927853687049044106) (lf 13691846728) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023651) (lf 1130507971886301232) (lf 2023651) (lf 2023651))) (node (node (lf 5435957261) (lf 15033171979) (lf 5435957261) (lf 5435957261)) (node (lf 106114751766673) (lf 1026922981701926964) (lf 106114751766673) (lf 106114751766673)) (node (lf 48933972369477) (lf 1117018066141511764) (lf 48933972369477) (lf 48933972369477)) (node (lf 3195139) (lf 8559964864919107715080) (lf 3195139) (lf 3195139))) (node (node (lf 963857191877664914) (lf 918844285347495960) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1116998272919437464) (lf 918839889314185270) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 15101305051) (lf 1103489669972656136) (lf 15101305051) (lf 15101305051)) (node (lf 3211569) (lf 1044916484390453268) (lf 3211569) (lf 3211569))) (node (node (lf 6509764625) (lf 981884780365135900) (lf 6509764625) (lf 6509764625)) (node (lf 1459212463588810756) (lf 112162669314106) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 61029942616103) (lf 137998776336406) (lf 61029942616103) (lf 61029942616103)) (node (lf 3309929) (lf 1071971067906162768) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9740205143287027277830) (lf 864791193341919286) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 837765199746654346) (lf 1116998272247857216) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6376005711) (lf 123158724870216) (lf 6376005711) (lf 6376005711)) (node (lf 8121147495) (lf 1130517868430622782) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812111379) (lf 981868287690506264) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 1026930678283436084) (lf 12550824099) (lf 12550824099)) (node (lf 65427317923927) (lf 1117018066275729494) (lf 65427317923927) (lf 65427317923927)) (node (lf 3260681) (lf 936823495189987336) (lf 3260681) (lf 3260681))) (node (node (lf 84122707067016) (lf 8265096191712208519192) (lf 84122707067016) (lf 84122707067016)) (node (lf 12685107373) (lf 112162400878646) (lf 12685107373) (lf 12685107373)) (node (lf 105785658228184424664121374) (lf 1130488178260787212) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3440955) (lf 765696604954247194) (lf 3440955) (lf 3440955))) (node (node (lf 11476967587) (lf 112163071459356) (lf 11476967587) (lf 11476967587)) (node (lf 7822338331541218279556) (lf 1117018064396681274) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500755017) (lf 1130525562596212762) (lf 66527500755017) (lf 66527500755017)) (lf 3539321)))) (node (node (node (node (lf 548883) (lf 10201686040) (lf 548883) (lf 548883)) (node (lf 99517413499013) (lf 981901273039798300) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120437257) (lf 8265096213702441074752) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040902862) (lf 1130496976098770982) (lf 16040902862) (lf 16040902862))) (node (node (lf 112711552868493) (lf 12885426187) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719399) (lf 125358956707930) (lf 3288719399) (lf 3288719399)) (node (lf 5436416017) (lf 119860458668122) (lf 5436416017) (lf 5436416017)) (node (lf 17249018103) (lf 1130534361910591562) (lf 17249018103) (lf 17249018103))) (node (node (lf 46732801122309) (lf 9150395792063801491480) (lf 46732801122309) (lf 46732801122309)) (node (lf 11437512780695877238806) (lf 9150548929844295155764) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426882073) (lf 126458870415456) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326231) (lf 675616915825278988) (lf 3326231) (lf 3326231))) (node (node (lf 1946378253) (lf 15302066200) (lf 1946378253) (lf 1946378253)) (node (lf 864796144030826654) (lf 1035953270835429430) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025212113) (lf 1130494775867523092) (lf 123710025212113) (lf 123710025212113)) (node (lf 3342667) (lf 1044926379995103270) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1409359877) (lf 119856096296988) (lf 1409359877) (lf 1409359877)) (node (lf 1368229) (lf 125359358738460) (lf 1368229) (lf 1368229)) (node (lf 114912455598217) (lf 9150593972437638709312) (lf 114912455598217) (lf 114912455598217)) (node (lf 1657385142991847472) (lf 1103478677137915946) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1695889) (lf 1008923973604081750) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 7084369478396991160372) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 9150548947436481200212) (lf 5839167571) (lf 5839167571)) (node (lf 69826975227999) (lf 1130534363923857512) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 47832447000599) (lf 1026922979822878744) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499289) (lf 1116991672091082804) (lf 1499289) (lf 1499289)) (node (lf 1558297154224275482) (lf 1130485978969063432) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227941) (lf 7674539170375017906196) (lf 3227941) (lf 3227941))) (node (node (lf 14966579355) (lf 981883680853491740) (lf 14966579355) (lf 14966579355)) (node (lf 13624713411) (lf 105565599039546) (lf 13624713411) (lf 13624713411)) (node (lf 1035953273856082082) (lf 1130493676490096662) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3440987) (lf 1044939574134636606) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074183301) (lf 1409035) (lf 11074183301) (lf 11074183301)) (node (lf 1044931881714614408) (lf 981883686356729908) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 114912724082829) (lf 1026937276695478344) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056403) (lf 1103496269726875696) (lf 2056403) (lf 2056403))) (node (node (lf 401425) (lf 15435874315) (lf 401425) (lf 401425)) (node (lf 3691421747) (lf 7379562419573154644020) (lf 3691421747) (lf 3691421747)) (node (lf 12544182333624451366932) (lf 136353669906516) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3260675) (lf 8781397851398063046664) (lf 3260675) (lf 3260675))) (node (node (lf 1253401) (lf 1026930676404387864) (lf 1253401) (lf 1253401)) (node (lf 1414164371814629402) (lf 8265006136212335362102) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101305037) (lf 1130517864806744072) (lf 15101305037) (lf 15101305037)) (node (lf 3375413) (lf 738672808166719510) (lf 3375413) (lf 3375413))) (node (node (lf 10625756948515482959888) (lf 100064014286876) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 125907840311491) (lf 9150539925943575281722) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040927463) (lf 1130493676758532122) (lf 16040927463) (lf 16040927463)) (node (lf 3457393) (lf 1071978764487606360) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13490069641) (lf 100064014286859) (lf 13490069641) (lf 13490069641)) (node (lf 103915728511147) (lf 1117002670294368328) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449862223) (lf 15302459464) (lf 7449862223) (lf 7449862223)) (node (lf 8523800663) (lf 1103509464806129726) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013707411) (lf 10200776728) (lf 12013707411) (lf 12013707411)) (node (lf 1387137825643986964) (lf 900818889976905780) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12618104419557713788950) (lf 1117010363788755030) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3195149) (lf 1044909887320686600) (lf 3195149) (lf 3195149))) (node (node (lf 50029725442067) (lf 9150539907251877609496) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356244535) (lf 116560447045686) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025162959) (lf 1103478675124649996) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244351) (lf 8191210137324945391642) (lf 3244351) (lf 3244351))) (node (node (lf 12013854883) (lf 125357210992668) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172896167501956) (lf 12483280954) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 128108608659657) (lf 1130494776941264932) (lf 128108608659657) (lf 128108608659657)) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 98965375057948) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 14227767324) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333810761) (lf 954868682575216704) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407076245678) (lf 1130507971215212582) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7527046280383705464964) (lf 105562445430848) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 125359359361120) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573321) (lf 123158993551456) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056411) (lf 1103509466014089296) (lf 2056411) (lf 2056411))) (node (node (lf 117108257235077) (lf 7822239225953552613400) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819292327) (lf 9150566944242804670516) (lf 12819292327) (lf 12819292327)) (node (lf 66526426865737) (lf 15436906598) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277083) (lf 738667310608580620) (lf 3277083) (lf 3277083))) (node (node (lf 253979) (lf 136349643374616) (lf 253979) (lf 253979)) (node (lf 175926223028272) (lf 126456051843126) (lf 175926223028272) (lf 175926223028272)) (node (lf 140752589668572) (lf 1130507970007253012) (lf 140752589668572) (lf 140752589668572)) (node (lf 3342673) (lf 1044928579018358826) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483134469) (lf 1138716) (lf 2483134469) (lf 2483134469)) (node (lf 15637815463) (lf 126459138850844) (lf 15637815463) (lf 15637815463)) (node (lf 1663051) (lf 1117018064799334464) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 1130514568553513002) (lf 679987) (lf 679987))) (node (node (lf 1433759) (lf 1008926169741606923) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 100067638165556) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 119860995244116) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884563509310) (lf 5682263782215928414216) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 84023517546408279848181766) (lf 918839887300919320) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12953493657) (lf 7822257256844736544822) (lf 12953493657) (lf 12953493657)) (node (lf 122610245066955) (lf 1130493675550572552) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227943) (lf 765693306419363860) (lf 3227943) (lf 3227943))) (node (node (lf 999903581552459926) (lf 12080021532) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1728707) (lf 8265042167208377647162) (lf 1728707) (lf 1728707)) (node (lf 128108474179749) (lf 1103478675795738646) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277151) (lf 8191291225207982391364) (lf 3277151) (lf 3277151)))) (node (node (node (lf 73735) (lf 864790088797028363) (lf 73735) (lf 73735)) (node (lf 1342104577880973322) (lf 112162401255478) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 121509793800333) (lf 8043744296414825070664) (lf 121509793800333) (lf 121509793800333)) (node (lf 1728691) (lf 1130525564072607792) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 1032203) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 8265006135112823734324) (lf 3959873587) (lf 3959873587)) (node (lf 117112149942421) (lf 119861129461846) (lf 117112149942421) (lf 117112149942421)) (node (lf 3449251) (lf 855758701897170952) (lf 3449251) (lf 3449251))) (node (node (lf 48929945346057) (lf 954875281389813784) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015911211163) (lf 9150449851752004452406) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034767) (lf 1103509461182251016) (lf 53332690034767) (lf 53332690034767)) (node (lf 3506485) (lf 882787996242837526) (lf 3506485) (lf 3506485))) (node (node (lf 1335331) (lf 954865381221548060) (lf 1335331) (lf 1335331)) (node (lf 125908377215173) (lf 1026940574290886714) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007335) (lf 1103486372645683226) (lf 15504007335) (lf 15504007335)) (lf 3424627))) (node (node (node (lf 106507) (lf 1008908580441292858) (lf 106507) (lf 106507)) (node (lf 103915460059277) (lf 1671340) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040730831) (lf 136352864600136) (lf 16040730831) (lf 16040730831)) (node (lf 16712130791) (lf 1103496271069052996) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 981879286968041496) (lf 14161207443) (lf 14161207443)) (node (lf 169328347742228) (lf 13691682868) (lf 169328347742228) (lf 169328347742228)) (node (lf 14967038103) (lf 9150593986731289870426) (lf 14967038103) (lf 14967038103)) (node (lf 3162383) (lf 6051198665889813790732) (lf 3162383) (lf 3162383))) (node (node (lf 85231410240267290920763402) (lf 117657945423896) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956063) (lf 1026938374999162934) (lf 69823350956063) (lf 69823350956063)) (node (lf 1008928926708973774) (lf 1130514566540247052) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3375425) (lf 1044919782925336602) (lf 3375425) (lf 3375425))) (node (node (lf 8338730055520019054755) (lf 1008916274136809500) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503843529) (lf 8043681241621995257920) (lf 15503843529) (lf 15503843529)) (node (lf 15638257865) (lf 1103486373316771876) (lf 15638257865) (lf 15638257865)) (lf 3506559))))) (node (node (node (node (node (lf 155653) (lf 94568201674776) (lf 155653) (lf 155653)) (node (lf 15369281699) (lf 116561923440668) (lf 15369281699) (lf 15369281699)) (node (lf 126457663258818) (lf 954875284074168384) (lf 126457663258818) (lf 126457663258818)) (node (lf 1117020816129425608) (lf 1130517866685792292) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1269899) (lf 900825487919087680) (lf 1269899) (lf 1269899)) (node (lf 846773498580123812) (lf 14228488276) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1958095) (lf 14228750420) (lf 1958095) (lf 1958095)) (node (lf 16577650871) (lf 1103512763743715396) (lf 16577650871) (lf 16577650871))) (node (node (lf 46731190509587) (lf 7084360455804573614104) (lf 46731190509587) (lf 46731190509587)) (node (lf 1499191) (lf 1026937275353301044) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 1035947769519194202) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326223) (lf 7231790286609372577804) (lf 3326223) (lf 3326223))) (node (node (lf 120409073868947) (lf 119856968712216) (lf 120409073868947) (lf 120409073868947)) (node (lf 96114251522628260181950494) (lf 119858981978166) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1004422578034032798) (lf 1130525561656688652) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3178821) (lf 855774095059959844) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597579) (lf 105562444922908) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 14362001436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027399365) (lf 1026940574693539904) (lf 14027399365) (lf 14027399365)) (node (lf 7449944145) (lf 1130517866820010022) (lf 7449944145) (lf 7449944145))) (node (node (lf 647175) (lf 15302492299) (lf 647175) (lf 647175)) (node (lf 11879702699) (lf 136354744074360) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322191048) (lf 15436709990) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2105589) (lf 134705744511064) (lf 2105589) (lf 2105589))) (node (node (lf 954862087250813074) (lf 819738703521300504) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105015642742935) (lf 1035953270701211700) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769369) (lf 136354743697528) (lf 66526963769369) (lf 66526963769369)) (node (lf 3522845) (lf 909804096448970764) (lf 3522845) (lf 3522845))) (node (node (lf 4228112411) (lf 1409052) (lf 4228112411) (lf 4228112411)) (node (lf 17248559281) (lf 918839889582620730) (lf 17248559281) (lf 17248559281)) (node (lf 6913024067) (lf 1103503964429336596) (lf 6913024067) (lf 6913024067)) (node (lf 3539285) (lf 1071953475720118320) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9463472261) (lf 102266125246522) (lf 9463472261) (lf 9463472261)) (node (lf 15637815461) (lf 126452293746716) (lf 15637815461) (lf 15637815461)) (node (lf 120410416455883) (lf 12885934144) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007251) (lf 1130531061228175402) (lf 2007251) (lf 2007251))) (node (node (lf 1140957193) (lf 119855223881739) (lf 1140957193) (lf 1140957193)) (node (lf 12953460911) (lf 918836590645035060) (lf 12953460911) (lf 12953460911)) (node (lf 14430134419) (lf 9150593983432754987092) (lf 14430134419) (lf 14430134419)) (node (lf 141303889002688) (lf 6493929528659879837704) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 118209782145171) (lf 105563317338136) (lf 118209782145171) (lf 118209782145171)) (node (lf 2040001) (lf 8486340043499488362550) (lf 2040001) (lf 2040001)) (node (lf 9224371956933029609626) (lf 1130500272620437512) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244331) (lf 909808494495481876) (lf 3244331) (lf 3244331))) (node (node (lf 6509797393) (lf 900819985864507420) (lf 6509797393) (lf 6509797393)) (node (lf 46734143692867) (lf 1008918479200059450) (lf 46734143692867) (lf 46734143692867)) (node (lf 1099005867796758692) (lf 1130514567211335702) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3514795) (lf 1044946171204403274) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760533807327459983364) (lf 12080021515) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 102816082649251) (lf 12483657786) (lf 102816082649251) (lf 102816082649251)) (node (lf 990906280989720716) (lf 8265123239698251857992) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2007221) (lf 1103489673596534846) (lf 2007221) (lf 2007221))) (node (node (lf 936845489248239752) (lf 864774695634042904) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12550856883) (lf 864790092957876276) (lf 12550856883) (lf 12550856883)) (node (lf 9003002017000365523092) (lf 9150593984532266614870) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178761) (lf 8781532959386884407304) (lf 3178761) (lf 3178761))) (node (node (lf 10268893333) (lf 1117004867975446552) (lf 10268893333) (lf 10268893333)) (node (lf 9224227823600260169882) (lf 1008918478931623990) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364451415) (lf 1130484879725854732) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522871) (lf 8781695096670051434518) (lf 3522871) (lf 3522871))) (node (node (lf 3422871587) (lf 1116994970222805020) (lf 3422871587) (lf 3422871587)) (node (lf 125907840311429) (lf 9150593969139103825978) (lf 125907840311429) (lf 125907840311429)) (node (lf 1908841) (lf 134700509888538) (lf 1908841) (lf 1908841)) (lf 3449251)))) (node (node (node (node (lf 155659) (lf 954846693215076376) (lf 155659) (lf 155659)) (node (lf 15369347237) (lf 136353133035548) (lf 15369347237) (lf 15369347237)) (node (lf 1646665) (lf 1117004870659801152) (lf 1646665) (lf 1646665)) (node (lf 8523735087) (lf 1103509463061299236) (lf 8523735087) (lf 8523735087))) (node (node (lf 9887580933094851559428) (lf 1008911876090232839) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 846773498580074636) (lf 1035945573582946390) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465225) (lf 125358956970074) (lf 5436465225) (lf 5436465225)) (node (lf 206716307161192) (lf 138002265997386) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 46732801155093) (lf 1026919681287946264) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424633159703) (lf 954862085505450036) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348761) (lf 15302656096) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227927) (lf 8191020978444014092300) (lf 3227927) (lf 3227927))) (node (node (lf 981886983751221386) (lf 9150593950447406153752) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 864796144299327662) (lf 123157516910646) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6510338129) (lf 1103472078591655956) (lf 6510338129) (lf 6510338129)) (node (lf 3162443) (lf 8781442903887011250214) (lf 3162443) (lf 3162443)))) (node (node (node (lf 873787397950750852) (lf 117657073008668) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 15503646887) (lf 14630469660) (lf 15503646887) (lf 15503646887)) (node (lf 14027399305) (lf 1026943873228472384) (lf 14027399305) (lf 14027399305)) (node (lf 860209) (lf 1103509463195516966) (lf 860209) (lf 860209))) (node (node (lf 1187979) (lf 14227767307) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 16644407416) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322158224) (lf 8265105231896812109908) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007229) (lf 1103512765488545886) (lf 2007229) (lf 2007229))) (node (node (lf 1237015) (lf 7822257240352062128152) (lf 1237015) (lf 1237015)) (node (lf 1581239) (lf 126455917625396) (lf 1581239) (lf 1581239)) (node (lf 52232909905947) (lf 1130480481410842632) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277089) (lf 7674521155976508391444) (lf 3277089) (lf 3277089))) (node (node (lf 6375858207) (lf 900818886352863260) (lf 6375858207) (lf 6375858207)) (node (lf 6644342851) (lf 8265006138411358617658) (lf 6644342851) (lf 6644342851)) (node (lf 15369789603) (lf 1103512760522489876) (lf 15369789603) (lf 15369789603)) (node (lf 3277145) (lf 936853182003937342) (lf 3277145) (lf 3277145)))) (node (node (node (lf 10000375941) (lf 119858311290970) (lf 10000375941) (lf 10000375941)) (node (lf 1908913) (lf 864790096044884020) (lf 1908913) (lf 1908913)) (node (lf 981897982156300426) (lf 1117004871196672072) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023635) (lf 1103489672657010736) (lf 2023635) (lf 2023635))) (node (node (lf 139273) (lf 123153758814219) (lf 139273) (lf 139273)) (node (lf 12953460881) (lf 102266661453876) (lf 12953460881) (lf 12953460881)) (node (lf 48933972254741) (lf 125358553677908) (lf 48933972254741) (lf 48933972254741)) (node (lf 3219847) (lf 693629115311538184) (lf 3219847) (lf 3219847))) (node (node (lf 963870386017198226) (lf 7822320290746845429784) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1531963) (lf 7822284278442500816950) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 1103492968507588616) (lf 14832853205) (lf 14832853205)) (node (lf 3244337) (lf 1071938082557329428) (lf 3244337) (lf 3244337))) (node (node (lf 6510092313) (lf 1008906378532012060) (lf 6510092313) (lf 6510092313)) (node (lf 117111478853827) (lf 8265096210403906191418) (lf 117111478853827) (lf 117111478853827)) (node (lf 13208400242012188368994) (lf 1130525562327777302) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3285391) (lf 8560289163674697580624) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9731907717) (lf 981884783653765174) (lf 9731907717) (lf 9731907717)) (node (lf 837764100167843978) (lf 954873083708735560) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449747535) (lf 9150593976835685220424) (lf 7449747535) (lf 7449747535)) (node (lf 8121147479) (lf 134702925807678) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812127763) (lf 1008889885857382424) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 8486403092794760036404) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 125358687895638) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293449) (lf 8191291192222633558024) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 1026937273474252824) (lf 1269787) (lf 1269787)) (node (lf 12953559213) (lf 8043735279319965663286) (lf 12953559213) (lf 12953559213)) (node (lf 105785658228184424395685918) (lf 1130493675819008012) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3506491) (lf 792718202718519322) (lf 3506491) (lf 3506491))) (node (node (lf 12013838499) (lf 954868679756480540) (lf 12013838499) (lf 12013838499)) (node (lf 8412634141899923931268) (lf 125356808847418) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8121032777) (lf 1103509462390210586) (lf 8121032777) (lf 8121032777)) (lf 3187075)))) (node (node (node (node (lf 548899) (lf 83571339624459) (lf 548899) (lf 548899)) (node (lf 125905692565637) (lf 1008922871206674460) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745221) (lf 1026937276158607424) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040902830) (lf 1103478676869480486) (lf 16040902830) (lf 16040902830))) (node (node (lf 112711552835717) (lf 1116998270033264704) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228259887) (lf 14631141466) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502259728) (lf 125359359623264) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130793) (lf 134704133767248) (lf 16712130793) (lf 16712130793))) (node (node (lf 83418980732527781374738436) (lf 810731504266543128) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819292339) (lf 8265123228703135580212) (lf 12819292339) (lf 12819292339)) (node (lf 53332287332425) (lf 136354475212896) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162395) (lf 7010456379322219577356) (lf 3162395) (lf 3162395))) (node (node (lf 1946329101) (lf 1117018062114979864) (lf 1946329101) (lf 1946329101)) (node (lf 860289795624386718) (lf 15302311990) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 141302345490641) (lf 1103475377126588436) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178833) (lf 8781695105466144456742) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483101701) (lf 123151744991239) (lf 2483101701) (lf 2483101701)) (node (lf 15637733541) (lf 15033171996) (lf 15637733541) (lf 15637733541)) (node (lf 128106595131529) (lf 1008911878103760960) (lf 128106595131529) (lf 128106595131529)) (node (lf 974931) (lf 1130500274902138922) (lf 974931) (lf 974931))) (node (node (lf 1302667) (lf 14362001419) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 7822239241346715402292) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 963886876946251860) (lf 6107603027) (lf 6107603027)) (node (lf 69826438225983) (lf 5460866824533992112136) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84022336846697872777953286) (lf 102264782405656) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 2039991) (lf 7084387493895012302902) (lf 2039991) (lf 2039991)) (node (lf 1558297154224209946) (lf 1103466580228128776) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309861) (lf 693635712381304852) (lf 3309861) (lf 3309861))) (node (node (lf 12819095703) (lf 1008905279020367900) (lf 12819095703) (lf 12819095703)) (node (lf 14161584323) (lf 9150449853951027707962) (lf 14161584323) (lf 14161584323)) (node (lf 128108474425541) (lf 1103473178237517846) (lf 128108474425541) (lf 128108474425541)) (node (lf 3490139) (lf 8560289153779092930622) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221666949) (lf 1409163) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 1008905284121002036) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 116561655005256) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056371) (lf 1130517867491098672) (lf 2056371) (lf 2056371))) (node (node (lf 663569) (lf 15436177510) (lf 663569) (lf 663569)) (node (lf 3959857203) (lf 918839889179967540) (lf 3959857203) (lf 3959857203)) (node (lf 1531270608053633044) (lf 14228111444) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3285391) (lf 765686709349597192) (lf 3285391) (lf 3285391))) (node (node (lf 1677910037) (lf 109961363914776) (lf 1677910037) (lf 1677910037)) (node (lf 1414164371814563866) (lf 1026926280371077174) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832804045) (lf 134699301928968) (lf 14832804045) (lf 14832804045)) (node (lf 3391797) (lf 747680007421476886) (lf 3391797) (lf 3391797))) (node (node (lf 10625756967207314882584) (lf 864793387331960860) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 125908377182403) (lf 954865384040333370) (lf 125908377182403) (lf 125908377182403)) (node (lf 16577798375) (lf 1130494776270176282) (lf 16577798375) (lf 16577798375)) (node (lf 3482023) (lf 1071984262045827160) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13490135177) (lf 100064887291958) (lf 13490135177) (lf 13490135177)) (node (lf 97318390292621) (lf 109962706534472) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 1117018065336205384) (lf 14027448523) (lf 14027448523)) (node (lf 8523800631) (lf 1130531062570352702) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161191059) (lf 1116976278524887064) (lf 14161191059) (lf 14161191059)) (node (lf 169328347856932) (lf 981896881033134132) (lf 169328347856932) (lf 169328347856932)) (node (lf 14967038163) (lf 1026943874973302874) (lf 14967038163) (lf 14967038163)) (node (lf 3244301) (lf 8781695088973470040072) (lf 3244301) (lf 3244301))) (node (node (lf 50031738724379) (lf 954846692342661144) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956091) (lf 9150539923744552026166) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025162911) (lf 1130500272888872972) (lf 123710025162911) (lf 123710025162911)) (node (lf 3277119) (lf 909811793030365210) (lf 3277119) (lf 3277119))) (node (node (lf 15235080355) (lf 12885426204) (lf 15235080355) (lf 15235080355)) (node (lf 14430052547) (lf 1116994970625966138) (lf 14430052547) (lf 14430052547)) (node (lf 15638257893) (lf 1130496975964553252) (lf 15638257893) (lf 15638257893)) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 100059182235655) (lf 1335429) (lf 1335429)) (node (lf 10846928735012479320070) (lf 1117009263874179100) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852041) (lf 1026938375670251584) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407076245678) (lf 1103489671985922086) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 253969) (lf 13422362635) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 15033794656) (lf 7449468971) (lf 7449468971)) (node (lf 123709085556937) (lf 126459139686502) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056379) (lf 1103512764549021776) (lf 2056379) (lf 2056379))) (node (node (lf 117110136316053) (lf 8043600154838469885976) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819292311) (lf 981883683269722164) (lf 12819292311) (lf 12819292311)) (node (lf 48933972287513) (lf 1117019166726881382) (lf 48933972287513) (lf 48933972287513)) (node (lf 3375389) (lf 747674509863337996) (lf 3375389) (lf 3375389))) (node (node (lf 253975) (lf 10201579544) (lf 253975) (lf 253975)) (node (lf 12953575613) (lf 136351656640566) (lf 12953575613) (lf 12953575613)) (node (lf 1153045214564942032) (lf 1103489670777962516) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3375445) (lf 855780692129726512) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630618117) (lf 136348770959388) (lf 4630618117) (lf 4630618117)) (node (lf 1368201) (lf 1867804) (lf 1368201) (lf 1368201)) (node (lf 12175256455500754599946) (lf 125357211500608) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1666396739890462770) (lf 1130517867088445482) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695903) (lf 1008926172627337306) (lf 1695903) (lf 1695903)) (node (lf 4362477615) (lf 9150404814656219037748) (lf 4362477615) (lf 4362477615)) (node (lf 14295916739) (lf 9150566961834990714964) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884026638398) (lf 6493920521460625080328) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 84023517546408279781031942) (lf 7822284261949826400280) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1482905) (lf 7896044233139708969014) (lf 1482905) (lf 1482905)) (node (lf 122610245066907) (lf 1103473177297993736) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260711) (lf 792714904183635988) (lf 3260711) (lf 3260711))) (node (node (lf 4362330141) (lf 1116991671687872540) (lf 4362330141) (lf 4362330141)) (node (lf 1859779) (lf 109963645616186) (lf 1859779) (lf 1859779)) (node (lf 1099005867797004484) (lf 1130500273559961622) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3318163) (lf 8560226106682844512324) (lf 3318163) (lf 3318163)))) (node (node (node (lf 188423) (lf 864790093830291508) (lf 188423) (lf 188423)) (node (lf 10994520702000933650442) (lf 981884785868357686) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 990906280989769924) (lf 8265105225299742343240) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9224480056518695862450) (lf 1103509463866605616) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14026940557) (lf 1138814) (lf 14026940557) (lf 14026940557)) (node (lf 12282405043) (lf 1026926280236859444) (lf 12282405043) (lf 12282405043)) (node (lf 121510330671253) (lf 9150566962934502342742) (lf 121510330671253) (lf 121510330671253)) (node (lf 3482023) (lf 7674728314962298044424) (lf 3482023) (lf 3482023))) (node (node (lf 1677893641) (lf 981896879154085912) (lf 1677893641) (lf 1677893641)) (node (lf 9224227824150620029098) (lf 864791192469504054) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825498701915) (lf 1130531058946473992) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522869) (lf 909809594007109654) (lf 3522869) (lf 3522869))) (node (node (lf 2617548835) (lf 981886979388424220) (lf 2617548835) (lf 2617548835)) (node (lf 117111478853765) (lf 119859250413626) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577847527) (lf 1130507970409906202) (lf 16577847527) (lf 16577847527)) (lf 3252619))) (node (node (node (lf 221195) (lf 125356808953914) (lf 221195) (lf 221195)) (node (lf 103915728511141) (lf 136353133461624) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695947) (lf 13422805064) (lf 1695947) (lf 1695947)) (node (lf 16712130775) (lf 134703328460868) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013756563) (lf 125355869536280) (lf 12013756563) (lf 12013756563)) (node (lf 12148170901) (lf 1117004869854494772) (lf 12148170901) (lf 12148170901)) (node (lf 16577650839) (lf 1008926171754922074) (lf 16577650839) (lf 16577650839)) (node (lf 3211535) (lf 6124985642184786214924) (lf 3211535) (lf 3211535))) (node (node (lf 85232590831888008332066826) (lf 9150548914451132366872) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576148527) (lf 117659958689846) (lf 34638576148527) (lf 34638576148527)) (node (lf 8265145767599913156766) (lf 1103496267310956556) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3408193) (lf 1071941381092212762) (lf 3408193) (lf 3408193))) (node (node (lf 1351717) (lf 125357747929116) (lf 1351717) (lf 1351717)) (node (lf 15503909065) (lf 8265042170506912530496) (lf 15503909065) (lf 15503909065)) (node (lf 136904835899593) (lf 1130507971080994852) (lf 136904835899593) (lf 136904835899593)) (lf 3539327))))) (node (node (node (node (node (lf 286725) (lf 810731505138958360) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 119860458373148) (lf 125905692565667) (lf 125905692565667)) (node (lf 126458200129730) (lf 1008918479602712640) (lf 126458200129730) (lf 126458200129730)) (node (lf 1957999) (lf 134701180977188) (lf 1957999) (lf 1957999))) (node (node (lf 1400971) (lf 954868683447631936) (lf 1400971) (lf 1400971)) (node (lf 792728653582860428) (lf 1117009267364134996) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040845519) (lf 116561923784788) (lf 16040845519) (lf 16040845519)) (node (lf 1117028512710705334) (lf 1130534361507938372) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 46732801122323) (lf 7822230218754297856024) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638307680279) (lf 8486457135990288580660) (lf 34638307680279) (lf 34638307680279)) (node (lf 48934106603545) (lf 136354072559706) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195157) (lf 7453151215494289850380) (lf 3195157) (lf 3195157))) (node (node (lf 837756402512576650) (lf 981868290106933272) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911309487) (lf 9150566945342316298294) (lf 105015911309487) (lf 105015911309487)) (node (lf 1843297) (lf 1103509461450686476) (lf 1843297) (lf 1843297)) (node (lf 3195205) (lf 8781532974780047196196) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335443) (lf 109960491499548) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 1117010363385823260) (lf 15503515811) (lf 15503515811)) (node (lf 15638012101) (lf 119859653066816) (lf 15638012101) (lf 15638012101)) (node (lf 7449944113) (lf 134701315194918) (lf 7449944113) (lf 7449944113))) (node (node (lf 647199) (lf 1671179) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 15302230142) (lf 11879702695) (lf 11879702695)) (node (lf 8265082710607389065360) (lf 126457528434790) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105565) (lf 134706147213400) (lf 2105565) (lf 2105565))) (node (node (lf 7822230218758660702340) (lf 7084387477402337886232) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653868811560468630) (lf 15302295604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426767385) (lf 136354877866086) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178785) (lf 1044912086343942156) (lf 3178785) (lf 3178785))) (node (node (lf 6375596059) (lf 819754091852234780) (lf 6375596059) (lf 6375596059)) (node (lf 1153027620231151792) (lf 7822284280641524072506) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6913024035) (lf 1130525562193559572) (lf 6913024035) (lf 6913024035)) (node (lf 3359063) (lf 8781695110963702595632) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10000343173) (lf 105564659515403) (lf 10000343173) (lf 10000343173)) (node (lf 1351817) (lf 16643981340) (lf 1351817) (lf 1351817)) (node (lf 120410282221763) (lf 1116998269160849472) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007219) (lf 1130534359763107882) (lf 2007219) (lf 2007219))) (node (node (lf 139277) (lf 119856096591962) (lf 139277) (lf 139277)) (node (lf 12953460909) (lf 7822257255745224917044) (lf 12953460909) (lf 12953460909)) (node (lf 14698569923) (lf 1035953272848695380) (lf 14698569923) (lf 14698569923)) (node (lf 3162371) (lf 7010438362724686807048) (lf 3162371) (lf 3162371))) (node (node (lf 118209782210711) (lf 9150449835259330035736) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711688345) (lf 102266795671606) (lf 16711688345) (lf 16711688345)) (node (lf 9224362949183415074970) (lf 1103486371437723656) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260715) (lf 936830092259754004) (lf 3260715) (lf 3260715))) (node (node (lf 6510092317) (lf 954863182198259740) (lf 6510092317) (lf 6510092317)) (node (lf 11953868501719538221060) (lf 13691732026) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1892455) (lf 1130517865746268182) (lf 1892455) (lf 1892455)) (node (lf 3424615) (lf 999913472794493008) (lf 3424615) (lf 3424615)))) (node (node (node (lf 9740205138888510980100) (lf 12080734260) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6862972516324592599178) (lf 1008911881190768704) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695823) (lf 981894678385999944) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 1130511271360757822) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 900803493189877784) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 7822320306140008218676) (lf 12282388643) (lf 12282388643)) (node (lf 1098999269653250196) (lf 1008923972731666518) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3211529) (lf 909801897425715208) (lf 3211529) (lf 3211529))) (node (node (lf 10268893321) (lf 7896161310237346398232) (lf 10268893321) (lf 10268893321)) (node (lf 12953559227) (lf 125358017265718) (lf 12953559227) (lf 12953559227)) (node (lf 69825364451407) (lf 1130485979237498892) (lf 69825364451407) (lf 69825364451407)) (node (lf 3359035) (lf 738675007189975066) (lf 3359035) (lf 3359035))) (node (node (lf 6644129827) (lf 102263037575196) (lf 6644129827) (lf 6644129827)) (node (lf 125908377182341) (lf 1008908579568877626) (lf 125908377182341) (lf 125908377182341)) (node (lf 8121032807) (lf 137999044771866) (lf 8121032807) (lf 8121032807)) (lf 3473785)))) (node (node (node (node (lf 286731) (lf 1008889885857349643) (lf 286731) (lf 286731)) (node (lf 15369412773) (lf 13691240476) (lf 15369412773) (lf 15369412773)) (node (lf 48933703852101) (lf 112163071967296) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826438291535) (lf 1103512761596231716) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9887580933094851559428) (lf 1008911876090232843) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1433647) (lf 14362706006) (lf 1433647) (lf 1433647)) (node (lf 6510223439) (lf 14631403610) (lf 6510223439) (lf 6510223439)) (node (lf 206716307161176) (lf 1130525565817438282) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 46731190509573) (lf 8486313005409049673752) (lf 46731190509573) (lf 46731190509573)) (node (lf 11437512784544503578662) (lf 1026938374864945204) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426882121) (lf 1117018066946818144) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277079) (lf 8559955859918876213260) (lf 3277079) (lf 3277079))) (node (node (lf 8043618172539877081226) (lf 1008889887871205400) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 864796144299327646) (lf 9150593966940080570422) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510288977) (lf 1130493676355878932) (lf 6510288977) (lf 6510288977)) (node (lf 3195211) (lf 8781532975879558823974) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1089541) (lf 119852807454727) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652258) (lf 1117012562409111580) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15638012041) (lf 8486511185782886891584) (lf 15638012041) (lf 15638012041)) (node (lf 663601) (lf 1103512761730449446) (lf 663601) (lf 663601))) (node (node (lf 1302673) (lf 116556688949259) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 1409150) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229187940496) (lf 1026938377012428884) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1810621) (lf 1130534363252768862) (lf 1810621) (lf 1810621))) (node (node (lf 47830433718291) (lf 8043618169236979400728) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953510041) (lf 136351522422836) (lf 12953510041) (lf 12953510041)) (node (lf 52232909840411) (lf 1103463281693196296) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178789) (lf 675621313871790100) (lf 3178789) (lf 3178789))) (node (node (lf 10671579287) (lf 112162266054684) (lf 10671579287) (lf 10671579287)) (node (lf 6644392003) (lf 1026926280639512634) (lf 6644392003) (lf 6644392003)) (node (lf 15504007363) (lf 1130534358286712852) (lf 15504007363) (lf 15504007363)) (node (lf 3359067) (lf 8191291221909447508030) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074117765) (lf 123156846174304) (lf 11074117765) (lf 11074117765)) (node (lf 15637815433) (lf 900818893063913524) (lf 15637815433) (lf 15637815433)) (node (lf 981897982089117834) (lf 7896161336625625464904) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023603) (lf 1130511270421233712) (lf 2023603) (lf 2023603))) (node (node (lf 3288473609) (lf 1867787) (lf 3288473609) (lf 3288473609)) (node (lf 864788446912544912) (lf 9150422829054728552500) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531272257522516036) (lf 126458065109076) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3227907) (lf 738665111585325064) (lf 3227907) (lf 3227907))) (node (node (lf 963870386419859607) (lf 7896107267041817853976) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 34638576050203) (lf 7896071254737473241142) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853197) (lf 1130514566271811592) (lf 14832853197) (lf 14832853197)) (node (lf 3260721) (lf 7010456384819777716246) (lf 3260721) (lf 3260721))) (node (node (lf 6510092305) (lf 12214255644) (lf 6510092305) (lf 6510092305)) (node (lf 125907571876035) (lf 1026937275755954234) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214782563847118798886) (lf 1103509462121775126) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309935) (lf 8781695128555888640080) (lf 3309935) (lf 3309935)))) (node (node (node (lf 10268778629) (lf 1008906378532012043) (lf 10268778629) (lf 10268778629)) (node (lf 837765199679471754) (lf 125357748748360) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6375989323) (lf 1008916276150272072) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 138001460691006) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 125354526343192) (lf 10134659219) (lf 10134659219)) (node (lf 6863008549520194945170) (lf 109963242962996) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12618104422856315822162) (lf 126458199326806) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3326217) (lf 8560226073697495678984) (lf 3326217) (lf 3326217))) (node (node (lf 32437673631771) (lf 8486457120597125791768) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685058221) (lf 8265096208204882935862) (lf 12685058221) (lf 12685058221)) (node (lf 105785658223678075989245982) (lf 1130494775330652172) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3522875) (lf 7231979445490303877146) (lf 3522875) (lf 3522875))) (node (node (lf 15235063971) (lf 981890277923356700) (lf 15235063971) (lf 15235063971)) (node (lf 8412670170696942895236) (lf 1035930177333149754) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1621361843598311496) (lf 1130531060154433562) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3219847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11542953995) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 125358553333788) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166948361) (lf 116561118134336) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407076245678) (lf 1130500274633703462) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 774698310208405636) (lf 105561572507655) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449485359) (lf 1117012565899018330) (lf 7449485359) (lf 7449485359)) (node (lf 114912858317001) (lf 15034056800) (lf 114912858317001) (lf 114912858317001)) (node (lf 17249018089) (lf 1103503968455868496) (lf 17249018089) (lf 17249018089))) (node (node (lf 117108257235091) (lf 6863008534118911098904) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282388647) (lf 1026940573888233524) (lf 12282388647) (lf 12282388647)) (node (lf 66526963769429) (lf 15033417824) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195163) (lf 7453178237092054122508) (lf 3195163) (lf 3195163))) (node (node (lf 1279038238836817932) (lf 125354527146008) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1581121) (lf 1117018064128245814) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942032) (lf 1130496974890811412) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211601) (lf 792726998811541546) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630585349) (lf 229383) (lf 4630585349) (lf 4630585349)) (node (lf 1450151) (lf 1117015860944044060) (lf 1450151) (lf 1450151)) (node (lf 128107132035209) (lf 1035953271506518080) (lf 128107132035209) (lf 128107132035209)) (node (lf 974899) (lf 1130507971483648042) (lf 974899) (lf 974899))) (node (node (lf 1433739) (lf 14362435670) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 8043600170231632674868) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 8265123246295321624660) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884563640414) (lf 630578720528236552) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 84023517438318590189256710) (lf 9150422813661565763608) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16711606425) (lf 7379535399074901999670) (lf 16711606425) (lf 16711606425)) (node (lf 1558295504352788506) (lf 1130488177992351752) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162407) (lf 738671708655091732) (lf 3162407) (lf 3162407))) (node (node (lf 14966579351) (lf 125356405587996) (lf 14966579351) (lf 14966579351)) (node (lf 15235326147) (lf 864793391492759610) (lf 15235326147) (lf 15235326147)) (node (lf 128108474425509) (lf 1130494776001740822) (lf 128108474425509) (lf 128108474425509)) (node (lf 3539291) (lf 8781695118660283990078) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221798021) (lf 136350985707640) (lf 13221798021) (lf 13221798021)) (node (lf 10994520702000933650442) (lf 125356406571060) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912724033677) (lf 9150539933640156676168) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859795) (lf 134701986283568) (lf 1859795) (lf 1859795))) (node (node (lf 5436219409) (lf 16643981323) (lf 5436219409) (lf 5436219409)) (node (lf 3557187619) (lf 7822284277342989189172) (lf 3557187619) (lf 3557187619)) (node (lf 1531272257522401300) (lf 1117009264277127252) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293443) (lf 792708307113869320) (lf 3293443) (lf 3293443))) (node (node (lf 1677910025) (lf 9150485864056349065240) (lf 1677910025) (lf 1677910025)) (node (lf 1414162721943142426) (lf 8486367065097252634678) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1826911) (lf 137997836812296) (lf 1826911) (lf 1826911)) (node (lf 3424565) (lf 792716003695263766) (lf 3424565) (lf 3424565))) (node (node (lf 10625756967207314882576) (lf 900822184887795740) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 117111747322053) (lf 963872583295090746) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257831) (lf 1130496975293464602) (lf 15638257831) (lf 15638257831)) (lf 3359091))) (node (node (node (lf 900803498022609028) (lf 864793392365174842) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 103915460059301) (lf 119860459044954) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712335) (lf 126457259802696) (lf 1712335) (lf 1712335)) (node (lf 7986798679) (lf 1103512763341062206) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403111059) (lf 83571339657240) (lf 10403111059) (lf 10403111059)) (node (lf 169328347856916) (lf 1008918478797406260) (lf 169328347856916) (lf 169328347856916)) (node (lf 14430134423) (lf 8486511200076538052698) (lf 14430134423) (lf 14430134423)) (node (lf 3260685) (lf 5534689831825006821388) (lf 3260685) (lf 3260685))) (node (node (lf 50031738740763) (lf 8265105198911463276568) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956087) (lf 954863185017077814) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245099727) (lf 1130507969470382092) (lf 122610245099727) (lf 122610245099727)) (node (lf 3309887) (lf 936833390794637338) (lf 3309887) (lf 3309887))) (node (node (lf 12013887651) (lf 1116998268757737500) (lf 12013887651) (lf 12013887651)) (node (lf 15503794371) (lf 918844288031850560) (lf 15503794371) (lf 15503794371)) (node (lf 136904835915977) (lf 1103478676735262756) (lf 136904835915977) (lf 136904835915977)) (lf 3408255)))) (node (node (node (node (lf 1597573) (lf 100059182235659) (lf 1597573) (lf 1597573)) (node (lf 10847144907794593103878) (lf 116556688949276) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874249) (lf 117660629778496) (lf 57729796874249) (lf 57729796874249)) (node (lf 909417) (lf 1130511269750145062) (lf 909417) (lf 909417))) (node (node (lf 647185) (lf 13422911560) (lf 647185) (lf 647185)) (node (lf 4228243495) (lf 1117015864433901664) (lf 4228243495) (lf 4228243495)) (node (lf 114912724066449) (lf 1867980) (lf 114912724066449) (lf 114912724066449)) (node (lf 2105595) (lf 1130534362313244752) (lf 2105595) (lf 2105595))) (node (node (lf 117110136283269) (lf 8264961083723387158552) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282290327) (lf 1026943872423166004) (lf 12282290327) (lf 12282290327)) (node (lf 66526426865689) (lf 126459139047526) (lf 66526426865689) (lf 66526426865689)) (node (lf 3391773) (lf 765688908372852748) (lf 3391773) (lf 3391773))) (node (node (lf 516127) (lf 98967589650460) (lf 516127) (lf 516127)) (node (lf 12953575601) (lf 12214845494) (lf 12953575601) (lf 12953575601)) (node (lf 140752589668560) (lf 1103496267847827476) (lf 140752589668560) (lf 140752589668560)) (node (lf 3391829) (lf 882802289893998640) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483200005) (lf 8455946251) (lf 2483200005) (lf 2483200005)) (node (lf 1908903) (lf 136354743648284) (lf 1908903) (lf 1908903)) (node (lf 1486230763019452426) (lf 126456722931776) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2023669) (lf 138000118513706) (lf 2023669) (lf 2023669))) (node (node (lf 1695919) (lf 125358956437594) (lf 1695919) (lf 1695919)) (node (lf 4362477585) (lf 819754096684089396) (lf 4362477585) (lf 4362477585)) (node (lf 14295916691) (lf 981901275455766612) (lf 14295916691) (lf 14295916691)) (node (lf 17249018081) (lf 7010429355525432049672) (lf 17249018081) (lf 17249018081))) (node (node (lf 118207768879251) (lf 8043645190834743672856) (lf 118207768879251) (lf 118207768879251)) (node (lf 2039989) (lf 8043618185729653817398) (lf 2039989) (lf 2039989)) (node (lf 122610245001371) (lf 1130494775062216712) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309863) (lf 855765298966937620) (lf 3309863) (lf 3309863))) (node (node (lf 6510092319) (lf 98964502642716) (lf 6510092319) (lf 6510092319)) (node (lf 14161633475) (lf 9150485882748046737466) (lf 14161633475) (lf 14161633475)) (node (lf 1099005867797004452) (lf 1103486372377247766) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3342687) (lf 999906875724726340) (lf 3342687) (lf 3342687)))) (node (node (node (lf 319495) (lf 954862086377865268) (lf 319495) (lf 319495)) (node (lf 96218878664867) (lf 125356540788790) (lf 96218878664867) (lf 96218878664867)) (node (lf 936861435992506508) (lf 117661166649416) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2040053) (lf 1130531061630828592) (lf 2040053) (lf 2040053))) (node (node (lf 11879456905) (lf 810731499300290584) (lf 11879456905) (lf 11879456905)) (node (lf 12550840499) (lf 8486367063997741006900) (lf 12550840499) (lf 12550840499)) (node (lf 1098999269653364932) (lf 981902374967394390) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3514795) (lf 882780299661443080) (lf 3514795) (lf 3514795))) (node (node (lf 5972893717) (lf 1008918476918358040) (lf 5972893717) (lf 5972893717)) (node (lf 9224227824150620029082) (lf 8486403093894271664182) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690034719) (lf 1103512759717183496) (lf 53332690034719) (lf 53332690034719)) (node (lf 3359031) (lf 936831191771381782) (lf 3359031) (lf 3359031))) (node (node (lf 2885984291) (lf 1008908577555300380) (lf 2885984291) (lf 2885984291)) (node (lf 125907571875973) (lf 981886981804605498) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911015) (lf 1103489671180615706) (lf 16040911015) (lf 16040911015)) (lf 3375481))) (node (node (node (lf 352267) (lf 12482723847) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 13691617406) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 1117002667207360584) (lf 14966972619) (lf 14966972619)) (node (lf 16712130743) (lf 1103503967650562116) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 11543969816) (lf 14161240211) (lf 14161240211)) (node (lf 99517816152213) (lf 112162266660916) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553951382) (lf 15302606938) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244303) (lf 6272559594774731063308) (lf 3244303) (lf 3244303))) (node (node (lf 85232590957989897477251082) (lf 963853891597418520) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823216705591) (lf 963870384271835190) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008928926708973726) (lf 1130517865075179532) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3440961) (lf 8781397866791225835556) (lf 3440961) (lf 3440961))) (node (node (lf 1315079680977813508) (lf 1035937872303685660) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 15503909059) (lf 1026930679088742464) (lf 15503909059) (lf 15503909059)) (node (lf 16712016101) (lf 1103489671851704356) (lf 16712016101) (lf 16712016101)) (lf 1138695))))) (node (node (node (node (node (lf 548869) (lf 864774700667502616) (lf 548869) (lf 548869)) (node (lf 12148121765) (lf 15302492188) (lf 12148121765) (lf 12148121765)) (node (lf 126458200178888) (lf 125358017347648) (lf 126458200178888) (lf 126458200178888)) (node (lf 8523735143) (lf 1103503965503078436) (lf 8523735143) (lf 8523735143))) (node (node (lf 1663115) (lf 963875882702389312) (lf 1663115) (lf 1663115)) (node (lf 846773498580123788) (lf 116559776301140) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1712209) (lf 14362968150) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 1130517869235929162) (lf 2039929) (lf 2039929))) (node (node (lf 29139004497941) (lf 8043591147639215128600) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638307581975) (lf 116560312827956) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348809) (lf 14630764634) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162391) (lf 7674512144379207122956) (lf 3162391) (lf 3162391))) (node (node (lf 981871590588432522) (lf 1026943870544117784) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105015911309471) (lf 981884782781349942) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690018385) (lf 1130534357749841932) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227973) (lf 1044925280483475492) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597587) (lf 116553869918215) (lf 1597587) (lf 1597587)) (node (lf 12282355879) (lf 1008926169741606940) (lf 12282355879) (lf 12282355879)) (node (lf 13490495625) (lf 9150566950839874437184) (lf 13490495625) (lf 13490495625)) (node (lf 7449747505) (lf 137999850078246) (lf 7449747505) (lf 7449747505))) (node (node (lf 647215) (lf 1671307) (lf 647215) (lf 647215)) (node (lf 12819243183) (lf 15436447846) (lf 12819243183) (lf 12819243183)) (node (lf 941365585509941392) (lf 16644669560) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2105533) (lf 138004682096728) (lf 2105533) (lf 2105533))) (node (node (lf 954862087049461892) (lf 7379535382582227583000) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1499317) (lf 1117018063994028084) (lf 1499317) (lf 1499317)) (node (lf 103971162662587912732344344) (lf 16644030584) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3211553) (lf 1071933684510818316) (lf 3211553) (lf 3211553))) (node (node (lf 4228112407) (lf 837768490630152220) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 7896071256936496496698) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 1103509461987557396) (lf 15504023779) (lf 15504023779)) (node (lf 3424599) (lf 882809986475393086) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074084997) (lf 116559776407636) (lf 11074084997) (lf 11074084997)) (node (lf 1908901) (lf 1032220) (lf 1908901) (lf 1908901)) (node (lf 8043708269824413548682) (lf 981896882375311432) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056439) (lf 1103486374122078256) (lf 2056439) (lf 2056439))) (node (node (lf 3288473613) (lf 125359358738443) (lf 3288473613) (lf 3288473613)) (node (lf 11879686289) (lf 8264979113515059462196) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 15302557780) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 675614716802023432) (lf 3187075) (lf 3187075))) (node (node (lf 819742003801809042) (lf 864774699795087384) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 2039961) (lf 9150422830154240180278) (lf 2039961) (lf 2039961)) (node (lf 9224371956382669815962) (lf 1130507969201946632) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178801) (lf 999880487445659668) (lf 3178801) (lf 3178801))) (node (node (lf 4362280977) (lf 963870381587218460) (lf 4362280977) (lf 4362280977)) (node (lf 1459205866317692932) (lf 1117004870257147962) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 57731273482279) (lf 134700241453078) (lf 57731273482279) (lf 57731273482279)) (node (lf 3457383) (lf 1044949469739286608) (lf 3457383) (lf 3457383)))) (node (node (node (lf 9740205143286557491204) (lf 98964502642699) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 783720904639398026) (lf 12886310976) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465227) (lf 1026943873765343304) (lf 5436465227) (lf 5436465227)) (node (lf 8523817079) (lf 1130514569895690302) (lf 8523817079) (lf 8523817079))) (node (node (lf 1543675923) (lf 954846689523630104) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 8265042163909842763828) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 15302574166) (lf 1761367) (lf 1761367)) (node (lf 3227913) (lf 8781559980984648679432) (lf 3227913) (lf 3227913))) (node (node (lf 10268876937) (lf 8043735262827291246616) (lf 10268876937) (lf 10268876937)) (node (lf 12685107381) (lf 13691699254) (lf 12685107381) (lf 12685107381)) (node (lf 105784551419033653416149022) (lf 1103466580496564236) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391803) (lf 747682206444732442) (lf 3391803) (lf 3391803))) (node (node (lf 11208532131) (lf 900825483422728220) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172896167502018) (lf 15302344762) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274569) (lf 1103503964831989786) (lf 7047274569) (lf 7047274569)) (lf 3506553)))) (node (node (node (node (lf 286739) (lf 1008889888743620632) (lf 286739) (lf 286739)) (node (lf 15369281669) (lf 963886874261880860) (lf 15369281669) (lf 15369281669)) (node (lf 57729796874309) (lf 8043735284817523802176) (lf 57729796874309) (lf 57729796874309)) (node (lf 13503584176538181550126) (lf 1130534359360454692) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1206973497100812292) (lf 1008911878976176192) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3288719403) (lf 117659287928918) (lf 3288719403) (lf 3288719403)) (node (lf 6510223433) (lf 1117012568046501978) (lf 6510223433) (lf 6510223433)) (node (lf 206716307046488) (lf 1103509465611436106) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 46732801187861) (lf 98966247473176) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503578646) (lf 117659824472116) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48934106505241) (lf 125359358984288) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293463) (lf 8781316788803793485836) (lf 3293463) (lf 3293463))) (node (node (lf 1946378261) (lf 1035953268822163480) (lf 1946378261) (lf 1946378261)) (node (lf 864796144299262110) (lf 1008906380545622070) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1585320401457315920) (lf 1103473178103300116) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244363) (lf 8781559997477323096102) (lf 3244363) (lf 3244363)))) (node (node (node (lf 872488965) (lf 119852807454731) (lf 872488965) (lf 872488965)) (node (lf 11879637157) (lf 119855223881756) (lf 11879637157) (lf 11879637157)) (node (lf 128107132035269) (lf 123158187999296) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047094321) (lf 1130534359494672422) (lf 7047094321) (lf 7047094321))) (node (node (lf 1433745) (lf 1008923970718318603) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 6863008549512073887796) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 117661971955796) (lf 1728595) (lf 1728595)) (node (lf 1153058959936684220) (lf 1103512766159634536) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 30238650343447) (lf 8264979098121896673304) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711688375) (lf 12080627764) (lf 16711688375) (lf 16711688375)) (node (lf 1558297154224275530) (lf 1103464381204840456) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195173) (lf 7010456383720266088468) (lf 3195173) (lf 3195173))) (node (node (lf 12819095707) (lf 954862082686615580) (lf 12819095707) (lf 12819095707)) (node (lf 1614019) (lf 8486367067296275890234) (lf 1614019) (lf 1614019)) (node (lf 15504007331) (lf 1130488178931875862) (lf 15504007331) (lf 15504007331)) (node (lf 3391835) (lf 999903577189843006) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221601413) (lf 15302230155) (lf 13221601413) (lf 13221601413)) (node (lf 1908873) (lf 112162267037748) (lf 1908873) (lf 1908873)) (node (lf 114912724082885) (lf 8265096218100487585864) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056419) (lf 1130514568956166192) (lf 2056419) (lf 2056419))) (node (node (lf 5435957257) (lf 1867915) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 837768495193604148) (lf 1466419) (lf 1466419)) (node (lf 1531272257522515988) (lf 1035944470984310868) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3252619) (lf 8781388844198808289288) (lf 3252619) (lf 3252619))) (node (node (lf 963870386419851410) (lf 8265042148516679974936) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1414164371814629418) (lf 8043645207327418089526) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101305045) (lf 1103496267042521096) (lf 15101305045) (lf 15101305045)) (node (lf 3309873) (lf 693636811892932630) (lf 3309873) (lf 3309873))) (node (node (lf 10625612833327407104016) (lf 1116992771199516700) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 117111747289283) (lf 116560715481146) (lf 117111747289283) (lf 117111747289283)) (node (lf 15638257891) (lf 1130534358420930582) (lf 15638257891) (lf 15638257891)) (node (lf 3441009) (lf 1044957166320730200) (lf 3441009) (lf 3441009)))) (node (node (node (lf 10268844169) (lf 12214951990) (lf 10268844169) (lf 10268844169)) (node (lf 97318390292645) (lf 13423181896) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 1035953272043389000) (lf 7449731147) (lf 7449731147)) (node (lf 8523800679) (lf 1130525565012131902) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094675) (lf 1035911484024258584) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 9150485879449511854132) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 136353804124246) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178765) (lf 999873890375893000) (lf 3178765) (lf 3178765))) (node (node (lf 32437539397651) (lf 116558433779736) (lf 32437539397651) (lf 32437539397651)) (node (lf 1564735) (lf 1026937275487518774) (lf 1564735) (lf 1564735)) (node (lf 123710025195735) (lf 1130496974353940492) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162431) (lf 855768597501820954) (lf 3162431) (lf 3162431))) (node (node (lf 11476983971) (lf 1008911876090232860) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172895966150788) (lf 136351925076026) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835916005) (lf 1130534358689366042) (lf 136904835916005) (lf 136904835916005)) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 11543863324) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 1035944469373550620) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 9150539929242110165056) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040706222) (lf 1103486373450989606) (lf 16040706222) (lf 16040706222))) (node (node (lf 918813498284261508) (lf 105561572507659) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3154468903) (lf 119858311184474) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 1117015866581385312) (lf 123709085573325) (lf 123709085573325)) (node (lf 1153058410315284712) (lf 1130525566220091472) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 117110136283283) (lf 7084369463003828371480) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388631) (lf 119858847760436) (lf 12282388631) (lf 12282388631)) (node (lf 53332287332377) (lf 1117015861346893920) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244315) (lf 693631314334793740) (lf 3244315) (lf 3244315))) (node (node (lf 1302559) (lf 126454038577176) (lf 1302559) (lf 1302559)) (node (lf 4362592305) (lf 125356540411958) (lf 4362592305) (lf 4362592305)) (node (lf 123709958095056) (lf 1103478675661520916) (lf 123709958095056) (lf 123709958095056)) (node (lf 3244369) (lf 855777393594843178) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1409392645) (lf 229387) (lf 1409392645) (lf 1409392645)) (node (lf 11879637129) (lf 123153758814236) (lf 11879637129) (lf 11879637129)) (node (lf 1044949476249731208) (lf 15302393920) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 811059) (lf 1103489672254357546) (lf 811059) (lf 811059))) (node (node (lf 1695883) (lf 117656200593419) (lf 1695883) (lf 1695883)) (node (lf 8781505959783715651750) (lf 8264961099116549947444) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430150867) (lf 1026940576035717204) (lf 14430150867) (lf 14430150867)) (node (lf 1720444884563640382) (lf 5534689829625983565832) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 84023517546404981246148614) (lf 837753102030815256) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1581237) (lf 918836590779252790) (lf 1581237) (lf 1581237)) (node (lf 12765570287405265141786) (lf 1103472077786349576) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211559) (lf 747678907909849108) (lf 3211559) (lf 3211559))) (node (node (lf 14966841503) (lf 1035926877187244060) (lf 14966841503) (lf 14966841503)) (node (lf 1663171) (lf 7822320309438543102010) (lf 1663171) (lf 1663171)) (node (lf 125909316706469) (lf 1130496975025029142) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162463) (lf 936856480538820676) (lf 3162463) (lf 3162463)))) (node (node (node (lf 7231862348606289805445) (lf 819754097556504628) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1342097980609806346) (lf 12081004596) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 121510062301325) (lf 954873080621727816) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859763) (lf 138000521166896) (lf 1859763) (lf 1859763))) (node (node (lf 9731940489) (lf 16644137080) (lf 9731940489) (lf 9731940489)) (node (lf 3557187603) (lf 8043645206227906461748) (lf 3557187603) (lf 3557187603)) (node (lf 121510330785989) (lf 1026940576169934934) (lf 121510330785989) (lf 121510330785989)) (node (lf 3318163) (lf 8781442887394336833544) (lf 3318163) (lf 3318163))) (node (node (lf 5972893719) (lf 900803496814116888) (lf 5972893719) (lf 5972893719)) (node (lf 105015911276699) (lf 105565330604086) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690034775) (lf 1130525561388253192) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473717) (lf 855766398478565398) (lf 3473717) (lf 3473717))) (node (node (lf 10625756967207314849808) (lf 112162668757020) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 125907840344261) (lf 8265123232001670463546) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911075) (lf 1130500273828397082) (lf 16040911075) (lf 16040911075)) (lf 3391859))) (node (node (node (lf 1138699) (lf 981886982677020730) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 15302492332) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 1035937873914544200) (lf 14966989007) (lf 14966989007)) (node (lf 7986798647) (lf 1130534361105285182) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 963864888458526744) (lf 12013723795) (lf 12013723795)) (node (lf 1387137825643986964) (lf 125358017249332) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16577716439) (lf 123159932829786) (lf 16577716439) (lf 16577716439)) (node (lf 3293453) (lf 5682263784414951669772) (lf 3293453) (lf 3293453))) (node (node (lf 50031738707987) (lf 1026938372985896984) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823350956079) (lf 8265105215404137693238) (lf 69823350956079) (lf 69823350956079)) (node (lf 122610245099679) (lf 1103489670241091596) (lf 122610245099679) (lf 122610245099679)) (node (lf 3350935) (lf 999883785980543002) (lf 3350935) (lf 3350935))) (node (node (lf 15235113123) (lf 105561572507676) (lf 15235113123) (lf 15235113123)) (node (lf 14430101705) (lf 7822320312737077985344) (lf 14430101705) (lf 14430101705)) (node (lf 16712016103) (lf 1130500274499485732) (lf 16712016103) (lf 16712016103)) (lf 3441023)))) (node (node (node (node (lf 1204363) (lf 100064886702108) (lf 1204363) (lf 1204363)) (node (lf 10847144912192639614982) (lf 1008923970718318620) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57730333745161) (lf 963875881829974080) (lf 57730333745161) (lf 57730333745161)) (node (lf 909393) (lf 1130514568285077542) (lf 909393) (lf 909393))) (node (node (lf 253963) (lf 119860458774618) (lf 253963) (lf 253963)) (node (lf 7449468967) (lf 126459139424358) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556881) (lf 136354744336504) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056413) (lf 134705073340504) (lf 2056413) (lf 2056413))) (node (node (lf 810731505810817156) (lf 1026920780799590424) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16577388711) (lf 123157382692916) (lf 16577388711) (lf 16577388711)) (node (lf 66526963769417) (lf 16644866168) (lf 66526963769417) (lf 66526963769417)) (node (lf 3440925) (lf 792710506137124876) (lf 3440925) (lf 3440925))) (node (node (lf 778271) (lf 119858310889500) (lf 778271) (lf 778271)) (node (lf 17248559295) (lf 1116992771602710582) (lf 17248559295) (lf 17248559295)) (node (lf 140752589652176) (lf 1130517865612050452) (lf 140752589652176) (lf 140752589652176)) (node (lf 3424597) (lf 909823887658270768) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630683653) (lf 98967590363188) (lf 4630683653) (lf 4630683653)) (node (lf 1450149) (lf 15301853212) (lf 1450149) (lf 1450149)) (node (lf 1486237360290619402) (lf 1035933475868033088) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 2056437) (lf 1130525563669954602) (lf 2056437) (lf 2056437))) (node (node (lf 927837191354318986) (lf 14630469643) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1369129474381430800) (lf 7084387492795500675124) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14698602707) (lf 1026943874570649684) (lf 14698602707) (lf 14698602707)) (node (lf 17249018049) (lf 7674512142180183867400) (lf 17249018049) (lf 17249018049))) (node (node (lf 118208171548823) (lf 8265006119719660945432) (lf 118208171548823) (lf 118208171548823)) (node (lf 16711590041) (lf 8264979114614571089974) (lf 16711590041) (lf 16711590041)) (node (lf 9224371956933029675210) (lf 1130496974085505032) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162411) (lf 8191210134026410508308) (lf 3162411) (lf 3162411))) (node (node (lf 4362313753) (lf 837769590141796380) (lf 4362313753) (lf 4362313753)) (node (lf 15235375299) (lf 900822188511789114) (lf 15235375299) (lf 15235375299)) (node (lf 9003056068993060733092) (lf 1130507970141470742) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440993) (lf 1044942872669519940) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1122313) (lf 1008905281906409524) (lf 1122313) (lf 1122313)) (node (lf 102816082665643) (lf 12215222326) (lf 102816082665643) (lf 102816082665643)) (node (lf 990906280989769868) (lf 9150548940839411433544) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2007269) (lf 1103512762401538096) (lf 2007269) (lf 2007269))) (node (node (lf 14026940553) (lf 819738698689249304) (lf 14026940553) (lf 14026940553)) (node (lf 12148170915) (lf 105565196386356) (lf 12148170915) (lf 12148170915)) (node (lf 1098999269653364884) (lf 1026943874704867414) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3547567) (lf 8191237149027105013768) (lf 3547567) (lf 3547567))) (node (node (lf 48929945329673) (lf 125358017019928) (lf 48929945329673) (lf 48929945329673)) (node (lf 9224227824150619963546) (lf 109963377180726) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825498701911) (lf 1130534357481406472) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408183) (lf 999881586957287446) (lf 3408183) (lf 3408183))) (node (node (lf 6644080675) (lf 125356808290332) (lf 6644080675) (lf 6644080675)) (node (lf 125908377247941) (lf 1026943872825819194) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577781927) (lf 1130514567479771162) (lf 16577781927) (lf 16577781927)) (lf 3408249))) (node (node (node (lf 614411) (lf 12482723851) (lf 614411) (lf 614411)) (node (lf 103915728511117) (lf 981901278542774356) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714443) (lf 1008922878454530132) (lf 16040714443) (lf 16040714443)) (node (lf 16577781975) (lf 1130525565414785092) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 6715425574329711493144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148056213) (lf 8043735278220454035508) (lf 12148056213) (lf 12148056213)) (node (lf 53332287348821) (lf 1117018066544164954) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260687) (lf 6493920523659648335884) (lf 3260687) (lf 3260687))) (node (node (lf 85232590957989897410068490) (lf 8265123213309972791320) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96111964126363120197550110) (lf 8265123229802647207990) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1008928926708908190) (lf 134699570364428) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522881) (lf 792723700276658212) (lf 3522881) (lf 3522881))) (node (node (lf 160531180961796) (lf 13422362652) (lf 160531180961796) (lf 160531180961796)) (node (lf 15503909071) (lf 109964048269376) (lf 15503909071) (lf 15503909071)) (node (lf 15638241481) (lf 1130514568150859812) (lf 15638241481) (lf 15638241481)) (lf 83572212072472))))))
set_option maxRecDepth 524288 in
private def p33751 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16c06880a90dfa1b3c39c90871c5e41cc2dd90b1872a0c0c1c5508782da065c117809b04ee391403e827d1cc20a3c0db8ead20d206cc6e7805b01a202a437c86c70e8e0afc34d83951b5b0c641c5416d8d3605b4158816f86320e4a0b6c22f013609f473082451abe033413b8e451c5e078402e8dad20ee37bc02682c90102025c147807d0d362a2c0b6838b072a0afc83787471d3a1b1c22a84510d8a1cfc7428e9104aa00d41d4816f00291cd68438734a12306840994dad9b5a09146af4dad845e026c13b8e45214e0ac471781e104fa3984147807d0d3605b41c583951b5905b6117809b04fa398413b8e4503c20a3c181909102d9409e15f9027043542b63f58734a14f1a6c84cc39306560e3a117c22f016642c2117cd8701361f4406280790d42429c7228289216206dc0d981af1d5a373c6f78191045e0554856422f80b641a4545909901520a5c1178e2ea163026c3e890af854e1a6c85550ad8482357a855c39d071d42a63f68714a14f361c04d87d1018a2a2c15380790d361a64137826d1c1e00940148039212e37bc0c8808b0dde1b1c38990a7071e02ec0db81b3089a3ab46e78e9101d614b40bd50a781360e743e8c6a10d360a1c1458085055a428a164c09b0d421a6c05580ad015e0e3c16487d1050e429614590a383d209b23e8c09b0d3602b4057838f059239841ca87d1016202ac34c809101b6035c2258e9d1abe3a44545831900b201fc717829120dd42860548715213f1fb437d509d8e4a074284cc0eb00b64262836d06d032202046c3509b81d602a484cc6f90df61bf436386cb0d9e1c9438a870b03a205ec2ab8134a12f06bc8005093809a02526d6d09302a2056c0aa8dad1b9e42560768146a1270344545805d039e1c9439486c70d9e1be439a86e70152087403480610b8a122c01a8e9d1ff63a12848c05d04361cd436386e3019a2a2c848815500060182848c05d02aa04cc847c21b211b1c343e5873aa11704cc03090898e0e421e3f586e2a10b1c9c841c7ed0e0942062158074a0f31a6c0429078a0ff1144225507d8dae1cf204dc09b154141ee39e80a90dae1c020c6c69b0d32063283cc2ad04d141de34d86990313020c0c44a8b832e1a6c34c8199033637bc6e786d3810606322ddc1e1043505b618d8dce81371a6c34c8a8b07160e543e885bb016a02e405e828d05620a9c1568e2f1cc2391402e81e100fa1b4c04d82bf0e8e1b1c39f825520ea37bc0ba816d133d41d634d86990311063607a818c8da70e543695073857e02a43a390718fd61be2837c69901aa0afc3a386c70df202a423390668da71a6c34c80d1057e1d1c3a686c70da61be439580a920d23ab42bf858503aa41b40c48dee8b772a2c3e8869b0d32193c31f8393016602ec0db81af1d5a41bc748844d076216ec12385c0a0df37bc83686990a5a267a836c18f032236b46c3906b80960252834c69908da419e8148e908fa31a6c05680af07251b6e36d87d0a08b199c35b8fe39fc61a22545c69d0c9e191c31f8ea71516411483385bb0d2e3ac453884191d3a3fec11585e0a0cf2a2c2fe8aaaa08b41142fd8aaaa08b1a74323863f0d2e2aaa545c31b1515400634d86991fcf020c0c64a8b86323a9c34c86510c9e191c31f836f1b9e3f9c2dd8eb10bc22a2c27e81b709023fec800857e95171a6454584eb1d5a06dc2408582951717945454fe78bc62ab41c6c6671fcd0e2e1c680b907151efe28f848f0bd61efa3b1c66107aa154c26e46df8dbe1d8a0f9d0450ec907c60f881f30cb5419632e85f50d2d0bc608081fb05e1418e26790618f421a3436ec6dd0fcd1b8637087f0a0bf0d4431c8530a0bb1e8416986dd0eb20bd282dc6670d71416617a90578fbe1d4e3f78752a0ab1f7c34646d98fc21b643be83988dc31b843ee868ca0a719d427650518c720bd2827c6670d1941360f6802a8ef31b843bc504b896614c2824c6730d711d763f9875ca08f1fc4822c7f30ea1410e16882f48fb31f6431d479f8fc61e7a820c0fd01f6196a81fc79b0f5b1fcc3d6503d8db21d8418747a58fe61e923aac7e30ea940ee01280270b6140e60fb82af04cd40de1568264a06b154c1ef845a8f7f1a24256c58f0fc21f8c3df44a3894602c425650338cbe16ea818c67306ea0c32817c4b1099940b627c84f301fd40ae17e80f1023d40a6043847b076e113264dcc9f0bca326a813c7350fd61d1a1b0c69b06d20d82812c69b06c115ee24081b509f215ea3b7c7eb0edd408e1b586aea043100c33f8400a03f1f2c386501d8806406e2e785d30cb5406605b802a83db07ac0f6865aa02f19fc23d8402a02b11ec20050138d2e19e433d8408a023121405f500f8c92195427e47b78fd61eda806c55108c5402e53483691765402623b84aaa00f1a6c5f8500585521862801c08708f6111a800c69d0d3e167a2c8c5930b221aba7ffcd4d0a5a355a7fec4fd0cfe3fea7fac08707623fd27fdc475084615f61d784028af315f405d85789fe311d47f84ff988ea10ac2014ff781be10c403a4ff5889e11cc2234ff388ea10ac2004ff1885612aa7f7c66d0a461a327f6c6510c863fae2a886ae9fd317747eb44998932128405f4fe78d163f9635b8fe38fba3f863f987f09fbf03f40c34fdd8cda1a327edc4bb097a00aa7ecc2d906e20d3a7ebc1ef055608b27eac4b50a5d) (ReplayFast.packedGroup 6 0x299a868c05d1baa3634868460da2121d94895860d1ba544ae6ed91270d3605b4895912f14c62ab41b9832b14cd44be35090a6a257376c35090a7225544b68948bb0a2571a6c8958a628c1b1d9488486a10d3a085c1d2860ca24f1a8488dc08501020a1c429460da212374c02e87651bae376c149869b033a0e5c0688bb11122310c15f907306fa1d2c23287db0e72088430b860d1bdd44263b2911b2212375a853c23105051d963b29113214e1de63b2839d0eca444c31f864f0d360e3c0d98daf21be08fc124824b1a6a16f40aa89908ecb449c3b28ddb0ef20dcc31f864f047e092c2de8d208ecb449c3298647031a08d4192876522520b14895caad06fa297a894d12906e20df46215129973a0dcc5ab47658c9e18fc11f824b0b7a06343298647046a0c943bc8b93224e0ae416c876506a11de6327863f047e092c2de9129186d1d961cc87790ec944a61628aa0a24f18fc327869b047e092c2de8be6a24b0dd45a25123a0ae0bca890c25b0e861f6c39c911f8d9e44762e28610a237444c853c1af214d4466338855f0d71445e16982f2a22b399c2378e76831b06b40c65113856a0a9c051511185b20df41a8510f856a443623c86168fe31fcc3f8905a8e0b1c143f686e49fff3ffc69a510b890a185a884c2b90146441e15a91058906185a881c479017d440614782911c2143fe23690eaa0d71a6c0d9831b0725362605680b320d535a66c48d63031e35a26c4c1930322362287ec0bb0c2d43ee0d9831b028d439e16990e6a1f3095c054909f0e811cfe3f5873ea1ef1a648148e38a1eb00bc04650f38fb61ce2878c72921df1f6c37350018d3601dc03d807d1ba638440d79000a1db1a6423790eba052387a874c05b0152431409d509781ca03ac84b50e785e607cc1a850e58fe61d9284bd0971ba543460f090d0a1c71a6481450e18c0e310a86fc69b06824376198838aa1b7415c3454b99973a181c5cc5059a0b21a2a378c7ed0de1028e04d8621014543663658e96a1af1b2c6c150d580261102867c7ed0e8142de85b8738a1330174367507f8102036c04a50798df21fac37750778102010c04a422f88e608ba72ec6fd01511f463138e228d9f078410e46cb890241da117c0810d3241fa051c0a3045e032c6a1422f8012026c70a864f0c8e18fc12782450bc239742de85c91a31028e36580810136430c0048e15053e017434d80a30172065c0d981af1bae01ec05486fd0d9e1ce41178e5d0b9208740ec81e104da38ca051c6cb0102002470a809b20f2426471990a7017a433c05187d0a19f078414f805d0d3206346eb90cf043a40a472790771cb214b4869c6071a0d433e0c68dd721860a7c02e87390d9e1bf405481a520ee396284cc69b055a426283cc69b00f601f46eb8e3320034004156802504d91f46861829f00ba1a6c05486fd0d9e1ce43e8830307260ab471981e1043a172472e822f848e093c11747d180ba1a6c10d85bb03b238cc156826c8d97026c86180091c2a0a7c02e869b0fa235cc83c80791c66434c86a86cb219e02a41c980bd01461a640c68dd7034a05bc72c46cb83c201e414f86cb0df543560628d72a1a7002470a87d120f238cc0f08d7300f2026c14f805d0606434610d87370d971b2c3a08256a19f01e40cb80c50151430e34c846f216b40a4727418d8106063283bc69902df13e42c140a3a0ee430a004c69b056200240cb90988013026c85a816f053601f43e8907905621a6c118831904760e2c1c98395036e06cc051822f001235946b590bf1a5508be6fb8d43217e36ea004c07d018e0022051c699014611bc814822ea16b05bc3e89079216a026a866c061000604ca3a4c7ed0e91432e0438473017d05be118816ea193431405446d78dae02a2863c7db0e15431638590b78fb61bf236bc6ff203e04ca363c6d70e9d002614a82bf20e61d1c004805b0d8e42dc6db4d8d80f601f46ea416f85621a6c6c6816ea187375c0d08dbaa183020483550bb8fd61c1a6c6c6a1056202040b68283013602b40cb81b7036606bc85a807d053642ec6fb8db11ba2382406884711b1a426c0aa823b1a713636040818f012a012c6c650bb81360ac4040816d216a0a6c03e81b3036e065c85d8dbb1cb211c485f823b1a85426e02d909aa17f016c01980cb02aa42f60309071815241c437150bb81360ac4040816d216a077414d807d0d36034418c838b072a42e615f87470d8e42de39f8256a16b38cc11e87198c4a390a164c7cb0e3108be14d807d1c9e3a34068847120e505b634d90b681371a8434d809b045e02040b682c9056242d414190b783de09b285aca8b0591421e21183ea9b5b077403e845508a23a14748804107520052545c69b073a36b2164ca8b02da383c71781db00ba08bc04082c901361a6c8438e61054e09cc722807d052e42d485b83930606086c39c87db0dfa02fc23280a8a16f026c11782731c8a0a5c03e805d0d3606dc756906901521bf436787390b760c0c85950b5a10e398406582491abd42ce1ce838aa10f05b47078e2f03b608bc040809b0d421a6c15c8283055a09b401290971bde01ec85980d1210d42ce156822f01020b242329069017e06dc75650878522017434d80a920e61bf41ca86cf07161ce4181821a82db08bc04d869b04ee09f47228e6100fa0a3c0b68197036e06cc7568dcf20d2)) (q (ReplayFast.packedGroup 6 0x65c02c83050612460437a8ddb1c9203ac8a091310e0e06443f584a51aea1b8c0319093006637ea37ac197060a0c240aa80cb053a422a184c30522c637440aa80cb032e02e402c8dd31c3203ac8a086f522621c2c6b6818f0fb636443b88d891be2384414c834d06fd0c160959163037215546e88155019602e402c8d991ba6386418483050dea35b487a818f1b2236246f8907122c6374c70c8e11069a0a646c8807b032e0164350869d0d3638541d2828305fe2afc17a875b0f021fec34d8bb520e643b435a4df180b2455413b8e151be20a4c01982bf00c243bc3a550f58dea35b48b18dd31ba205540658197017201640e78e1d0e560dec1a687cb1c221d348aa82bf1c291bd68b18dd300f637440aa80cb032e06440e7872b0f961bd487a507180f6065c05d80b922aa424c7088df105320d340ee82550c2e1d0471787ed21da453a70ec0eb00f645dc0bc4d99a2c60c1c6ed807b155a032c0958197015a02cc02c84a51b3239a48c1802d005e00cc01a8d751bf6399404b909308a6456c733829108ce41ca6e8c155019604ac8b18197015a02cc02c869b072a3744181838b1c3a0c1c6ed807b094a2ab46cc8e69230600b40178033006a35d46fd8e65012e424c229915b1cce0a44233907100d1460e8b18ddb01d604ac0dc81550196065c02c869f0d321a7403186e30fd61c1c09a84e70b3e15e26ccc4a522c6376c075807b025606e40aa80cb032e02ec05980590d32460c03186e30fd61b143838015026a0e9c273844d0af2399c2c28d98a30702b4059802d005e00d46ba91851cc936668b18ddb00f6032c0cb805900c61b8c37387eb0fb61b14394801503a20ea46cc8e64955b02e4059869b03b2078455644a58816460c73484a51cca461e20a8e6ca307106c73644a5a2c6376c075807b02aa032c0cb80bb015a01648c181350e0e1fac37787251b3207442c284a508aa43d46ba4d99815a02cc0c781911b3235d4025918588aa025a8c1c0bb09ce45f61d78400a2f3016403451778d321c5c38a87db0fda1c2c393813522a7074427385850af138761ca869b1ba20c0c1c58e1906e20dd48b18dd3015a02cc34f869d0d3627940c78191038a36446b68be50096025c713859f08aa126c70e8415177d37460aa80cb22c6065c02c821f1ba601ec8a087070e1a1fac3e586e30dfe374405491531be245d60198060a2a7032c05680b300b20184016802f1ada424c04a8e1504ee4402866c02f22f9374687f8e29036e38641cb91531c29087e0aa80cb22c6065c8c091751bae087c6e8914922ee375210fc1550196458c0cb80bb017201640ed908b219a0a7c3dd8def0e7a087a8bac197230245d40aa80cb00b2450438387eb0dc645e46b9802f00c146060aa80cb0522422a8bcc05902aa065c8a0870d0f961cec38387eb0dc6032c05d80b922f2422c030829f000a00cc8bd821f843e45fe2e2861aa2fb0644045517b9c8a4524707517982aa065c0659177852e422a8bac05902aa065c8ba91410e0e1fac371870d0f961cec0aa80cb032e02ec05c8059211601841488297053e001401990a3043e45542e2861b1c8945d60aa80cb22c6065c05c908b05220a5c6eb91551ba945ce14c828f1c9145c605d80b908de3ab48b7c5dd0c3545b602c8035082e018a87fc69921fd45ae1508e44a2d340a473350bfa17e37ca845c059219a1eec39e821b001e001484550cd80b21bac38790cca2cf11c483450b7a16e08828b2c6990d362e1c1b98b3c8ee71f2c3b9516382d605b28b0d1551ac9457e34c846d2052370a8aec46d0151456e72483071b7545668638716a13f0054054909f0d91428e34d8df71c6602148515157a2ae37ba8a4c1e92291455e1a68e448f0f1f6c3c350fb81da43ea8aac0810d3609cc134515388ca43b471791518552185a83cd0790151453e37d80a8a29b38cc1a68e48a297021489351498d360214137826aa28f43c40e74d559b9235528a2c0590186022c0319143a1de1bca8a0c0eb026544fe1a68254a27b0a9c1c7513b80fa095289cc373073144de151826ca24f1a6c893513588aa3a5a899c7f50ecf1fbc3b3513180b2032c0cd81cf026644be8638728a127020406c827d2125449e0f782ab04d94496884890f160e04244dc5109a212041c0858a18a21325bc08788f0a1671f2c37f4dc982ae05846984d559b9205546aa50758966147483146dd8dba1e823f0c69b21651ebe333868a8f531fbc3d7479d8fc61f823b2c701015118363d487c30ff1089e3f7879c831b0b4c17a416d8d321a6c3b29109224e18340c682271c9236fc02d819b20ea02e405d81b11cde449471a826d02da00a40f48e19089a37ec1488e6700fe11b485f8d470c2e093c73b912d8c4a39ca892d1250c2e39da892c471224941d68939074a24b0a3c03e80d101521bec31287ed1ce61d0411e825703c23862853c625047a39ca556c26d1c69089e0c686a10d3a429c89591270d42194c3238325044e05b4118832b05062ab2853d1270d42194c3238395155a401c192822702da429a803c3950d36401a306d1090d36376c306912d072a401e8949125200d44b634e86a10eca44246ed860d22570e94868c69b2259183630680b90eca375c8848ddb0526194c3238303044e374c192832b21a20abc6f7839718861acc3658de8955b1a6c5318aad06e6) (ReplayFast.packedGroup 6 0x426e89a821f2296457c8b19097037245a404d829b22ca36340cb86990a5a40a46e18155213544d60b99163043e452c6c69165032e01648af9097037245a404d829b226a02a28b4c21f017602e48b75097843e425c8b2c0bb01721a6430b916722e237c284bc21f2296457c0d9916105320d348b19096a0cf1a6483351618d3239bc814852d1ccd457e87b852d1c7d454e71a829b1ced37be6f7815522a643d2858c155039e42c48a051578d660e0a89ac6fb0fda1d048b1821f2296363412c512b81521be43f586e300c9387670e81789b2b063c6ca50ff869a05fc70ec00f04a936c66db8e1d1b6143d602c8155026938760ee82549bab458c10f914b1baa065c02c8e1ca1c3087c8a591631baa065c02c8d6f0322437c71f8e1d836a36dc0aa91411c3a0dc40e750df8d321acc2968a2ea19b0a648b550a782aa387283dd0ef0f2d375e10f80bb017241ec6eb8e4922de00226ebd07b017602e46eb90c30c2e39826ebc21f229641ec719829922c6375c1a690979b1a065c02c9096a1470a641a6801304b5425e05486fb0fda1d0412c507b843e02ec05c8617001241ec1cb90a71ced41ee10f80bb0172185c004869d0d420e948a58de522c61a6c84b907b22ae2ec283dd163043e452c6c6819700b241ea84bd163043e452c6c6819700b239dc83dd07320e31824621506982aa44c273fc155228137be73781b51b7d37a637c80a894c30e5c1a68a609bcb45cc1498e34843f02ec05c8617043d35ae1a68bd68def1a642369168843f087c0d986f7155b2ab414f82a11c312ab6717829d1ced1bde065821f03661bdc8b18197017202cc02c869b155a38bc6f78e771d5a41a403d80a90df21fac3718d6b1c8a09b40f48e0f061205847534d6ba2c637bc03d819700b241a405486fb0fda1d047264aad8196087c0d986f722c61a645568e291cde37a46b58e3f069a3794704c46f1be340a47464de59ad638fc0f091631bd201ec0cb80591bb702a46e9c6fb0fda1d0412d4d6ba2c637a403d8197017602e405980590d321a6c136802903b207a42268e091d1a00cc23790010152171437c87eb0fc12ab6065821f03661a8434c869d1ad60e946f88dd31cfe2ab470c8e1f1c2a1acc6f24aad9bb61a7435081b3074a02e405986990d3607640ed8aad04da428c3598e391bcb0e5c2968c289bb711c40cb805900f602a437f87cb0f721bf43ed87390d3a1a840d983a52002086c1818ddb0b8a11c40cb80bb017202cc34d8e671c6a14b413680290812139c303856c9bb71acc6f283971bb61bd26f2c07b08e21a646148de51bb714b47274dd38d3a1a8410f81b3074a11c48b18197017202cc34d8dd31bb6375c6ea86b3072e09b444b81d91bc937c634e86a1043e06cc6b583a508e2458c0cb807d1be2374c6ed8dd703c20e5c6f24d6b9ad605b23f0c6e30fc135ae23880cb032e016403d80a91be239fc37f87cb0f721be43f586e30dde087c0d980b920e21acc6b5852d1c7245548668d78a0e301ec05c8e3522aa43346ba4d6b8196065c2b485891c7a02e434c9155229228bc0e08191061235aa73fc0bb017202cc34c869b08721134014826d21ed37c623880cb032e016403d80a90df61fb43a0821f036601ec6d78e19155a095a6d7c69b0d660d345f8421f8dee087c8b18197017202cc02c869b1b5e36d46e5807b1cfe457c6f88db704da00a46e88dcf053e41c480080cd018645846dd50718176191c32885c509fa1022800d07b043937c610f8db5052e1bdc6e5915f1cfe458c6d7807b032e016406590f88def087c0da81b71b7e194c3238325200e087c0da8db51cfe458c6d7807b036e36fc14e80cb0ca6191c1928197017602e402c86990dee08742e290010c3636ec6e790291b8611bc05486f90df61fac3f686ef0e8237c489f8db6a00336fc350869d057244aa73fc0b901661a6c0ec81e104da36da37bc21f036a06dc6df86530c8e0c94350869d225606d410f91631b5e01ec6da81b71b7e0a7439e87bb0e721f6c3a186f71be236dc726c1e1227d37c68b181b51b5e01ec06580b922aa43346b24de5853e016406680a90dfa1f6c39c90e10439374605d80b90c2d366630280a28fc3100c20580648faf1fbc3eb863a8e9f0c9480346f58d321a6c8b2837106ea2f72182c6990d362d3c614837d1751087e182874f0dea1d3c6e88305043e06dc71490ff212e40048b18dd302aa032c0cb80bb017201648a091310e1a06443e58d6d0dfe45540548e110536185c717474f860a02ec05c86170145087e0aa80cb00b2087c6cc874f0e521cac3ed87cb0dce1c2c39c874d00c205540cb8059000604d42738155019602ec05c805900d2102c3f090a3052e1b3c6c8c5c5080d1f860658d888e9f087c0db81550196065c02c81d70e9e1c1c3f586e30e8e0184016802f006a362472c858b015a02cc6b98e4d230a394a3a7c197019605540e781d71b32087c0db9163015a02cc02c8de500f603ac0c88d91026a1d2c3a787e10fb61eec72c8d831c121b9c3808291009a025c0308069015200d424491351cfd37966f485891bc9366610f81550196458c0cb805906121b8c37387eb0fb61c1c394874b03ae36446c48dd69b2306dc0cb80eb026a1f8472c8d8985220afa3f0c6990aae157c86f8984843f087c37ac3030fc10c2602c9174860b37440aa80cb22c6))) (q (q (ReplayFast.packedGroup 6 0xc9472b9007057d395e02c915b1cae36ec0ac81389a0f05c434f86990d3a12042bf8d070b3d4596042861b02e2455615191538d3e1a6434e84810afe02fc070859ea27f0a8403d81a302e21a6470886cb090244fc6db514188ee160a834c61b21c20dbc0b886530c8e1a6c7228085224e38bc36583251b9e401c0758307168a05cc834513f8b0603ac18384e721d144d637e87db0e721be43f586e31c8a02148938e2f06de2ab40b880590d3645ec15181db061209b410d8151004a0c0c18381471b9d438624290e122430acc30b50e182e212140d190e121c61b2c10f8e111c7a36dc0ac9105860e422a871c293053a3852870c48522a142be075830721d1186e34c90290196186a6f7c475017d36c615191548c3736c47468def1cde186c0518e4d82e242ba6f7c61b1b623ab4237807b00b2068c15080a90df61fb43a08e4d229637bc71f4e4d8c3636c4756846f00f6068c02c82a101521bec3f687411c5243847268e3ea1c336c430d8ead08de01ec0d18059054202a487086211cb1438637c87eb0dde36c403d82a322aa375c6c1506b810e11cc07080be9b631a648148db09cef026c73b4dd7805e023a6d8c52d1b6243842968dd71c72186c835509b8b0a15aa6ebc61b1b6214b41518e4f0c423a426d8c61b0a5a3a446eb8e390536459c0d2807b00b236c406580a89b63186c2968e911bae38e414d81a502e2016434d86fd0fb61c2c39c906b1cce0e4c181909b1b62387a6ebc61b0a5a3a448b381a500f6438c6eb87e0a1c703340618e4f22aa35e2870d1131ccd36c61918e7f1b614336743869f0d3a1a6c2cd858b17c937fe03d913e8fc3016434d8085224e09b470f802903b207a414f8dff015200cc37c90010fd617143f0509b80b216ea835cdaf1d21375e05b861b0a5a3a448b381a500f605c402c869b224e09b470f802503b207a414f8dff015200cc37c86fd0fd61f6c371873900c2086c0a88303028e0e4c6d883071ccd186e34c90292136186c03d80591bae11e4866828d05660abc714906b1c7d43368868dd7a1363a3403d80591d2e033c2339105017a0a3415982b5055e38a47378e3f03c2068c6eb509ba20a14b430d807b0d3240a415782b3051a02f402c8e391c3e41ae0f091209baf44748004d078d421a6c042826904da02fc0f4909a8c3705d40b981771bae341c83582b50c3639ba835cdcb02e21a6c30d906b1cdd341e68390cd056a4582866d0e11a0e14b46eb817702e605c434d8db11cce0ad4835c393071e0c0c1ca90689baf05d4866861b20d639ba30dc07b0d360d3471f8085224e0abc6eb826d1c523a340ec829d0c36443474b461b80b2033c23390010b8a120c30d50cd9a0e458415a852d219a438623f8616a19b399c835c2b520d5429e15a86169a0f14b40ba807b0d360d348af8085224e0abc13681d91bae4434683509b81b60a2a6ebc69b010a0abc13680290d3211fc2264d0780b23a1c70f8483019e11a414e861b094b1714800422f88f2087e1578616837338fc6b78e3b0a5a08bc71c4171819605c40b6417d8d66341a0b8cdd102fa06dc0b886990d3606e410f902920da445210fc1b9017202ec10f817d036e1b340da817122c6452c6c6819700b21a6405486f90df61fac3f686e30e2a1d043c690291bae03ac0bf834d1cce12940aa8441000e018a6ebcdbf1b86365685184408373374405c80bb043e05f40db86cd036a452c85f909a82fb087c0be80b901761b345458dd682fb374410f8dd722ca05c48b1914b1b1a065c02c80a915161bfc3e587b90df61fb43c687151b1a065c34c81b91b2a05f40bd8011214e0d3481484411ccd429e37f87cb0f7238d471f8e450d6615a42c48e3c9b2b065c34c8d952127424c84bd029087e399a849c6990d3641b61a68bda9b2b1a6471a8d951c7e391435985690382058c4c247038e0602a270ec0a90df61fb43a08def869a09626d8cdcb0a5a370a12acead0a5a419a0b8c21f032e02ec05c8699212e06dc0da81710d9a09546d6902922de44541a68db11bab373c2378dc29b6301648534dada29645bc85f46cd8d9a0a6414d916f1ced1b368a58e3522de433212ac171212e458c10f914b1b1a065c02c80a90df61fb438a874104aa387484b817104aa1bf43ed870b0df21fac39281b70aaa065c34c8177069a37ba12ac6fd0fb61c2c37c87eb0e4a06dc10f914b1baa38d20b8d097036a36c46e8821f229642fc053817102e6375c8b18d8d032e02ec0568059032236b423790e31b8635e40aa90931bfe00cc0ee82550e861f6c36686e70e16005403190f5074e102c27384009b5b0644053817102e61a6c833906d1b0e119c13e8e9d178a09647078dad0e861f6c36650bfa1ee11bc7224db1a12e06dc10f914b22d236c4858d0cd22a536c684b81b7036a45a48b1821f229636340cb805901521be437d86fd0fd61fb43ed86e30e4a1d04385909b02e205cc0da81b71bae458c10f914b1b1a065c02c8699032236c40aa90f52282139c18185790b0a075c0aa9163043e452c6c6805904b6401c00284a500c536c66b290931b61426e8b1821f229636340cb805901521bf43ed870b0df21fac3928dd71c6a43dc6db8e4521c2424c85f5097a2c6087c8a58d8d032e016434d915f22ca425c0dc916901360a6c05486f90dfa1fac3ed87250e1644d484d90b11b95) (ReplayFast.packedGroup 6 0x69473748c181c2230405f44a59c9a12926e4c58b19ed35f685b80a88fc30a5c2dd44a58d321f84252846522a24402252c4a50fc239a403d817100b21a646be8e6f08ee463a6bec4a50fc239a40708e19001201ec0b88059034a35f48a88aad01521bec3f687411b3e02fc1518e3503c2095a6cfc699118135f625287e1170711d473447e1801205c434c86530c8e068c3f084651afa15fc8a8858520521b2c1928dd50dea367c87683071705367e02f91771d4e1c1c6e487eb233535f634c8d7d22ce38247564d7d88ca45423f0c7e10902068c03d805902e200248a88aad01521be43f587250d3215fc2c2805f0ca6191c36583251aaa1bd40eb47e1834601ec02c84a51b3e454455680a90dfe1f2c3dc86fb0fda1e3437c87eb0dc6002434c869b1c0641b434c9029034601ec0b891951afa43dc15187e0a32b3a5c71f913581c245926bec1a3001205c434c86b3118a15a42c28d7d017e0a8c71d9135081612aa89ac00900f636626bec0e11afa437e0c890de9c07068c03d805901521bec3f6878d0e82002489a8d9520cd367e0d184a5001201ec02c86990d3602dc05e8483155a02a437c87eb0dde1b8c39684751d2e3a743598bdd069a38ec6be914904da00bc701801b004a076418481fd011605441778107023e367a8c7c58322a2139c556918ea2171fb43c644a5894a121c0b8869f0d321a7488591918b3e15fa8b2c085054602fa885c481094936668b2843a894b002403d80590d32442c88a8d991cde38640d290291cce454455680a90df21bec3f587ed0dc61e3421d83a70026459420584a4a22b1a6423484671be136660d1910b001201ec02c9151155a02a437f87cb0f7236647148e2f21571acc2c585689b331a64814807b0346016405486fb0fda1e34004869b1b32106c8559115069a2f748c88ea6a22b1bec3f6878d001201ec88a9134a157102c03d81a300b20e9c00984a5894a100a6ccc69920521bec3f6878d001201ec34d8d9921560d345ee861b232311048c850ab8d3240a437f87cb0f721bec3f6878d0346002403d913521561acc2b485871c7a0a8c21d87e0a327016405486f90fd61b8c03280052001442e004807b00b21a64232910b1cde069481484831cce2ab405486f90df61fac3f686ef0e821e3421d80070026464c12b8e34a32736c40478d74a2171194004807b00b21a6434d81a309062ab405486fb0fda1e3481490a3221644541a6844117ba46463598e8ca22b121c34f869921561acc21d8c9121ee36c422f510b80b20024241846500f6068c55680a921461bfc3e587b92322445420d840b0dfa1f6c39c83a70026442c27384050b8a0872885c1a308ca15b475050a38df61fb43a0807b226a428c88551918d3238a40be8e2ea22b1a6481486fb0fda1e340048d99221605f4232800900f642aa885c6fb0fda1e34232800900f610ec83350ab88823a322b6c6b30ad9366637c87eb0dc645926b5ce111b6235b230dc4870d3a1a7c2cd80090d321a6c756913504b7162c6b540098196002212cc477017d002630d825b1b320964158910b001109666cc825b229642ac12c86991c9240a48908de5222a46426ccc25b151642ac12d82a50c2e05c434c861b0afe112c12c91152329096e12d9193233236628cdc72503ad46667269192a32f06443ff519384b6181412c869923264406814911484b742ac12c8e77214e186c12c90ab0d3205c42c1857f22a21614273807b00be38647248e6d0d96087c8808dc9033236fc71a80eb03c243d4383870d0fd61f2c392874503a205cc12d51958d9a46428c9caad2323186c34c81712156160c273825900f601648c7c6cb1b7e39b407581a102b2431605490c50269463634c844d810e11328c5c793092542ae12c861b090a11dc8c58e69014605c405e869b04b2186c23b918b215639a28c5c2590c36121430f8e76a3131a7c044845f0d362f1212cc0cb04b146161838b44a3070a9405f4d7d9afa36c471d42598d3240a412c515588d6341e89090668e2f1044249444b810e1a6422683b108960a9483580bf01b2403212ccd07069a068c30d807b02e2016434c915508ca160c2bf84e70b0a09643658dc31d1603ac0ac81350e0e1c2c3f587db0e4a1c5c0bc918303ae06441cb8d791c9e02041529152a307370c14c91051c3d096630d8d0722aa11941a68299034601ec2379183224245dc38687cb0e8a09628c1c69b02e211941b786530c8e460c8a88dcf1c5e1b2c18383251689460e1b781710d42194c323869d0d361b2c1929007074a2ec28bdc397176101a603490f103ad45de34c81710902160c27380591b9e03ac09a81591d4d45d61528616a2e345a4308516ba1b237128b4c0590949373e3658dcea15f068c03d90aea2cb01640038064a2ab341c14c807b0346016470e513f8e820d3414c807b04b141a623b84851d39341e34c90290346186c0b890e120d2341c23790bf0d9602148938dd521da0c1c8c091551c9d341e83482a10346186c03d817100b21a6405486fd0fb61c2c683914b0d9612046db858301d6139c09a81591c79341e834861b227e459430d81a3054201ec02c80a90dfa1f6c3858d071c4f05c402c86990d9612046da858301d6139c09a81591c4d341e150805901521bf43ed870b0df21fac3a3836f02e21a6432986471a0e02f42c184e70d96)) (q (ReplayFast.packedGroup 6 0x5c47148747167a0c141838dcb068224b40a380ed1d42057c6d24747869a1a6c004869906561c061cb8ba88deb112c1a6869b00121a645ee80070ac22f5c2aa869f0d3a1662008c44b000e1194008800902e21a6432986470d3639a4890834d1c4640a4743846d22d64364183832516790c1637a83048897001c04d800902e21a8434c86530c8e1a742259167094a1c0423790bf010a449c38a83a520521b2c1928e670e330e5c18247158d3237c2380c6a10d321a7473b83a51d4e0e5c0b08305066224f2252d0c31cc1112e003816f1c6a43dc23690e11c7d05be232821e800f026c00380a3000e0ad4008816f221a186c711416f82de112c1478171000e1a6c15a83930606004403d80590b761cf43dd8701015206945458616889705bc0088007056a443c0b8869b07260c0c1c7839500b238ec042912704da388c0ec8291204d001e0b7809b001201ec02c86990332001c8a58de501521bec3f6878d2126112c008819900f601640b7809b000e452c6f280a90dfe1f2c3dc86fd0fb61c2c0048e451c6a38ec8ba84a50e321b3621485d5080d1296722800909ce38f42b69096889700440cc807b00b205bc04d80072296379405486fb0fda1d0438a84a50d9a112c73446cd801201ec87f44a5a29638ec225c479224110ee7fd8e64800f00440cc807b00b210ec55680a90df21fac37180090d32001c7348e192052399c2258ffb1cca00d48c38064889702a437d87ed0f1a171486a9000800f066403d805908762ab405486fd0fb61c2c00480071c5e389c7018e28800f00440cc807b00b210ec556816f00121a64252844b0b8a434c03d805901521be43f586e320ce001c7fd80651d0a105475344a58d323a74869844b81521be43f587471afa0c0c37a82be8877066404d807b090610ec8b9844b0d9a3862225c07b00b202a437d87ed0e821c5400490fe8877120c21d821f1c6910ee0cc848302de0a4c10f90f71c2201ec02c80a90df61fb43c684830012184486a916882df026c0b780a302de004404d910f1ca505be008809b1ca6002403d80591c92068c1918e61054202a437d86fd0fda1f6c3a0878d0e1605bc21d914b1b2a38ca21dc4751c9239840d180091c2a341c7018e588647004404d8e5308f2002434c869b043e0c8a008c01108ca11ac233906722aa429c235846720ce4454232800902e21a6432986470d36185c15790f720521b2c7338e1f064a370c0bec34d060e2cf20b7c6992169004604d8011014605f4313801102de452c858807b00b200240be84a5034602a437d87ed0f1a1d04225416f918205c434c816f02fa189c0088aad00f6016405486f90fd61b8c833800700ca106c753400780f6016405486fb0fda1e340048007087523060be80111182452c85884a5034601ec02c80a90df61fb43c68741229600440048481212e380c22548c189023754008817d155a129400880bd016e1a6c460826d03b236643138e2e9b3301ec02c80a90dfa1f6c39c800920e6086c18186f4918301ec02c80a90df61fb43c6874100220024313844ba0ce3654722417d81360044004807b00b21a647248e610896068c81482a1010a449c72780a91c2a1bf43ed870b02fa341c4608e589a0f05c434c858309f2139c72b48c1834601ec02c82a101521bfc3e587b90df61fb43c686f90fd61b8c00486b30ad2123c6cc417d8136002434c848102fa3962008d1070022186e2419120802305c434c8483002205be0d181a102dd0046460848300f6004470c821f05221b3471a401180f60164460829301521bec3f6878d0e2a120c00486990c22186c1a6817f0022003c8b4843b21d5186e24186110c2e0abc30d85d1083a390a460c09b00f639240d18483043e44847198e1521c61b360f091708c3701ec708911d232512963138e7688971a6434d8323a29a2f6a04dc00902e21a64252914b054a026c23283231b5a185c8b3861b1cee11bc460844a8c37459c00481710d321a6c84b834d10ee454a225c6991d2e3a1c225857e8647119423584671a0d026e0cc861b094a0a948a5800900f605c402c86990d361b341c78393072a0c0c1918e090c2e026c73f829b01521bf43ed870b1182371273fc1711c7636dc070815501d602fc8988081032235ba704c07b00b242ac85b829b01521bf43ed870b08ea371602c8e7f1b891b3630d84a5054a452c004807b02e201648ba86170d9a02a437e87db0e16463c8518e0922ed463e73480e11b3e02fa704c6990d3638228bbc6991c8a38d471d86b301c2231405f5175890242ac85b8b83212e44be34c869b069a1acc5ee50b7890611d474e50ab88ea38ea704c34d17ba21dc35980bf01c23a72545c48508f23a5a30dc1990c3505be6ea816f1b7d186e30d8a8b0949186e70484a5054a002403d817100b21b3405486fd0fb61c2c30d90a31cde367c8a950a3a29600240b886990d36425c2c1906d1c7b139c02c84f91b6e38f407581590269425e34c869b20da38fa30dc07b00b2382425282a50d9a02a437d87ed0f1a002434c90a3212e1bfc3e587b90aaa0024855861aa14738248ba84a49c1312945458e089c9b44bc0eb4e099c1212046ea4e09894a452c24190b1001201ec02c869901521bec3f6878d212e12948a58483216201ec02c80a900121a6434d90a31c0641b42408e3e9c071a640be4dd58346) (q (ReplayFast.packedGroup 6 0x1a841d290e30346001c34c8d431c2a1294730805d02fa396413484810b06139c13586cb1b76456c075908f027509ae042869b03b2076c13582771bed0c1602e821c84d31a646b980c504b602f42c184e7215e1b2c6dd425b810a1a8434d90a504d105f687181a300f61a6432986470a5a1acc1828c29064a05944c281cb038e15a405490b30f7105c634e86a101920e940b782b702e205f40dc825b0102035c24080be84b71a7435080c9074a1b3a0dcc0070d361c0469f417d819205bc34e86a1074a05f40dc90e30896096c71441718ca6191c34d914d1cc22fc45d886b3200e1bd472c416f82e2032487181a300f6166c70f8e4f00ba0e5c068816f20e5166e0648171055e43f43508085055e1a6c134826d03d20a2c87181a300f6001c0b7859b090a02fc06b87471a85166e34e86a1074a438c0d1807b0b361d1c06b80088e8f001c69e80d100ba0e5c839459b800e1a7c34c869d0d36350c72c80d70a5a02fc23c859b1ca6162c6108bd706e633ea0b8cdd102e105f634e86a101920e940dc817c82e303240b887159c720d3472786a10d3a1a6c1d2917a8e030d348bd4171819205c40dc869d0d420e94380834d0ca6191c34d8bb10d961d3a380c69d0d420e9434d8e33072e2ec432986470dea44a2367c6a10d360a1c38a8e331ade06441cb89f28c7f1bfc05441b98d3a1a8406483a50d361b3c38081b9069a45ec021863f0d32194c32786470d3639642968305064a05947fb82450b822f620dcc0430112037c34e86a1074a121c32986471c6606e438c832502ca4202380c6a10d360a1c380834d14c21a6434d8d731cb2064429689da8e031a647198d6f1c7e06441cb852d13d91b3e00386990d3634fc6a18fff069a1c020b8c6cf1c220d340648e150d421a7c34c869d0d360e941cb8ba90a5a05c47144715869a298a367c0c921c61a8434f86990d3a0e940b8844b80ba068c03d817d069a07846e9844b1ca63a5c068915c8897119c06980a882fb1a7434f859b0d3238cc71f8e3b072e14b42c58c2082e312148c840c982da112c064800704923532064c71502e202e405986530c9e191c34d8747064a05f46d8826d005203243c680071a7a34c443b8d2a81931a6c0b880b9016605f41368029004a006c34f8db12292094c32986470e8e0c9438a807b032e02ec31f864f0d3a1944064845f049a17842de8403084e1a5c26e887d173223043678307231235aa460c37d148e35a40b3812090fb326c758417d8e8e194c3238325049205f243bc307032227323c6c24d0bc23fe23a3c71502e202e4059869b036a1d1c3c6842b10fa006c021826d10ed21f605d80ad0c9e191c03a813f049a178420348778d321a6c43b834d10fa425c89788c090fb1a6c2968d830322278243bce451ade437c71f478d800e357c7ff8d57225e34fc6d88779a1be34aa3a3c171036a1c54124874684b714b4897825a8e8f1a7434f859b000e1a646af8fff1aae3544359858b19f51c566e881708e1b01741838d7c8d9f1a6c6b2819113ad112e003844a82fb001c69f834d02f905c63bc86cf02e2021415180070e1a351c73b80dd017e09343c68b828e1b01ec3678171010a0a8c6d8914903461c1c124800701923532383c0e11bdd03260038d5f08de34f402e80c88def038412c46cf82e2120c15186168193001c69e8d511a7234ac14e80390192095683c808e82e305c40b681a3034237543658dbe82e3001c12a816d02e2112c3298647064a0d34124817c889709246a34323937e0dd44e9417d800e1a6c69e91851a6105c60b8816d0ca6191c12a83250646001c34c8d3f1c6a38446db8e4500ba03ac183817d0902160c273813b0e1a1f2c39d82411be6076c10d417d8d3238fc8af86b3170d05c60b6817104aa1a7c34c869d0896120c8c8817105521a7c34c817d01ba02fc040845f0d9e458444f46cf8d360d34440417d8ca6191c19280070d321a6c69e8d311a8e3ffc0be444b8552194c3238325000e34fc71a8e111b6e0374183848310de02fa12ac6cf0dee05b43a386cb0e0e0374191869904aa45846cf80bf089628ac0c88d748df739bc34f86990d3a166c6e48e6884ab1b2c0b68d8d04aa1bec6d787148df70d3436580dd0d321a6c237887d17b62204296913f017e1fb437d80a9018a112c6c14255869a1b2c06e86990d36095443b80bf089623064ed81911b0d096e756869f0d3a096a161c2c3017d096e2cd825b1d391e363118e728e8f1bdc6c686cf0d9611d43a38e671d1a3a441a686b321991d1e34e869f0b36119419187471cde38a474b805d01a638723a3c6990a5a37248ba425b8d321a6c12d4707800e1a6434d8d47069a2f6c3658ffe8def120c8a846cf800e092469f444b81ba0b0483b432386460a6414b8e1886470c8c71a41cf872e073a21dc3070275001e003816c86470a74708417188f2454204dc2b52205001e06580068023092c2f04009890602fa003c09b0012028c004800708ca429a004c0090d321a6c225906d000e004434c91008023001c00882b308ca185a008c0110896001c05280a708ca05c402c805f0d320c8c37b8e191cde160c27c84e71b7e355407590f50e0e1c343f587cb0dc61cec03086cf006a171421d4323813600240b886a10ca6191c34e8323074a0c1437ac6cb06490c8e37a869b0d320024225834d0646) (ReplayFast.packedGroup 6 0x34e625b87629a6b03b40a7409b8366026a698c3030e2534ae0e8808d0de21c9a683c3b307d9326e24287d497e30ad48084bdba11a08825ccd07b09252e0e20d858d22f22cf687881d0955b12042004a8b85a60d3a531c55309bd298623a8400925b0bcc3a9877b073123062c681d0912b407c3684889815e02b41c7487d85021aba1cfc39f0d5d21de01483ea8fe7107c8bc47ef883645e23f6c4cb02251f0e0db87c28fd704d48ac817a8fc70ebc20447e189ce171420447dba1de01922bec4830af91f66331865d06911f5615a86188fa711d420447d1875e10941f647cd8e26423438547cb811a001412b47c986960e541c447c7875e0faa3e2c3af07d91ece03e81dd0f650ed601c81b983ba06e412b43b3876a0ecc32d47c3856a0e423e0c75d0ea11ef63a7858e8f77055438547b9a19e095a034c05900d11ece14790b884ab01e412a47ab80ba40023d3c05d1af91e8680b84fc845f01741174717819e1c5a2b6c4710ad91e6603c91448f231974809417d833605f23c6c19b21e91e2e0cd91808f0b01e46eb406580b20192030c05900c1019e02c806680c70164031417980f605e210dc05d0435023e03c808e84af01f412b417b80f605ea0bfc07b02fd10f603f843c84470174111422180ba088209dc05b027504d602d8134826f016c09b413980b604e2099c05b026510fe03f843e811b01e4046444180fe110221dc65d08751e063f187d88eff1f8c3e247798fc61e9a3b0c7e30ec11c763f7871c8eef1fac6f446c58fd61b123bac7eb0f151dc63c0877e8edb1e043b6475b8f021d6a391c7810e451d3e3e187c08e931f0c3d947478f861e82390c7c30e411d0e3e987c68c771fcc31d47418eee1ef239ec7770f311ce63dd87cc8e671eec3e447318f761cca397c7cb0f711cae3e587aa8e331f2c39546c98fda1b2238ac7ed0f091b563f6872e8c771f5431d40158daa0052368c6d100291b2636480148d8b1b1400a4569819601642b4471380ba1f82385c0eb00b64242366c4750d991c0633c90648dff021481c46fd810a40da37dc05120551be606f8ff0888f021c2234099810202622dec65f0b790c0633183008893021c224426d810a09b2132c08504c9099e042826686bb1a6c1ae46978cba1a5a26fc66109bd150634c85408a871a642a145458d32151229fc6990a7d025e0408096812b020404a45c38cbe170a2dfc65f0b7d170632f85c089cb198427244e18cc2138226ec66109b9138e33084e286c71a6c1b1435f8d360d7a1adc69b06b51bd60418fde830f020c0c34185810606120c5c0830315151e34c854682df02140b746e782c643ea367c3b72029001e0038d5e8d97001c69a45bb800e356a2cdc16103a115a68a3806080d3163420d8068894b1b9c3ed874b057d112e1b68282887719ec34b41b983721d0a135c29301a209aa1c1c7490e8109ae1cb82be84d315fc2c084bf0a89096e3dd8774845f0a740d1834d0b760e0c39c87db0ee108763bb879083ab1fac389408b80f2031c01c808a83731f6c39881fe82fb039c0a9813282df1a6c89b40a9a2c6001c054816f047634d20b8c31d028d05be0b780a9000e08ec6a3416f815205bc34e86a1074a08ec8a580070372350a0b7c235015302a40b640c980923fda054c16f0192399c05480071a8e093c73b912d1c9102a67248e190522001c6a380a9048a37ec0ed84850332017434c86170c2202e42e28e6d0b061b2c10e84e71b7e1cf407581570f761c3c09a40a9833201ec737846d02e208bc23c8e4901a2017414880a90dfa1f6c39c8e350522017488f41719cde14b437d416f82de032487186a10ca6191c34e83a502e205f470f8e4f00ba0e5c06881d51d1a06d4367417d82e21a7435080c9074a194c323817d036a0c9480390d082fb1a7435080c9074a05bc003826b1a8638542528e611cb201740be41718d3a1a8406483a502de438c0d1807b000e1a7c34c81711a9a387c7278e9100ba0e5c0688715010a0754746825b04d215fc2cf859b0e561f2c37f9071015109a6232844a84b715a46bc41d59d22068c03d86990d36459c35980a918522ed437c81730fd61c940ea85891d1505c634e86a101920e940b7817104d209ac21d825a8d9f0c94868443b810a438c0d1807b000e1a7c34c869d072e034421d8e2f1a7a43b4367857f0b3e166c39587cb0dfe02a402d86cb1b691b3e71784770fa110ee0688397034601ec21d846f08970174839443b80ba03441cb8085034601ec003869f0d321a746af844b0afe160c273859f0b361ca43ed870b1b9e03ac21d459b8b0a035c02181d702a2025c24d807488970174837906884b71554871869904b602f42c184e7072e034422585691ad9112e4f981911b0e11bc85790d71ac909ae34e86a101920e940b7869904d6112c1cb859b1c5e43b4714852d111205f22cdc0d700861a7435083a50b36068c03d80d100ba438c23780a90df21fac392869d0d420e940be83970d9e10ac03a815103ae16147f846cf8c4e3a5a2cdc0d100ba438c0d1807b1d5a459c29680a90e321bf418187db0e72091410d81db1c1d112e00386991abe3ffc6ab83970d6630a2135c69d0d420e9413583970b36112c02e88950d6638a22cdc397089611bc0be8d830ad306444f9444b8d323ab46c3852d032227b2135c0071abe1de46ab42698d3a))))) (q (q (q (ReplayFast.packedGroup 6 0xc9286ac223211a04ea3dec7bd0ff1434e1ba904921a30e64866c7710ff543263a982f49e5705540ad8f2a86ff06741bf50c585221eaa861c6550cb207e285fc36906b942e60ed829f06091f6e24987db0f2d010e02180d700e942de00e802300523f6c2705019a032100a85ac483080542ce296817ea16306ac1509156a15f0684075813aa1570a5c1114dc3834e04ea221c54d0886370a3f5c1a101d6063c0a987eaa14b0f9402885c0a14712642ca4b03a1461daa485c90b160623b40858a149607041c087896a9217242c4da81091605428e3a48530a13b1a6c1b286aea12719a4344508f896e4206341865aa0471b0481147d38fa610da7f7c68309f92266319863511313ca6333868890af169c42b43dd85c2045c18043cd879a0f740154d879b0e019242bc5f12065215605b80ab010e02048474849816e02cc04380830c9616042a348438936167a40bc81f06862154421885710820cdc41f834110060b643368817108e1474085887a902f202c4258337107e0d0440182d90106205c840810702e60bd4794875b02621fa44248fef20d2213243dc2f50eb61fa434648438102021442182c510f6082c142509185a2041c17a5081803e005c1a08337023d41a62a78e3490bb1f7c3a991169077145c40cc4b3099d202e04380830a9620ea402c81910ba2014087880a90bb0424083885c90331ffc40c810b10513c4e2588505099d236e259851702162266267887385ea21be3ad87a290d302040428286907712e42a2483981020214144481f90d2207a411c5550a61207e411881f003e02cc0a380b5071220e41a3883a90d70db478948239102208c434c0b3003e051c40f834510ab215442bc36b010202144354823913221cc1b98868903f220440f886f06fa236a40fc81f1046215c3568081010a21ac40b4857816602d41c9885690d70b141434857803e02cc4354823903e2204411885710d13c4e103828890af1ab4040808510820a1c14482b903f60e643bd8753222e081c42b4823903e1ab4440812b0102021416c866d1e26208c18787610efa0e6415c8287102d3c4e05980b50712007c435c1471073058c41c4831a0d23c4a40fc0b3003e053c83c8881016a420440f8831072621aa838c66d212121ae059801f029e41e4435907110730204834909c903f02cc8408881016a02040419093071220e440f886902e621cc1b98f12907320e444cc371113120e641c8173213b02040418f12a12f40f43fb50938166007c1a08146a1230c3c34686df0fd122661be8898a11f12ac22f5081803e02cc0b18146a0f7156c2985079810e020c83bc4bf0a8941c61be88c4a0df00bc03191430f091f0633682d905ea1f04187506d8f021fda789cf2f03263c4a834c18f03223c020fbd089026507d60fa81f70cb5419e2c080ad0951418e02e81db0d8935ae1d78d6aa07303ac7505037889211342a68e68a05701fc2368776a04f0a740d58e5ca02f161c2b55015835e0d640c250138cde1ada808c483080d401e23a84a684cb0a8c13781e904c9011e02380748fe31fc43ee50019fae09427ffcf0902b23bd27fcc41b08223d62092c05102493fde2ee822c9fe31af43574179834203ac0bc47ed807e1fb27efc085055a02fa758c0cd00c11c1620a84cb0e0a018a756c0e701d63bda753c2a707211c1638281129d43016c8624e9d834205e48ac81349d2f01540154e918b5a3a36340865a87070a3c15f838322753a2e14781dd04ad3a1e0d680f5029d3a16240840687e311ec1f84e7f8336432409c4e77835e0d6415683888dfb0d6437e4e73896213fc2674e6f8d7e1aba736c54f09b939a625f8540825303bc0c24123825200640914e6789ba399632a90329cc312e43b14e59855a0e4272bc4b909b9394e06d84a887e30edc20143e787ce00741f8409981b60262727c54b0972137a724c2dd204914de2b185369c8b12e4271435386e60d4a721c3d91c7f12dc2704e3d87b2139271dc2d11c730dd41874e35896e137a719c3df0b8138be3b48755031938a628190629c4f16a48194e238d06050427e4e1f87b240ca70ec5ab0055386603984369c2b0ab41c74e118b5616a40154e0f897214fa704c65f0d5d380e1b486ae9bf7043c0ca4df785a60d526f9c1e904cd37c63ce868c9bd312cc29a4de580fe11bc3bb4ddb8d5a116a6ebc54d0a893756027809686ff0a4c1cb837e9ba700d4066841700c9373e14983970eca096c1bf4daf818e36ba12ac03b04a9372e02180969b930aa46e2c4790c29370e2ba84bf0a7d16760d680f5030914ee29d86f48b2f167435285968ad30e5c0ce85689b7f05246ddc331029d36de0d38307026536d625f85490ade14fa6d8c3af09f22ab26d7c03b011d1f2e37890cf0f9536b62eb85db0cb536962d8865a9b3f42641a68d8d0e6d36661dd83b90cb5365603e8299069a376a6c6d0cf2275361e39a83049b0711d4201417d860e05f26bec4b709b935e62e28ff88f9b0c1c3e64d7583b60c2439a821a9ae71b946b7c6d503fd35b624084089ad710942014d6988d21dda6b2c1b3017d0e861d086ae9abf014407682ff1ab7058c08f4d57a17642720bec05d02fa1c3c83e87129aab030c01780609aa314a40bf4d4d8aa61aba6a3c34d034605e26a1c39105c6409269fc2a7036e1bda5f8c1b717e134f60e887190da1) (ReplayFast.packedGroup 6 0xbac1ad426383f2098c05f52a7a5564aa495352ab9956330c2868c4ea553140c28c8c5aa54f31ac2808ce2a54b32c42838c54a54716ac10185c0a54317ac576529f8bd62b9a94ec35d06be0214175529b8a46142428f894ca5334a64288852518b54a664a7850d12e94a5e2c4858d1f593eae7d5858b1f5d0bae17482eb005548e691c8460a52b036c2555293841e16fa948c3b108914a3e32f869b05d216ac32d528d8c6614d23dec55f0a121ef487145f38d0208ac2d385f30bc14a2e298816b06b94a263258696a1a3434435b52878b56169c80c52858bc6399a941c5e109061002940c55f0a121ad293fc3d910ad395e2a58e56a4fb0ec4801527b8bd631c293cc5090a3e3172938c69b24e148be2ad922ea4ef1a042d7865aa4eb158c2ad8ce2a4e740941ae82ad04cd49c6171908ea4df158c66f526d8b56080c2de4ca58cce19a4652526b8cfe196a934c6812309499e2a584b924cb015402884e2a4c712b4794492d86ea24b2930c10b099d497e02a83eca0ab0b443eb9054a4bb042c906525b8a2a2e2292cc1091225350e0c38d4306bd47b643984d48bd317a4286868d0fca1d0c2e54e1d8b8616f41f18e1c9ce747b4739525781ce459a891d1231fb9495616882f2a4a7140c28a8cdea4a31454927c10f2419493628a920d91324832828c10f20a2134a925cd0d09fe33a2908d211165d49261db847b0891491e10582829a87061c6a152458a06287a921c50319c1448e1689122a483154c227847309ba12ec25c844c9c071a6c701523f8162113291ec18d05ea0b445a0523b837e261a8f8c36b23e143c6878868ca0af415c3475239889a11cc2315237a46e319c2928986a46f147c2918950a46b02ec1c852338c661ae2918c1c511e148be2af8cd6a45b1da43338df09cdf0dac737522b81de047a914c51f0a1a3382913c36f0619489616882f6893b127405f50758cce41d27f8c65d1fe11306260802aa0eb042c83a52238ce60dd435b5221877e113290fc1f3151548760c690570f5d479e8f387f6a1271794849521b8bd61a2290cc3d710ad485e1e09032a08b181c2f29044a42b06b4909c0f5030d48461ba8ab8a41f1efc576520d8d1a471e3ef8753044e471a905d1230d1d48263158398a40f17f48ef51d9858a476287ac66f21e94816124828a987b181c61e52038c0e3332900c10f021623d28ffc5090a3e3132878d0f10fbd47f601582eb0986196a8fdc10f0216238a8fccd130ab63412714c4b11c5147de08490749cdf197473751f58fe21a328f9c5e10bea10028f8c2c5051538a60878e28a3df17cc2de4e298cd638a287fd0ff1fb947b63d1875b208547ae1f191e9842617028f3c79d0f5d404e3039012a3cb1d548214e7f80b639fa8f1c10b021e23aa8f0c20b0b81477e10585c2a3bb144c28a8c78a3b7082c2de51d984160a2a8ebc07302d147562ff85c2a3a707bc155826ca3a302bc056826d004a06128e7c0ef024d4736289851509fe317a8e5c50912c94726163828aa38b16348e251c7a0a2133a8e2c58b1d3d470e289851515dd470628a851712211f6e06787da9a5703146954b83819e2e0a6cac1a31b2901a6067806888ff11fc81b4d578196355a8a6c0c5229944de3379136a37f12fc711502780ba409a2cdc0cb0b35419e23b9066a02f11a480b51bd8072023a8aac05d22a942ce0d290b2a11f1984847500781c2401a74ec0eb1d3914de25a85369bff0a646ff51bb88de11022b6c1ab0ad91e660178798a2d306c48b45153806e454a424c67b10913fde1598ff6a3730dd4824478581861e126efc07b0d3201fc8148dde8a7706c429d51b7809a08528dac07b00fa37da8d9c07b00fe12bc25c8535117146c612f80bea35f17bc34b51ad82163c4a8d5c0ed0032009c1f690ed07d546a60aa90f6a34f4224031456982b600c42b451a585ba0d9c1ae461588fe0abc30a51a3890a46860db857ea1570784855519f80a2049a8cec5e51a31466e2a784dea333179c2f58d1aa32b31ec3038c7495d32ba4628810f13f531be63985e518dd46468468138a31f076c14e821a9b97035c6e55189897215028c3c1b10251461632d83b31fc716bc01546b58cce3f8c35a5181875e29828bdc5d12169355e0d081551aae1eea758c041081e0f1a309c0311d61184630880bd0c25173630386b70fee1d843bf830d0c6e17328bbd15902fd45d636a8736a2e714142858511198545c62a984e2899b12cc26646e18dc21ad28a6c037229945ae39b83048db31b6434751698a7a061a8b3c19b01a23a828b0c3031ced457e32f9022a2bb0d2c0c2515b8326063c78b47318e6207fa8abc1a721ed454e0c99152a2ab01f40f086c8a2a7031404651518d060c928a6c1931a55452e81991498caa138a8a3c553096e138a8a2c3070f150e8e371806087430e8c1d0513f83b6086a89bc6070b9544c63038375202544be335868ca25b033414887771d421b8c0018060a25319542e051278d82166288fc1e10f5544762e490b8a1330a5c84c5115872e0e32887c7f10f5d44360ab819b03ad441e3369101a1b6410a59ecb3d061143fe3ef90fd8ea6410a87dc5a70b7943de14e9104a1eb181c35a50f18ea60be2876c5531c6943ae0aa8f2ca1c7199c35a50e1860e0a7473f50df83b6431286cc37320b540e60d09038925b0b4449650d786de)) (q (ReplayFast.packedGroup 6 0x14c6ad53b9896e388a830c51520c14ede834854f276b014c26e53b3890a429a6b7cd6f0e6d4ec607780f30a8130fe14e822096ab30fc5d7837d16a94ebe157826ca75b11d420353ab8aa613929d4c18f0326359a9d3cf0903223cca9d2cf0d27471894787474d8e321d32761cec302c205547aa4ec39d86055c76a53a1804a047a9cfc02307d54e760758134a73714a40c3447388e6129a7a6c19d1e994e660f8933c8d97458c3655397884646026adc0ed1ab54e5607c814ea52311cc948538f80324e3a9c9c2d906a11b8630e86e0a72306c40c2438383ba0e0a8aac29722a91ece77f8ef90f663bf29c7c02707d54e36014802705da0eca726c19b1c9a04ca9c5c5c52713076c1825297889e129a460c0d311813eae94b8faaa70f169c2f785bca62703d4989538588f60edc2045383a70630cc4a381c113ed4e0e9c18a37037e26329c1c1cb038a23d28f7c3b1255945ae2d391ee8623016c02e8310a2ab45548b5538182c64dfe076814a829b06cc0a6537d80aa08529bdc6bd08754de631590d2a6ef08a405f537586ce0c021dfc6550a8215141df92aca0db41b435c53738aa6118a9b8c0552619394e2288e52a6df1af434b50978ce6425c82446d187520104368512b80b244aa9b6c5d51ad509660db8258a6d716240cf859aa6d303d48b4470580621c129b3c1a102694d9626583c4888f036c2398451012e007422351898a9646229b1c0cd00c94d863748062a1fb43f43fa535fa08e06329aec10f20854d6e1698350a6b3148c94944ed896213b29abc55309b94d562a586aea61f0b641b8830ca3b30dac8ec51bd82a64c3a063c0c72379401e2149006a30b15248c25353a05202a2870c05d21c11b5e02d86d69b9f06746e74b3d81962cf28d7c679235d4c3e0cd930ea6a3104401a8062a69f1cec3748061000a0c1281cc07b20714d362a7859e90e746b41698872a697041c0c65349808a01d29a3c5f70d2d4d16819926d07994d0e087818ca6830db435743e980a60fa2949c10710f53ca617382e50b4e0fd41e6929315391fc63f88f28a67f156c824533d9d963dbc7b390f71e9d4cee040808708c14ce604180870a894cde1f88d8308b54cd60a1930709f94cce1188324a6631a041159282a65f16a41e99032a65b08d4192532b8aaa1662994c37312294c9e0db838ea64b12e425e8fe6a4eb16ac10285bc99b749d466d8cf8973f2e7c62247cb8f96453a63fc52318fd24de5df8525126d46162b78e68a10b12dc8c24113a10a044a991c56f0b314c861e9931f8976138a98ec6350d714c6e041808520494c36043930ca63306dc1ae53158d324c5298bc37306a14c5654e9080957b0dc455e5081897e42022a1d2e3080109a61348542a62706b40a45311835a03d40a3530d876200aa958d2b1177214645e552b18a2a4ac2801d0030b520ec42e050eba61a43ac760530f81ce04d2986c15302b63b1a985c2ad04d946368c680a8a5ab02b496a452b8ece1f5c2958350a6130e5c7b553078902100a982cef11f423d843c58f909c7719cc71d4b9f97e60dc45cf5303a55a15128b3c0eb22cd445688a8fa2a4af01fc2379256a5e71a0454e865a96b34bcc5ac5301854a178259ac37316694a6e1d79018a5334a6c94c52b18a3e2eda896c0f90cb50b8616f82e100552a76172912c950b29c454e8513150947fe05d8402a25b0b9c015494f929e252c2918c4e929f147428a894e9fcb199c7f246e18cce1b825d9c05d22592d665d9837d16b1336e2af8cdaa387470c8ff92b119854bfe1ee830105be00aa97ec3cd25f71a0c26182e70cb54be625a856320a52cee1b9837516752b9e5738c01182e144c6184ae795ce146428a8bfa968f488c5a386b6a5ef0dc449b52f58aae25f2979c375168f0dcc5a352f1984e156c61852ef81e203cc32d52ed85a60b4459f52eb90ba1eba973c3732025479e8f390e2a5c34b9c281851d12f1315662a92e10a36141462f52e9a5d2146428e8952a5d3314c292896e92cb14642928964a5cf32bc288896ea5cb4b9428c850318b94b96629850d195d4b8e33f85e098ab32c44b8850f18a94b864aa850112f54b7e32584dca5bb02bc0568390a5b70ebc20252d98aaa46e296bc37507314aee35e92baa0cb19e435e9064a5ab02c42c152d3893e125c05f52d1930e144466f52cf8a12148c4bb52cd8a1232b2965c655259312ec94152c78cfe196c7f1c5ad1fc54a2e1b7928aa58b0f3c27151858cfe46128fac66723e94b0e3d6904aa0ab19b482a52c18a3a140c4ba52afa55e1d4295fc2d102160bd295ec5f508754aee3008696893b125424e52b98c0210ea95bcd9908114ad627e84810afd21ce0858872a5670b4446d4fe59fca1a32958c52118a946962fd843aa0f703e40a544a9817612a26f8c55b0cce14546f887b10fee41ec82d816b06de4692957c7ad0a6139668128e5906b94ab623e84489077042c41d525d8a3a49723c1c6c50f060f1a830c66d20c21332256c4ad0d1945460a091509d1b197c2d38e8ca0f712cc83d52a7841e170a8e1d1c323fd4a9628a85190a3a253a8e1c5170a3631aa2e6c6730b992bbe168866d06192b9e9528c1095cb2b945778b210a262c22572cae72386147c5724ae795ce146458052a58a3e2fda8ffc98b12aa144c4b851cda54e47348ff92a4a5573f1c2c58fcea553) (q (ReplayFast.packedGroup 6 0x4194204484185c64c6a41fc0b501560b32401c8411096200c41f884725662132424c0b70166021c041884926de1a5c35282689093021c041864b1b0221226d8c5811b0315242a24d67816e02d430b4c4f832207425c1c5e326dd2cf6352843a86bf0214041836906bd0d9e042808306ce3922588c3f11b06117a574c55307be452471944c5804e13146eb93910a7d060e1b4818304c24aa20c1c02b03064a7206cc3e523d1025e14480d9012d29ae2d582051c65246635486a30b3d23fe8a1878480af104402b472b91fe246408788de8df31794591457b819e03347284527a30617820f1c1db03c60bca239c66d21b64952131c45101b611ca01fc03f011b197c3308663121501be31e86430aee051427e406d8d521a8c85180be807f0d0401f40579d0201549ef403f807e015c03693df007e01b4037805715d21aa43518263049e092411d824502ca3a0472d8e2b1c163734206829101a2076c8de8e990e121c3c86386f90de241f439485850b32031c182910d1b0a171404a808d1d09098e01f8ae904c6093c740426380ae197c330857a811b01bc31e86ab0c86093c12481651cb60a0c27e8397090239c40db8fde807f015c574865f0cc2098c04685270c261cac0a8826300ae00fc04685270c26019c37190ad0cbe19743308603047a091c125857b0b8a386c6fe85d1133a4e22309c415083639e2293c05704c602340a88ae90cbe197429384151d02180c2ea85d1048e092c2e28e1b1d0637f472590b90e6a184a293c05704c60234574865f0cc2149c395ce810af7132c628452782a2098c02b803f00ce1ba439586e50e2a1b8c8568475011a197c355865d0cc2180c2ea85d1048e092c2e28a6b1c36132c29385850af529ae4ce83050026076c9b28dfc933b0a7c1488e5e8fb7076c1f7c2910609023601f808d07dd1b2637286f122a50236330865f07ce115408086a902d2113c0a886a30c8611d48c08db127a6166429f84ab242603049d480610dca1ba43788719011a4dac6c043ef8cc2054408086a90d46197433193df009e05a42cf8db115ca1fb41f7841b1af63a540cf914c87df313c08789f884c7015c13183ef1a92132c69b865f0cba2ba46ac86030b8a00fc198823d049634ec6a0805d0522076c18287370de24f742068d4f0d92031c69446c988ea1aa435180db0956129c2288d4b00fe0ea436480e701d234bc69993d71d0d15ee53584ab0946024414543ef84c634dc02b865f0cba2ba46ac86030b8a198411e824b1a76350414881db060a1cdc37880c71a52013c3e8426395d2091c6ac403f95d2197c330802d006200fc6ac87d11a91015e0398151020205a4198805704c6091c1f7842915d217e43ed86a90d46167c212857b27d637f473e87ed033e2cf23edc6a90d46167c08081690cbe1984265857b13390fbe039805704c6092c12385f9066204040b493cf08161aa435586a3084a10a42cf857b1622116c9c2847b27a60fbc3ed8283012246c42ce457b8d52190c27c857b1d0e4e142a24b118d52190c924853f242a1f6e0c787ed1a6637846f3803108d21f6a1f7c6a90d46167c32f866107de267665f87ed8b12163474a43ef8d521a8c2cf8663021e2672131c07302020cc40b48ae90d52197c35186610c86098c0c78deb035a3a1c90983f709f20fcc2cc853f1ca610dc027845307dd098e0a8840b15d201cc6ac803100ce1ba438c810102d24fb427c82628b3711546ea426395d23564080833102d219847438b11141e37ac28a81990b35015e039840b02a22ba4131803100ce1b94378805722a6361202bc15108162ba403981010662098c01880670dca1bc402b86a902d2190c3f693a9035a3a1c90984f90a7d1fb6018865f0cc21fb42658a148fdb1fb4061808c8fdb10946bb42638d56197c6ac8d29048e092c0c9828b1341015e0398101066205a4205815115d200c403386e50dd21bc4841871900ae4ea46b380e90fda098c9b493e903322e0c74c53698bf213e49c242638062102c03386e5210603a43f686e90e324fb421293ee80af04049e781ad1d0e4da42ce80f507ee0fcc02b8d8503264fb202bc6410c8a109411e82470496015c21480e304c600aa9f7d36b1cf94fb69b58ea8a7d3108c9f44d67a2a6359a9f5cd59084a3522588c65d0cc62c429f4c4291d014f9e35486a327cb15cc2cc53e38d521a8c0db85989a37484c72c4b11962219743308cb1021e2892542c65d0cc22a12574cd1b15d14f8602487c4a7bf197c33087c495d34f4457485eb27b92ba632f86610cc6146457453dd8cbe198462853db8cbe19743308cc8a14715c485153d98cbe4f5428e85e5131d4f3650d810b1375346e9e683fb27b24f6c32e865f1a354f6e32f866327aa2c8c0878a38a7b317949e853d789f216629eac65f0cc233162f28cc4a7a704fc0b453d18cbe1974330866319922c9c0878a3ca79f1914355931b103d4f3632f93cd0cc62c340878a20a79b197c3308caca79714744bb53c98d521a8c250859e8a731a0419243bd877a14e422653c7a30e14fa9e2c26106c121de00d8876a78703341844a53820238d2525c55307be13724ceca4b133a071452953c184a201cc1a4531983624c6216ac2d505e94efe147863ea77b129418453558cc21a649aa50e38ab6438a6cac34d08de36545d881c712654eee25b8e3509ba) (ReplayFast.packedGroup 6 0xf2695a8efb03aa065c81b840b08464fb47819179006a1b9437587150e664f7c787936b05223bfc1e48dc8a6d74fb495a8efb00ba065c85e807b1dee06b40d7936aa7bf0a7c72943c987f617142118f031e12102c924849b243217b492983c8a06f0edc95a8efb235202ec05c8d631ac20fc436790210b8a3a0c7818035082e019437190ad21323bf48149037097e06040fa826c83ab02ec056809d23523c2c2368f0503aa102c20b92971e0507569ee8f0f013a075437193ed22f146a695a8efb032e06d40db8ef523523c029eec09d014e4ad477d819708e23c2c0da81b726d738bc78041d5a15a075485d80a7256a3bec9ee85c521320c141108efd03b2003c9ef8ef5060e3c040db936b1e154f7e0cb80bb017206b40da8ef71e1611b478283b704da3546226834b1aa14f7685d809d256a3bec0cb93dd1e024e9c78581b523523bd29eec1b3035e06dc77a8ead1e161e3423684e7270a3c129d3c09d014e4ad477d81970aaa11b478283b7270a38bc0d6847ea56b4f7c9f6823b274e4fd485d93ef032e06cc0d78ef51d5a4f7409a8f0f256a3fda9fac6e327be4fd4786823904663bfc9e18ef8a7eb4f4c066917927e7107c78453ef84624fba9f8cffb1e054fbe77c93d304763acc0198303019a018437190bb274e4f3e0d981af279e3bd2798cf311e1941ce78493ed1d66065c0ab8ef5035a08ec1248ef71df63bfc03d805d053a0e5c0689072a7db058478453eb847a3bea9efc23b1d654f7611a823d1dfe4f5e3128f0ca7a708d477f53a7846a4e9a9e7c7bb1ded4e9e77f8eb31e020e5c14980cb272308c49de8ef8a71308d497b536ba6921e329b4d039269313ac7845329865202fc15392f78c4a3bfa95ac5dd09ce00a4959c48308114aa60d9814ea54b0ea421e5291885a3c3292cc24b1dfd2f6e5ed8138a427189c7875201834e016c18390d51cba43a4879800f04454356005800d21a9431603e81e1218947ce78780af08d611c42378f071e163c141fd90290ade40228f4d1b103ad44b607b912ca3a3326c78751c3873a1f0a8d8c15102aa465e0a38ef48f930a3c9de87c92275456e27c8f0aa2b311ac7835153893236c63138f068b0736c42c1514d84623be28a4c481036e3f7c1ac91d0a287139c14f80df08ea36ec8a185c9213536ee39b873b219e1b5480f8139026a0c1c00180eb1d5a3c0412281af1fbe3be46dd8efca28742e488fc2451df1446e0078304a21b037405f50a382ca428a39ac7350441441614882971dfe44d477e50a3863a3bec759814102a20c0c04e84651e12358c6b08321062e0c6c78091051e0e106c8bc92b70dc61714851510582820544181809d08ca358c6b081651d660c7419083171df64adc6cc85c514c2108c2148f031e1a45b437190a3a15a30fa74bc3b31d2d426e1278f0ca10711ac787506f801e086a798c24d1dfd033e06780649e5718bc77f4ebf84923bfa137c0b1055a09bc1664ebb80fa447a74acefd1cee3bda1d1c2210f4e42b400083a29d07113c9484e7d88ee429a73cc53d2051394e2e48d87110d39260d581a31e1614f477b4e3d81c606745f88f009b0f00040068d869c5f3bd47ff91049bcf0e5c7804de18332067c77b8f0b1baf13e47434dd589ce13e478584ab08e21acc0d5909a9b7707740fe913b1acf38bc9ad4179a15e45640bc4c1f884a45ea4a7d1c3129e4a94292851f12d12f5647388eb0a2a23ca5cfc51d0a4632fa5bacb9718760dc45f54b5596aa2d4c1be8bac96ab0dd41b98b4096872d541ba83731685251e27984f703e1248e43c92f7128d21e643c8922967f2d645cf4b3596a20df45d5436186d20d8250bc51515b2145408789ee936f305c4fa810f15c1245e435897291a705147f747fda03e1b423e5c077053611bc3fe87ca8187030c83748b18096049a454d10b0879228e0298126910f0a7c8c94885809e4f7a1b0c361035e0d6a441c8ef142e042c4db4879a652245a435d20124b226f22bfc37306ea2cfa134c57f04d202fa429c0fb0309213606f934890970dd459a484996ea2f4c1b88c18908f2f545be8371183d21060c88d2a905712dc93543298652233a414cdbb02d10ca6429820b22d60ca42f288d2841b08348b5480f8962140c267480b810202144354809a2b64e9a402c55307be4cea401c3d91af91ffe2a78e3c86530ca446b42698d3202dc0598087010609a2194c0b70046007c00b80210bc60ca480c840908761a9440183470ffd200e69c84b709ba0f6445147ff8bc6008c19480b7081210ec34e88490d4e211c19e8333010a02044018287047e0a22194c347016e008c3ff84010cf2211c059801f0bc6201440584b70d2e4ad435293bb0652051a402c3330ffe0d0c423880f0166007c0a380ab016e12ac19e8017003e048405580750102020c402882910123c1c7988f2b232d202620e8883101206fc41248299d7618bc75f480f8686178c05580b7004602d4166823f0f22201e04080850d4e0a223ffc343067a0fec33c80b70046007c00b87ff0e021a943538d67068e047c26f865523e608d488d47ff868e21041fd88470ffe216c4438807110a21cc43a47ff90ca1ffc0e2880f10f222a443988b08fff1ffc415882910e62082420c5e3108202dc01186a70f21210605a80b30046005c041884107224a72423c0b70046178c46b937b0802)))) (q (q (ReplayFast.packedGroup 6 0x7c023817f0182034c05f870d88ea3c1a133c0f701ea11c42378f0b1e0a40b49c2417f9e1e03d477b81a306de177c77d805d01ee185c01282671dfa07841a6913b00f6185c0728745219e0b248a7817f08de14a48148f0484cf09b485f82668bbf0c7407c80f7004a358c6b0822d0bb317642ef865a84673c341198ef88ddb007c06f8dee8c2f185c3768f0f052a4f4a376c4830c2e0a348b74617851a3bec14f8f0f0c2e3bec14f84831e1d16fe14f8f0f008e11e4882458b8356378418d8f008a8f01642c3846901a61ddc3c98716891310a453043c988d611bc783906b1e090a8623582a11cb9090e205858d01a6090c78584690925090e1268243242509363178f0c8487102c2c680d3090e120c15c842d0ba235ac75980e31e0605849a886e90dda1c6439e8243010e38f45f88de703ad090e0698f0508ce124a120c483008e0aa48868329049a3c320eac2a9220506b6065816100c501ae84d806b076e3c141d78f03074e06b478384671e0e103c0698f090b1a124c3cb87871d623be41208f2a835b01ac00e80df00ea06b40b28ef4835b01ac1d78f03008e3c2420990b70902008c06f80bf051a007403a85e3077609141248341068e16fc77f8bfd18e631441cb8f010a0639f4787819b0476091477d8ef91b764472035c481008e4c1c0358efb0bba17547878f0d0652188c78380df26ed01ae98381ad1e0e01ac1218f0d0ba23c3c14f81d4848701ac0d68f070902011c19481d5051a0a448868efe83ab4c1c2e284810802139c27c8ef50336075478080d31d7640e477e91491ded01ae0d68f070902100427c8ef5033613cc27393070b8a011c6b18d61014e11ac2338f0f1e0a36b404381d51e022fc415a8bdb06060e4c03582ea83ab0c1c8c88c3e835b120420084f91dea066c27393070b8a011c06f81ad1e1e45ec73e8f0d1e020ca418380bf02720abc3878efd20fa42aa0d6cef50336450a023c197256a3bec0ea8f0701a6090c2a38eb3008e3c2c0da81b703623bd47808ef71d5a0a74183807b035a1b5c24483c8835b011c78581b50143221c77a40478a8e3acc121840b03aa3c1c06992b51df6065c05d80ad08d206b40a8804700ea3be400e804908063c0c2e2840f0142437c79841ad83aa3c1c2a38eb30b1611a406992b51df601740cb870d1dea06cc0d68f011dee0a7403d863f0e3222a40eb470d83aa3c1c23482430816034c95a8efb0176311c0d78f01053a0c1c38685c5080e0fc42738f0500fe39fa623c5471d664ad477d8c4705223afa623cef703aa3c1c23480d326d1151e12181d51e0e106c784424383aa3c1c069824308d23c2c2a391a91d65151e78492b51df60754783824308d23c2c0db8f01036a3bd418381b11d5a034c2c68157079322a4726424383aa3c1c069819707923c040d981af036e3bd47568f0b0b16221c78484eb048604d21e4c1d51e0e034c2a383c91d66028495a8efb00ba065c14e863f0e321c3477a81b51e16162c454907303ad2e6600e807491530e5c75f470da56a3bec0ea8f0701a602840cb829d0e19221e0ab8f088143075478380d3256a3bec03d80a11dee06b40d781b11dea3c04785934924010f260ea8f0701a64ad477d83c900f600040058ef7035a06bc77a8f0102aa469c6db43c983aa3c1c1e487958c523c321e4c1d51e0e034c95a8efb01761e5478785d11ad63c0c443829d1e0206dc1e48f0b26a2162c5cc488783aa3c1c0698547256a3bec0cb91928f2b075478380d30a8e4ad477d8197110d151e2e281d51e0e4ad477d8dc91d66151c21684271e1a3c0c78485c90b1a3c3c6bc81d51e0e4ad477d805d032e1e549c288a90eee462a454c3b7256a3bec14e8f01035e06dc23f479583aa3c1c78283a9092622a43ca454783aa4ad477d80bb015a100c20383f1003a0ebc1dc84e71e0a117403a807f02a204fc77a90e11e0206bc0db8ef70a8e3c2c2968c469b93372495a8efb053a086478083c9206e4f3a6e4c5c501763c249f6917f1e0635ac7868dc900024daa8bfc03526d535e603e807f1dfa35be30a8f0484871c4439e849283ab090c77f81d504923aca121c1d51d6610ac0ea8eb304863c3405d80ad095616146b786251e1e35e495a8efb05224ad477d80bb0172091477c81db22fe0c126bcc15101a24ad477d8291032e02ec056873b0e32075c78483971e0205940db8ef51e1613ac6dd4d6f815a4ad477d829103aa3acc03a8047003a00b477c81db1af235bc182424383aa093c75941d5a56a3bec02e819703aa3c3492c8f01036606bc0db83c91dea3bdc7568f0b019601ec21493670486407c3c684e70496460477f8f03052200d485e424383aa3c3492c8f01036e3c2c1e481af019610a49b38ef700f64ad477d805d032e1ba41848ef9048618fa9b3c47108da3c3c9d38f0484874ad477d8291048549660ea8f0d26ce49629d3c3b722f54d9e9f693671dea032c0da8f0b032e0e5c9d381d70b123c229d3d3ed26ce3bd406581ad1dee01ec0da8f0b256a3bec14e805d032e1c9438c8777269e4f742e293a71e1d4d9e9f692b51df60c1c14e81d51e1a032c8a28d751df2090e1218efe83ab032c0ea5037a11245e20ead3ed03a90f260d98ffe83ab0f24782807f03aa3c246e4d2b51df646a4785841f22f21b8c87790bb204e3c040d981af1dea3bdc2758ead26cd) (ReplayFast.packedGroup 6 0x9c23280e5014a03d477a86e3217604d4273840101f6011c2148f091e1a13ac78581371dfe090c250858084871b8c856846501fa090477d85dd2745090607e85c501f603d477a8047060e42640d2cf011fbe3bf209bc0f51dea007c023824081fb03d477a80e5004e03f4204840309ce0694783842b1d663ffc09b80a5013a04d484485de826f009c07e8403034a3c1c2158eb308463c0c01a80f51ffe102c20484e71dea039409b8f0b035204d480f86e900cd04de0d28f0701fa03ec07a8ef5003e011c09b8eff048334fc0708f0123060c1c77d4137804e03f420181a51e0e10ac75980f51dea03440cd8136834b03d477a819b034908ce31391d0834b009c07e840901ea06947598fff01a6100c20584e71dea0394111d0370269069601380fd08123c2420184e701ea3bd4072842d110e3c340cd8623026a3c3c38882410e7a090c77f4137804e03f4201840b0812139c07a8ef50c2e039409b81351d42407c0009360826f03d47ff40fd81ea3bd430b80e508ca120423d84751e163c1478381a900fe034c07e80a11d4103f607a8ef509024d2478540fb81ea3bd430b80e501f61194240847b08ea3c2c7828f07035201fc069934921d103ee07a8ef50c2e009c00c80470466100420184e70b8a03ec78380fd1d661bb406f8075033608a40a88bdb1df503f607e8eff01a2009c11984030b8a100407a86171e123ffc09b901f0dd24d3c77d85d50fe63c3207ec0fb1e0e009c11984030802007c02380fd01c21c1c0ea91f281f7009c11984030b8a100407a8ef50c2e034c07d8f0b1e12160c7598267026e3ffc20d8eff0e1e407c0d2907d0dd23bec03180050445160e0ab806a84cf009c11984011e1203d409b901f1ffe106c374861881f7034c01382330806171420084c309ce03d477a861701ca358c6b081a908d243a403d90d51dee3bec07d85d8846703d42058233203e1ba42c18eb304ce3bec0d28eff1ffe186606891788c1f4db478645df8852108c7ff8f0d22da3c0a1dec0f5004a11ac2348f0f1e163fdc1738e79077a03fa0d2c04701fa0a941e481a484cf160c7598233203e1ba4387907d0816185c23f82671dfe027407e458384661c4439e842b1e0e3c241218eff01fa090484142678816185c133806488ff4d8c133c005043508ce07a8ef5033608ca09bc0f51dea03942738fff026d08ce07a8ef501ca221c099413b9b0e1e9a07ec0f51dea016c30b80e5004e03f415482a5054e0a8c7878efb1e023bf40d3807d027639740698f07046610a478685c9215641f4215870f1d663ffc6db42338802100c27385c51b86423485540fd81ea3bd430b80e5004e007c0238d631ac202fc383910d01823c1c7598155033604cc36b901f00f600043748ef700c603ec07e840b083a4074786421d846a3bea0d2d16f1e1d04ee86390f302761f84855417f845a102418184e7215d03de183821a81eb185c072802701ea3bdc03d817f034a03dc78782a9056a0abc1598eff1e023bf477d80d1069a017410e87171e1611fc78290b308da428210ec17f01ee3c3c1598efb055e3bf415a8f0101ea3bdc2e2879281ef05fc10e8eff05460a9477e8efb04661cdc07b85c5213103de0bf821d1dfe0a9477d805d034a03d477b807b0c2e08cc133914f01a63c1c1538f0105463bf41a680f706c602f40138409080640b42148f0b1e1a1acc2e48bec846703d477b817f043a3bfc1538f0105463bf41a682a51df6078430b8d8c843b087477d80f51dee05fc1588f0105563bf41a6839701a20e0c3128232843b03440d2817f017a03d477b807b004e087478584710b063acc2ef85c50b924a4420145df81a2437c88f4583834a03d477b807b0c2e05fc05e80f901ee009c6b18d610a5a102c80e8547a7e63c32296d19322564f7c2e280351e1a35ac781421d804e08742358f0709f212249eb421d81a205fc05e80f901ee009c6b18d61043a3acc31286271e1a3c1c21a901c843b069407a8ef700f6185c0bf80bd004e13e420484010b8a102c8c941a582fe02f405780f51dee03e407b8027003e06940d18f0b1e022fc478780471ac6358499484f91e1a406c204417f8c323c3c00f8047004e05fc238846b07923c2c7838eff09f229848a9849d20cd05fe07a8ef7033214b430c8f0f003e011c10e80bf0182177c77d805d00f6185c3b2873902fe183a296c52d1e0a1864787821d0bbe3bec07a8ef700f603dc30b80270b8a17249c284031e1a40b46b58429085a3c247858f031e0e151c759417f81ea3bdc0cc86191e1e181c2ef8efb00ba03d477b807b0c2e007c023821d017e030431f82c90a5a3c140bf8f0101ca009c3d383031aa20e4a296c6191e1e11bc00f8047043a02fc060817f1e02177c77d805d01ea3bdc03d80f70c2e03942968143205a0e4c785834b034a4284859452d8c323c3c2378439003e011c10e80bf018205fc78085df1df603d477b80f90c2e039401384090b8a14b42c18f0a8c33087430c8d611ac603dc07c8dac8a5b017403d81a50f4e18fc18182c907260d2c859421d843a034c386421d82fe3c0410e831b1bc1087623d80f51dee177c77d8f0508ca01ec30b805d0e0608743c3852d09023c2a3c3c465087d05fe0bf848302fe03e407b8d631ac236b43c347938c2e07846cf47878c3205fa23fc47f25651c5e27c92b282ff)) (q (ReplayFast.packedGroup 6 0x2fc2244c00907263bec14880d1049a3acc12183bd1e02011c234847108da3c1c7878f05056a432a121c24d1d6600241c98efb00d6011c6b18d610486051c0a4830309ea13e47848f0b08d211c42368f071e1e3c1412080fb076e432c20f82af1dfa1c4c85686e326c6374c0168f03153a49a47fd4243814a0934759800907263bec068806b008e0544851814f09f23c24785846908e23c1c787824101f6107c04d847f1e021ca4121412f860601ac0238151025e465a217c03300ca1b8c39f8e8a87270e4c1598f0f001208f49eb439387263c1c0238475017e008c1948f0d0baa10a46c1439380120ae411e8f2b1e190dfe2c581a91de900260048efe854710bc94b400980120a8a137c4110752033c3718775087908be0ed80331ae6033a004c21d045e0ca402385c900123c3a117c37f1e1e0ca41268eb3008e0e4c77d848922ca02fc77e826f054e4264780873b215a1dcc39786e3045e09349f98eb287270dfc1c98f0e893b05440a34393854a0ca40238392845f45e40a8822f1ffd12261948047017a0e4e38386231e0d0dfe194804700130aa400442a1a2b63bd2126cebf049a0a84787424d849e3c34194824d1e0e037c0238475017e034415c82af056a3c041cb82450f650aae1bf81848543093c9eb424d849e09320bfc2351e12106c2408059008e358c6b08eff0726102427c89471dea3ffc30c86e321de42ec150817f1dee020c24480be8543034c15882ab05663c0477e8f0f034e01f41504393875e3c0c01a83b71e0a3c2420d848101a6019431783931e190dfe1a5837e8913122403580471dfe12740a881711ffd1276371873f093a3c04250c6eb0d8e09aa24ec0af04623be40608047063208b47eb81d90f923bf2244d14d00660304032447f85220344035804721de43cc8bc847f02a23ffc1818146877b3bd40d38e2e87271b8c3ba84671ad64a947814389882a3c0c23a8d6a84833c349f58f0d05463bfc068804700ba0a4412782471d663be40ed8f0902c235d418483030dc61bac39f90ad0d8e0c141c4826b0b8a3c0464d87c91e163bf41208d6e87130ad41358f0086af0ebc60f42a384963c32137c0cb1d6508be03580470292051c27384f906063c2c35990b10ada08bc1a5852903a9099e80a8ef683ab3f9c77b40a788523c3419484231e063acc02c80471df616fc0538f0503aa3c3c09b8eff1ba61b8c1338f0101a201640358047033a09047178f0b09f236fa133c04708523c3419481371dfe034415a849d093209047858c9b07f6419a120c19f205507560538f0500fe3bec2df8eb308463c0c2148f0d0652102c23a804708de075405f80c10a5a08a60ce819f033606647808f0b1dea3bdc18d8dd683ab3c3477d85c908de0ea403f8eb3006a011c05793291e02075477e82a31dfe03446e9852d0dc6069c8568ef504420c0c6f041d5808e078484c8737215a433c88586e3227646ec033834b069a14a47ff86d31ded029e77d8eb308463c0c01a8f0908523c3420580a71e1e17240ea93d71dfe0a8c77e9099215a1b8c0d641d588523c3419480470e0e4bda053c3b708523c34194804704523acc2148f0d08463c0c0238329026e3bfc6e986e3215a43bc06882b5055e3c0477e807d21321c4c2e283071dea1c5c7859027013b3acc04e84231e0600d420580650dd21c6437190ad014a029c2148f0d06523c24035804708e23c3c09b8eff03aa08c477d8241056a0abc7808efd1c5e1c4c181814702a2090e2c4839703ad090602384291e1a0ca42368f050453127492441d5826e10a423a912104a104de07081d481fb43dc77d40f581f6011c07a82a90ded03ee0358021002e008c1948f0d0ba210a480c40f59d663bfc07a8efb01f63c041cb8eb302aa0274053939081f73acc07a8efb08ca17743ea40f581ea055404e80a5014e01ac023878b228a0c0c78087c307260e541a580fb1d5a3bdc07e858523d2326c38c80ff8b8a4d3a07ec0a508ca16048d184e70a5245dc3c640fb9ac635841ab8c9b0a7636b207ac2b3056a3bec8a28f0080d703f40358efb0bba175478793891e1901ae07a8ef50336009c00f801901ea3bd407d83071e02185c07e85c500d604dc75982290606011c1208eff073a0e2417587071e0e034c75d8efd1cee3bdc07f807b09861eac8c981db08163be41378400848303d477a81371d6601ac07e85c50c2e039401380d10482120c0aa934f203e04d427384010816361c8c942418c2e01ac07e85c501ea3bd407d83071e0208a478786251e1a03f42e985cf1e1e03ec18180270032007c01280471ac635843138f07091247f41c94229854e0ab477f8efd01a23aea09bc0fb01ea3bd41338243008e03f403580f51dea066c09b86ed1e0e034c2e28d631ac20924122824f1dfe3be478690df0c4a01ec7878ef70bb6175c82041378b8a0a9c11482ad1dfe3bec77e80d1218901ae09b8eb301f603d477a824100d6099e7808307048708ec77d406b826e3acc23280fd004e007c023806b017e0ad48f98f0f1fe64562035c07101be01ac78384691e15090607a80a0826f03d47ff8137013a029423280fd0b8a03d477a861701ca009c8bc840b0802139c09a901f269e3bec2ea8546826f017c23280fb060603d477a86e3215a04dc783846708d611a47828f0f1e160ef477d830704823c048e180e2826f) (q (ReplayFast.packedGroup 6 0x1ddc371800d1e0603fc016803302673be40f38009015601ac097c3af005503fe06780831dea3c040d3824d1d66016400480c1001601ac02391b1217900361268eb3006a03fa005c0cf1e02020c77a8001001a002c77c80ff0dc642b407b82311df503fe00480c1049a3acc035804723620182005cf01019e0934759807b1dee01fc782800b01063bd40d38009018201ac0238155072e0c2437186e9030a45a43b790bb0e320d2c785878d23d2157c1c040cf9e0203fc77d80cf025e3c0c035807d1dfa07bc03f8f0500124dc477c800b0606020c77a81a7018209347598fff02664224184412f819e002c000830301063bd40d3800901820934759812f1dfe0384783841102aa07dc031412f819e01ec77b800b0606020c77a81a7049a3acc035804702aa04cc387825b0555033e18180831dea069c00480c1049a3acc02c87771cba1b8c863813b025e033c781413b81063bd400480c1049a3acc02c806b008e3c1c0708eff0f76373c8ae8ef6825f020c77a81a7049a3acc00480c1016202ac0358d631ac20c5418f812f1df200cc895841d0c1d04be0f38e9681ff020c77a8f01034e0024060824d1d6643dc050c083014103ee856821a8107093475993ed01fe42b400480fb0106358c6b0812f06061a0c09d8efb05960b1c389814f1dfa0b8c0b8829f1e1e1bfc27a865a82e304ec77d812f0606002407d80c1049a3acc6ba823f1df1053e09d8efb01fe42b409783030e263bf400480fb04ca3be48c788891e0104ee18e812f81f60874023806b028e03fc3db800901f60384783808309ce0304057824d1d6613e47848f0b033e405c1a0823f072201a477c8f0106ee0dd46ba40ff8dc6002407d80e11e0e030412682331d6503ee7848eff01f63bec148824d1d660024060813b0836107c7838f0d025e0e2438c816101fd04ee1268eb31dfe03ec77d847f0e5204be04184f91e163c2477f824d1d6600240608161033e16240eb8395072e3c0418d92dc81f701ac02381711dfe020c00480af1ac635840a084f509f607c41168ff7010f17549d2408380d6011c0a78149214605441818009018202c41268eb31ac635840418f0701c23bfc18e831b06420c5c77d8f01256e0a440ce85c50745020e784806b008e053c0a490a30606002406080b1049a3acc6b18d610836020c77f823506360c8418b8efb1e024adc14e819d0b8a04ea041c24d090e002415c80e2801304bc004848106fe3c2a004c009025e021c77a81a71e02068477b808303523c2c5f88f0f01f636c2043c1a501f63c1c043800907263bec148824d1d6601ac023814f02920c0c0a881d50dc642b410d8221000a17149c287e31e0a09bc78141d5834a03ec783824d1d66002406880cf22f23c0c205917c834b03ec783824d1d6600241c98efb01a2011c0d28f011fbe3bf40ea85c5213242b4120c6e304673c249f687ee83ab0694780812f01f63c1c00481d51dea06a41198f0a83ab03ec783808707263bec00480d1049a3acc27c8f091e16106c2c3847f0f2e124a0d2c12f034e06ac150412f825e3bf404280fb1e0e002402381a5017e0abc90941a581f63c1c0048483242504be07d8f07010e00241c98efb0522093475980d100b201f475d8e5d0b8a43bc0678f03075e04bc85a9212825f0934759800907263bec205847e819f00d420880ce81f7021c00483931df60a441268eb301a20164023847501f6090419480bf055e3bf403e812f1cba3aec87785c51ba64fc2097c0fb08ea011c1208329017e0ad415140fb88ea0934759800907263bec0688047034a0a8c7ef8efd03aa17147fd8f03006a03ec3c790ef21e60184097871281f7090c23a81d50b8a100c1d380fb1e0a021c21e41d581f63c1423a8047034a0a8c7ef8efd07263bec0f0808700120a4403590990e6e433c885913b069610fc294817503a9069607d8f0500fe11d4043800907263bec14880d1008e0ef475d846503490ef600483931df60a4406880fb1e0a01fc1268eb3010e3c3c23a852d077a3c342e283891e111196043800907263bec148824d1d66034402c806b008e1eac3d3800506060c1c85e849d1de90ef6787862500110a8e0ce8f0084873c3c004842927ad03ee787808700120e4c77d8291049a3acc06880fb1e02090c9c283f1081610a478683bd1ca613e40d58f0a84870e4c0048f0f01f63c0423a80871df60a441268eb301a21714121840b1b0e14b4724902884870e4c0048f0f01f63c040438efb0522093475980d10d9e139c9008ef509f23c2478581ab04863c3420f8e52848703ec78086cf010e002406883931df60a4427392011dea13d41db8475049a3acc6b18d61203a090c9a7872f1ba9090e035804702a20c5c0a340fb88ea0934759800907263bec0238fdf26523bf4786842907e2171415190991e0642b401a86e326c61054784408780120e4c77d8291049a3acc068804708ca090c1de8fff1e023f7c77e80871e0e03ec2a38f0f1ff611bc7818f05006a0fc403084290dc63c3485685c92131021e2448f0b00120e4c77d829101a209347598243077a3c0423584671e1e3c140438bf08a8f011c07d8f0f08de3c14865846500120e4c77d829101a209347598243077a3c047ef8efd0b8a47cc84c86cf215a1b8c2ef40fb89123c2c00483931df60a44068824d1d66090c1de8f0101f6) (ReplayFast.packedGroup 6 0x4ac2aa8335121e0524084850505ce03e4789879b0f4a13bc33a8b2b1d1a2c922b3c54f0ace0cd40a480ed01f2466a2b3d3951a6a137a10ec5ff04390f2e1e584dc89232cbc2c383770aaa443c2488acb06e61b32248c69b0ada0ddc2aa91e70c0e2cac887860515be48442f98b2486ef0ddc57c448b87ae10f62ff91de86ef174c5928a570dda082c1bb83798bfe0d321bbcb2514ae00b459586290c3e2cbc35e8b2d0cce1b0456f858510c2218c57687110916124458385192436411435a87df0fca0dbc1bc921106e60ddc11387a90e862b2c8a7870305c6442c3a090bf02d61b5c2b384cd1bd20f0c21e46d7a05e0f0436b46ed964a174c59786bd165a1bb490c849b1656184407e86070bfe3f32376c7110dda2c1a388ca57164a1c3610586ff9c66195452546ed8ba61af459692a115da295c5928b2f0cce1b0456f851924361f9436d802d1656184430386310572445236bc02d04162cac2e085a1226d1b4e11892828d9b2b7c31bc16d0adb2c9432f8a570ada408a311d1db14ad161e2c380fc8c2f197c7f5460f8aa2380a2efc5fd1649176e95080fd0baf486459245d38ada16622dfce571d06383a2c5c5f70875161e592802d14ad160e1b8818f272515b62a88af882db26e434d869902da2b2c0b98b168a8f0dac16292468a5b34240b98a4889f7181c69244f58a9a11141e8846088f311e425544c18e6e1bc406344a59832043c4fb449d893a14344b2449d893a144428e8c4c893b252c281894c892701f487c448986620c9c091447f8ade36d4741859688d7169c935446585a60bda231c2b1045911760f09154889b12dc71a84dd087f014c3e343e385b21f5a1e4d0970fea1d4c3b3818d0fd64c5a1dec85d209d0e8e60b833512750e4e0aa81571d690e460ae88c08713041c08589ea8707445c17c81070216276214fc1a50b6240ec00d811e83030f8c1098093053e0da40c08289226a0a2a1c0c65f23d64c521bfc6c10d7a0d221a6c3d70b850d2e82d83218fea1d9c3d4905e863f06140c581b10a7d0bc623792a48557366420042a380360094090412585fe0492150c88305420424087890c854325b40838b04853f118c2a6844d08b909be0688397069a0e0a133c0e90e09099607984c084b740cc2d49238849b4f1c83b42439b321012120c66305c2463432d423396762d32114ccdb1a2d08868cc8c6e843b4d149368e11079a4a9a108d255208e488a0fbc3e122e1079e352846283ab1a9c35693e48353199c67d866703522c6c3368b870cd6337431a81e7066226140ea868f0fbe1d4c17a8101021641a465e41d58cce19a4681866b19ba14940ea41e78cce19a4681866b19ba17ac0eac3fb18c906a63368667064e2e1a0d2c027003a047a0bfc109021626ca0b8c1711422041c57f41718212042c4d84139a2e604e428e85231955053e884890e827345cc09c8ce28277126c8064139a2e6145c65841338266262c4b884ff12f504ce09992c112d104ce28a91ca81ff25644ae851512c503f62f28b2a81eb0b4494940d3896e292a067c10f20ba1352060c6632681029e31b85a107be38cc1789170814b1a6c889838e81430f549d5409f8c92387a04ed0472091021e7c883071ec1020e18784eb209101ae0db8580808f084408e8300805b082c8b5400d88a649f2004c0ef030d001643c892306ea0df4492400381a635a2000c0011df608d40014001800216fc78382911dfe092c3ca40039dfe00041498f01051e3bf414a8f0f05223bec18c8fe880030004126806b0012038c0068f0501063bd475980051df6000c37190bb215a029c36783f109ce171488d878c801b020c77a824d08de11b40164003800a3bec0418ef5049a3acc0aa806b0012038c04e80c100c200342ef80031e063fec8c085c509ce4d3c80f878c800b45340418ef5049a3acc0aa806b1dfe027400480c1015e011c18486e30dd61cfc36380871dfa09ac0028f00810f01ac77f809d1fae3fa4043406b813a000405280831dea002406080af049a3acc02380e107923c1c787846900d605547858efb238643dc780409d80020c0c04e8efb014a020c77a8009018209347598fff2115027618180a501063bd400480c1049a3acc1188ef900d63c1c0aa83090dc642ec09c84e70d9a3c3404f8f0f0bba03d4808809d1e15027e004806b1e0e038497b406b849a3acc234846b1e163c3c2ee817e805b3c3c07a8f0a80170b749ba40018142020c77a819b000100160ee87c88003002c0008efb000a0024060824d1d66016485e802d006a00cc0998f02800b01ac03e807b04ce3bf2000c083049a3acc7ff80090182033c77f809f072a129400480c1049a3acc03082290002001204fc00b013e08a4002c0cf1dfe020c77a8009018202c41268eb300b21ddc72e90bd17661b8c879800509ce45e4182840b1b21027e0418ef5001203041268eb300fa01ec04f8efd1dee458484540cf8016020c77a800901820934759819b21160c0c1ce80cf00fa01ec74a40cf81063bd4004819b01c23c1c060824d1d6601643bb82408017020c77a8009018209347598f01034e055407e93d3001203041268eb300b2020c77a8f01034e002c72e90f3218e1ddc37180cf0162003478180ff1df60c1c3d380f70b8a003c6e184e70fc503fe06780831dea3c040d3824d1d66016400480c10016)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21ec5e0810f13ad1f1e561877515f91eee0878cd089eb027425f83690d5a1aac0148027003a16a438b930d09ea18da3d0cc99141a494464244f58cae16742b7855506d2027425f86ad26720db41b586ab0d421a9c2e081fb10fa084c54e903309ea178c3d087b395a62b0c57e8afb06e61fc23d0c795059e482a3cbd22d0e811e3e35586a10bb20c923bcc90b193e32049068af68b3b027425f83690d5a39a42ce8fee8b2b043c471447b8bfa476a229c1cb037e2772227d20d07930f244ec810b11c10f260878107125502761b4836b0d5a1a9c04e8bb10792275c0e2932317850f2635386ad0b2a0f22222c78f01f10f265f081c513c102763bc844f06d20dac356824d06da0f24621844506fa300c56989e908f6043c2aa809d03191116227848b08870da4356844f005a110c222840287930da435687790f26139c294844f06e211ec2aa83c90ade114a1e4c37105b20f248dc447b897e39a429f816b0b3a439c27e900f03f60edc23d90210b8210942de479386da03e23bcc36b16ae0da43bc81c513991de635686a70ef24c8c5b147798d5a1a9c5c58595888a36d42b7859509361de2227c36b0d5a1a9c227478f93c2043c5e744539a2a0714523444f986e28ec0e293231a1509765e6935d13bd093625f86ad06d21a9c3cb8d3904ba38d421d824d0bee0fc2134cbe7186e44e4690425d8d5a0974198879306d61a9c991877284bb1e5c22186ad06d2111469c84bf26720db41b586a7069238d43c784dd26464eec12681670402114c22787a10aee09a4071828504ba02fa3d3c093023d1e5e35686a726461e4c1b58c07140e071464947959416302c0e28c968f2712fc35683691006395c1e983df1c6a0934956877884d30b0416382688f1f12fc99c87878e0638d23c1c0fd185e28cc0df89888ef312fc734859d0f410c4e189838a8eef4d7c86c40cf8782033a3bac37323e91dce61b8d0b039626423b7cb5516e91d9651d80f91a16347c9288cc68e830dcc9ad473d95922f345ef89df24a22fa239dd393069e15b484690988e73195c32686530cb207d48e993af0bc11cbe381919a8e2f0c7c2a247138cda199c5be471199b63422381c115023200aa2c3c1990b0d1bb62a785988b7f152c2df40f7853a03da262c6611055111622284c4808f0db402346d78aa64b12366d3d527b51afe25b93b68d6b120c34c9029214e02a22cdc0db0b351ace33090848d63153c27245e98cd617a2034c16100d118de34c9080893b127462a46238aa2210a30fc5a9250d177e17292768bb70ebc98f45d798b231942af8c628ba71b3c8c0845e8b4b01448264587818a313a2c0c11f0246014c72b456d83424e722b3c167109913b686390f320de36da248c05b034e1d920d7c1af1fbd0abe1578df2868b153c35e8594865f154424d83d708b506c62f18631187a17bc61b4181875e421a07ec0fd0382072c4f940fda462250a07cc0f9163e161c07c8b1f01fa2c3c0c085090ba5060607c8b1f01fa2c3c597855f06862cb457c85db0d6a05b630f9262825b16943c140fd81fa159c576812d160e34e457c412d81fa03e458f85150a2e124207ec9b9165e04b43038b2b0cfe2be41978b17097e153407e8343030239a429f8b2d0d621acc0b5844503621a243ef8a570ece05b44328b250cbe169c32d91eb059e0bac1a88aca81fb155407e432f81f22c7c2ad818081fb13b407e8b2d0ce60cbc55c4181825a181c59580f9163e0d0c59686670ad904b62c08345165a2be433384ed01f22c7c432812d0fba3f8487186b714ae2c5c1b784bf0a9a110c734853f088a2c940c08acb06fa46fc55c41818302060a2e9c3431659160607c8b1f0382243a2b3c0f9163e147c290849189222cb2276c555165e199c07e41c98fc610da0d8c5d7254104b690d909315da175c59540fd89da03f42b38aed01f22c7c247890f0a16139c2bc8529165e218443184810b0202b40cb81b5036237448048f5d1eea3f240e481c1025a05ec304860b214113b62b380f901fa139c2bc84ed165a243c07c8b1f0d322be42a68a57039639bc56f456781f203f427385790ba62bb42b38b2d09db03e458f8509225e1f743d28af91cc213b458345678ace0d0c56f45678ba62bb407c80fd09ce15e42b387f70ef203e458f85df160e13fc27645df9cae0f6459245d381f22c7c3df8b2d068a161e56f81c51371159e59780f9163e446419a921081fb2c3c59780f9163e2c942b38b2d01fa178c2c38b2b0be2483a2c3c0f9163e181c35a8515160e034c57c40fd8ace2cb459780f9163e21942c38b2b01fa181c35a851f0a2a148c5768b07121e390c1ec81150232384481945878ace2cb407c8b1f0adb0fec9074567868e17f4487867b01f22c7c34b86bf03962b7a248c345121d03e62488b2d0ace2bb407c92ba8acf159c248856d1659159e2488b2d081603e49b785f70acd0dde2a7844c81f31244596867b161e0ddc2488b2d165e19e459586070c2219ec07c8b0f0cfa2ae42c386011ec604c41a3890e8b0f178c2c386490c462c922c3c49117062cb22b6c5df26f50dde2738491165a0ddc33c8e848acf3a141bb44ef8ce20dcc89c90cd0d7103e6095863715be03e455c8491165a1af432e83770aaa295c57c85511c062b2c16c8371212e2cba07cc9b909222cb41bb81b50ace2c1c0b68b0f0962) (ReplayFast.packedGroup 6 0xe3c7bf40eb83ba076c7c4405b82a2027427381810ada431c80f872900b603ac0b38eb504f20a0476981dd1d9903ae000827905023ce40ee8f3480b7071c0c081a101d6016c03d8151062a059c14a838f81a2074218aceb5088e0a042cd8ee51d9a1b4476e429580f605ac40484470502166c7a18f350da23d020e3c03702ce000413f8f3a806f3ad413f8ed4805f03c40a8858509ce06440cc85871a561ca401b802f218e15b40c0c18102c6059c76341819e5a0594760414f81e202741b6836906d61ab49dd82851fea1a9c37690690d7e16140b3814e82fb0df44e0414f8b361aac350814f022a12dc27384f71ff60ebc0be8dad258e068c04283291f323f0c7928fd30322066406287ca82fb04540a8831303021c0c0f881f502f90606010808505da0c540bec17d1e223c8478e87cd1e3505f60c0817d1d8e00bc420417d8ada431c3948586829f166c8c38115096e05447a78f170336031427b8ffb075e053c189817d00420bb418a933c82fb054435586a127321c0a0a7c4b70d561a840d18f7906524b1a078c4e706da1ab4353817d0d7e41a4142811f01ca03b407780f11e9e167c064859b1d96071c78b40f182fa0db40a7809d01e1068e2e784c48303068c0d08f5681e341a435f811f01e203b4072801f050a12dc27386ad0d561a8435385990b3e15cc7fa80c90b3613dc7fd92ef1b5a169c0c092d3051a01ec0c881991e223c8c7938eb5072611bc0658ea082fb1e5427c817c82e305c44b3810f120d05f61b4809d0f2a15cc0c4836d0246053c273836b0d5a1a9c0be838b071e0a9c181828d056a167c40484470cca0a54227817302e2260a332cf331e5a3cec7a58f4300f6066407580d108de43a20bec7950ae615c40a786ad0d4e05f42cf43c9879224020bec369013a06241b6812309ce0dac4048081088e09e4140827f01b602fc146817d056619947998f3d1e5a3d2c79a8f431e72016c0ee8d948ccb063c2274295852a24ca227cf4f1ee63dac7bd815324ad05f6227818f1e9e3dbc7b4817d1ecd113e7998f3d04df3cd479c826f1e750a56083810915890a1625b8e6c838f1e3438486f10f09053e1b6836906d6053c4de89a713521ab435586a1050a26ec33d937b038e048c25b8e6d0d7e4eec3f042858d5a1a9c22741c7a0d24dec19989a713520dcc1c58f3d0bfa242a0a7c09d06da0da41b586ad0d561a8435386650f2a15540a7836f0716071c8fa833313c5071e35686a70f2a0dac1b486a10d560db404e8665029e0e2c2aa81790eea071c83483330529071e35686a70f2a15cc1b583690d421aac1b6814f0b3e0e3c15380b507161a0c70a8123034a12dc73686bf153a166c32d82850b6e0ccc51e417986d627ca0a7c369013a1e542b985710aaa1a9c35086ab0d5a0dac1b68665029e16142cf8179096e39b435f90690192040408f801f01da03c40e3818d0ea21d6c7f090e50fd2413c3e389f50cf64dec3f792ee8f8f0dcc8dc87411db2355c7ab41c793a6071c152ced902aa3d5a0e3c39706ea3b0c4df86f70d060a9419241798ae606242738123038e13e40bc41c782461f1c1b981c71e7a0a540ad937b049e3b623e3c9ed13d60e243e4417993a60f247968f3d1e660dd40bc4665945e279416985990ae21f1c50e84b71cda1afc8348101023e0bd4078875b0fd2199432d87ef087629247ee887b13a219a45218e8d147d1fbe2e78d6a8ccb199433d868d14911fae25b8ffd1cd91f1e43587c8829f23a447088f50f8e19ec9bd814f277612dc6be8e350d7e1f8627e81a5084a047c24080f12039053e473814f0f911f5e19988de8f8f238c479844fa6561dd21c1c0d10f8d0a56516877914361f244f141c78cce1a343ef87530706071c22789d8838f199c34687e90ee21f7c3b3875305a60dcc0c687970eea44e41a78fe5021605c40ba81c70aca0a540ee882709251f560df89128f93417440c47c786a20d3c0ba81dd1a791ece4f689eb13ea26a483a88e28f2b1ab435385988ef31de49e68109020e2c223bcc97111e6043c4884637957a2b3a2cecabf22222ac22bac107122d14f63aa83b689eb07c48a84443a1b244cc3a043cda63a4c5a1dbc9b7031a2b82047c0c5011d0e060659156849b0dc49c9418586e60dc44e840ff93ce144c4f7409d813a0ccc0c2859d0ade15541b4824d06da0dac1c080ff076e1e541fd8ca508860f34601851518090f362f1868b0fba3f841e690d90f41110e5e0851517850f3656190d915f90ede3ca83cd076e300c0e28a02879b30142218bc2876f178c3d992510ef103fe1c081850b3a15bc2aa8369013a093425f86ad26720db41b583b724ea0f3419884f501fe1e5428e8c7e89eb1de43ca8ca50d1a1f7c3a984f5174624e49a58ad2879b1a8442b8e8d05ce0f3227ac443038a2f0a221c7c70eea1e821dbcc9d070306142ce856f049a0db42458764830b16742ba856f06d2027412684bf0d5a4ce41b6836b08860cd40a0818520ee0edc27a865708920e043b244f587e20cd425f86a11d1a1d920c2c5770aea15bc34184bf0d561a8429e8853030a18dc6cc8019260e169c3c78d07111212ac6ed8c9c8887093404e859d066615bc4a78575088600b427a84028ef3275c4f489ad141a1f245054443813a110c2ce856f049a1de23e4c2d30f911de61b68333129e1de23e4c6670eea)) (q (ReplayFast.packedGroup 6 0xa361b6809d005e00840d1833301920a343bc87950aaa0dcc82d87fb0ee244e4315910e851b068c010836d013a00bc19980c90d5a1a9c9958373051a0a6414a851d037e26ba14cc9bb037e2442146c373050306343a887531fc21dec35d86212271032634186ad0d561a8435384b70d7e41a41428101023e03b497d84fd0aaa15c43f7828106e60a343bb8299031a1d443a9816102ae3f843bd859f0d7644e406486251d910a664c980d312c50a361b9828d12220a5646e81a1120d0a361b981bf1376149488789ab0bca200c1fd8b2285031afc834811f05ce03b41408913166214945788d3915f90a06341828520d2040425b86ad0d4e06343a890e5050223d44c2817326b60dbc2cf878f1ff50a060df8a490a4a280469c8a0c84f7007c08f41a386660da444083310345071e013801d024d06c6708827e83470da401787950d5a1a9c2cf85550d060db435081a3096e1afc83482852776069454e84231ff63a343c7836f17d224dc93d910e83470da401786ad0d4e167c0d88bd1126a146c0d18bbc83630da401786ad0d4e167c0d8892b0a4a068c5db41b186d200bc35686a70b3e146428e89270347126c5e08bc70a3a24a201cc49b19390086350836b06d200e40d181b104e21a9c35586ad06da0274010906902020a1435f81c705ea1d443ad90e50fd209ec14689f5184e224c140428d85ea1d6c3f487510f5a1ebc4fb8c2902e616642aa85310c66416213dcbb50f5e402a138c2cf05a20b4c8478b32838f0dac1b481c704e22eb20e3c32906d60da404e803920d2040435386a10d561ab41b68021034606c414286bf031a1d4487281c704f6309c140cc4502e64d6c5ac827fa11e0ebc54e427b807241a4080836b06d2027401781a30362071c0c6875121ca09c413d8d39180d09ee5fe85251282308c19881730ede4d6a138c5e30362476a0e3c5e306d6071a137c1a920b106c60d880390d4e1ab41428ffb0b3d06c61b585a7186d068e1b6836b00722b4c0698ada80430a1483481010d7e12dc33d937b06ae4eec21283af09fa4c1c2b985ef0baa173c0d1837725de0b3c189811f066a0bb42cf802103ea121c96982b7057206c417a8ade83631d5c36d81b1188500e63ca802f013a0db41b4836b0d4e15542b98189007209bc49e8c0f0a3a146c61392b917f109be09186a704de2e9456a89eb127605cc1388c170a4a2fdc3118c0284e3041c9bd8161049e3ae2137c6a704de238c4fb851b0f664ae44f3426f8d4e09bc13889250a3a146c8058275a5722e82138c4b302e614c43d887490eaa1fe413883b70a3a4d0c4814271a686240c28d8ad1257a43d456e426f896621ac5da8ae302e609ba01cc36b182a00e419a8271005e0dac13a827b0a32310213dc36b17fd09d61b5849b181100e604e83690aaa0db41b58275068e00e213cc173096609be957818c83a705cc259826e80730da41b6836b007209e402d89ed138227d44f5910f05b219cc25985e303a641b213cc27b169e09e45a5427b86fa09ec60b81a1181d09ee339837d04f22b5c35c810f21f900e61b6836906d6402c4e98b33157e2e940eb866705a2043c3a890591fc200e48244279896605cc29887b10f6a1d54391876d0b3a37dc9ad82d3021e37ec14c83b505ed09d65ad89f7176a2b8c6148c19094a12cc0b9853123ca1ec2138c6ad0d4e167a137cb032725075e599935d157d074e2d081c7a3b627c20d0c173069506161058c9c83030e8c5708c27136e1f220bec10f17a100be35686a7005e167a0a7caaf137e043c59c4141959e27940878bd281e301542dc87d081d7016c191403986d20dac2f2876f005a2d0a017c0f106620da404e80f103aa062401780eb04fe3c5c13d8f65007205442c2836b07163dbc0ce8d2b018a20240b18167046a4cf2075c0f1066203c41b4809d03aa06240178f6b0b0a0dac1c58f6f26120a4c0a8819d006d00be35686a7005e166202fc201041200aa01bc0d1057e1d340eb402f8b0a03c4017803701d6054427381990196050402f8f110ada1c3c863901f20fa1ca437481d7029e3c7c13d83091e31053e1b4836b27860e5c78c8f2104ea08c41c58f1d1a623c6a02fc0f1006e017c01785850ae615c4075814102d201640a78151013a139c1b6836906d602042238279050209fc458859b01b6039405f828d030205f486e805900f63d5c7d48f971f063e9c2b683a903ba00cc44a418180f63e547bf8f9f1f3a3d540ee87fd0ad905f60658199072e075c9de87291ea2431c2b6414186d20dac0a081630716000479e8279050209fc13740eb80be040427c816880b706140be89f6806f00bc07881510b0a139c02d818101d6407c2b6803683031614078802f00b603a403d8151013a139c1b4836b0e521c9c39290c7215215b40c78181028205941c58eb51db209e46a38ed283033b1c78884470502166c7ad8f511eb20ea401e906304763d4a075c58501e200bc02d815101d600de0cc818f03a2034401b81651e2209fc7aa40eb8e8a0404017857301e205442c284e706d20dac0d080eb030209fc198838b031e3a740e881d301a206147cd418182d60da41b5880903a2034478f82711e3a37fc89e8f2081d70684080816b02a21614075880903a2034478f827104f63c740ee8f1881d704040958169034205442c28279050209fc11d818f01d6) (ReplayFast.packedGroup 6 0x1ab471a802f1396284c19891e282f304341698021013a05e40bd8833146e0dcc3338775209e15941de879703321f7c3f487670a561dc41a781df22720a3c068849282fb1aac350927510ae169c97e417b821a02740108179028200bc4e8802106d60cc49c1417985a620b44178a27145e0dcc3ba904f0ac21e5c0de81cd0fbe1fa4074817b0ece1dc4164834f277e44e20a0c55b0ee9043608086ad1c6a0db41b48444805f00841b68369005e04340a0851513ba043c5634141821a1ab41b5836906da00bc08180210282043c0e28ac68283131c04e836900421a1c1b689dd13b6269c83084b322460f0482a81fb0e7a04b62d085c0821b1ab41b4802f0202043471a89d8821b1ab41b5836906da00bc0818101004238d40e28bca820704044e98abf021e38d45d2402f8cda008404e836d06d60b640178141142e05f4205868d0fbe1f74113875d02f20c44081810f021a2b5c42c8adb15a612cc266921907c60eac0968adc82fb0dac1b68021005e050450b809d05b219b434687df0fba1d9c113875d062205e4081810f021a2b6456b885915a205cc25984cd0f7e4e4c1aa83e3075615642ae837b03ca070c84f4141805e0404356836b1c6a3052082c6ad14a500be16c866d09ce0dc40828fdd20e21f7c3ee91bd0ece1d74384802f1fb10416080802109ce0db43568e3505b219b41b881410ece4e4c7ec868702ba063c5ea817d061e1b7c3b087e90efa04120bec753020204ac8de81690e121b540398ae524aa00f40ee81fe82830dc4336877b0fbe04161cc80c98c561a2a017c30d219e0a5c0f08256804302741b6836906d600bc01080c9050204140a0829b03a205f40c441a3a17646f20bec3710d5a1a9c2cc855502f9062635386ad020241a40e881890346167c24d8a0c83131a9c356810120d203e4336837107160c5408782790ebe1dec3ef81d502e62bbc1cc868b0312439c10b82b90bc6167c41881fb2782166c62b84131ed90746080906906e21a9c35684e703a22c644dd8b092656074a0e8c1d119aa043c52441d18ef205441b882d90b0a16642aa91b921a6425c3fa80d1033646f43b390c727261ca414681d085370414010814106e20b6435386ad06d200bc0648281013a139c1b6830906260bd43a887531fc21d74872877b1fb24e4c8da852d0ce62d1c8dc8e3b227211c414d815722cd0c4e5988b19137605cc888876d0ff64cac8dc4309820a00840a0809d0d4e1ab401784e706da0bcc18983230cda0dc416c84e70b32155486c909702ae1794184432386e226f458d817327261d9c3bd9208862719b41b8868b0fbe1f742cc87671fc215549c990d9137a05cc58d430985b21fd43fb87670ec20c3439d830e85e719b41b882d90f820bd482c87510eba439457781570bca1cea0a0c10506d21a9c35680c9050200841b68141061219b41798313159e0b4482c83230bd62efa191c80317d50c4e2cc855506ea416c88787f50ea617ac1898803247a2b22189d04315810bce01081050d4e1ab41b4836d05020dac06481410612027418982f282fb443c30e817c86132fcc56690430ea216647f092d885e70bcc1b683690282041433687950aaa18748879101159d0bce140836d06d2050401086a70d5a0414184932b05e50c4e33683750c6e21245ee82d10966410c82c87510eb2178c31d87470b42134c90b876e86132fcc56690fd24450bce1b68369013a050401081050cda05f45ee8acf17a60b4482184b320b21d4431d85e30b42476c5f5417da6f2479a0a0c36900420a04082836d020241a40a083750ce605f417986b7071a1fec3b8862b25ad0bce1ba87950aaa434c312910e82fb2b340be89e2820b00841b680c9013a00bc140810506d22d1215bc7fb0ee24822082cb9d06e61e542aa82b7020a1ddc4e78b8502e60c4c3a0410586e60adc2c2810120d2041215bcab5134a068455d4105820a043c5b9818f0885041616983731392207440d89cf138a199c86c851d0966041408887f50fee1fec3c087530ece1ea43b882f30a5e44e41d68382850303241408b9d05024dec010809d06da0c241a385fd064628fc1b8834b031a1d448729393037e0ada1a5c10120d215d2191c913037e26f218ac2d90ea61d9c17a9393020205cc834827886130a049bd83690bfa2faa140c6ad0d4e4cac9bd86ad0d4e0a0414285990ae217dc6b5428186d203241b5838b004200bc273836d05020dd48dc867321a61fd43fb87670ec20c2416c930f1fb2444484b829103c2055c2b687b90e110c268dc87f50ea60dd49bd8347049e048c184815d07910c2675e816120862402140d37b01920084017836905020dcc59c83470c02245428d884a85030da40648021013a0db41848281068e048a184c14f06122ad44d28ab302e612cc29887b50e921db43fc83cc86130b4c18489c516d605cc98b83138ed61db43a487fb246614c2184c10f02160d1c46f428186d203245a2802101920db4184828113490c261b480c906d60e2c04e8f3f0ae60624797802102e606fc1a3891a85ef15cc46942b791ea05cc4c2429982ae3ada146c1731976043c58c4279997a043c58d41a3943a146450040c98662068c010802f013a0db435686a70666032414682990b32155413c88f5143a14745244279837e26144b9827912250a661b6829590d6245c50e81071615))) (q (q (ReplayFast.packedGroup 6 0xbc010809d06da0dac80589f502e60734825853d0f61040e3c9802f013a0db41b4836b098e1ab4081817902a20cd40c0900a82f305e43d1875b23f606344e981c1124905e641d85951031040e263810305a61f2446d8179136d040e4e9810303ae0626437881882f3043c1a388e282e310ec0c483350cf635f40b8938d02f1062e0b9824c831338d46be8171034a05e6212930682e319ec25b8170818b0db40178179031203141b58ae1004207145904189804200bc04e8179018a0db41b5818b2016309c0b981c3136e305c0e6904b0f621d543cf8465103207ec5738189187107369788c4483870dac0178179031630e40698c0a837b410c0f9824c8317062c010802f013a05e40628369037a07145f141bd831a1d4487281ab02e6071467c41ab8e82071468b418b804200bc0bc80c50d5a040408781c502f738d46614171a77613f2082c5170a262392062c6a706d60084017810502e203140bc81cb11e505e6353858a82e319fc9a38a34820b00bc1a3802d147903162c589f4818712dc26e8141277100be06280c3020a00bc010817102f2487468a41798bd603120b8c18d0eb61fa428f85eb0d1d03160618105005e139c35686ab0d4203140bc817b031607140b881a1900604320b8c4b7104a270c0e5817111c9062e0bc80c5038a00bc06180c5249a28620bdc18d0eb61fa41798fdc82f30314061802f06d605e49268bfd182634e41b58c0682e34ee40b884dd075e177c983417986d60314061802f0d5a05e425b880314962fd20bcd24d18290316061810505a600bc010809d06d61ab40bc818b17f630844f7888b100605cc60884b302f62d440c687510eb21eb487287210e8e37a42988351032a134c23681ab06f6031412a417b86d60084082888f018600bc0bd8c2d0cd20b4c2f29058831705e401080c3020a0b4c017809d09ce062c0d0817318c622ec0d4905910f60bcc5bf817b0bca33d20d0c0c3005e04140c687590e8e05e4010809d0d5a27e45138803142612cc26983c10879062e061802f020a06343a890e500421d040d0818b146d0686061802f020a06343a890e505a609340bc8021013a1ab463181a916fe200c43d8cb50a3a0cc44bf418b818600bc082818d0ea243943a087590e4205e40108195011231b4061802f020a06343a890e505a61d043d68021013a1ab440187a10d5a0f5c12d84610bc610e4946905882f3030c082802f004202741b58c2b146233cc0b9818d0ea243943a08d0e820b0da40108be102f20da4082802f018600840c5851525621a1c1b6873d09162f020c5c369241a07144ec4179820a0da4061802f06d649345d24141875e4c1a082c369005e030c35086ad06d604140a0887513a605e45d7866910f609c40e089251c6a045408c8e11175905e61b58369020a00b45d64171896e38d438183af09b9050628f8ba11a722e8a082c3690042030c01786ad0d561a840e281050a3e275469c89d6820b208425b845311c238d408a811909ba04143ef875305ea0b3c16892c7137e1a0c9dc827f07664c1c708810d9a723272082d04f13c9032631a90c8818700841b6836906d604140618ac7038a2afa061c021013a0db4343802f02822c4c0648b0101861e6c40c8ae515ea122c58e40c38d5a0da41b6809d004200bc1b58105021a050456c80c901862c4c58084b302e61eb48728de90a62093421c8555156e05c43ef871d032a02242308af482e305e471184c302e105e63438ae502f105c642f821d1639030e5898b01096605cc0a886870782134c3cd87a30f5a1c8c6f48531032a10e42aa808915ea117c0b881a103163ccc5728519018610c475c41a1898604f47fe4179a53e1a3a0b8c8a3098603b47fe40c9820a008404e836d02822c4c0b9885f06d62b6408686ad0d561a8425b8e35022a137408c817102f21dec3ef8399034209fc55b866d0191068642f8e11163905e63b387a927260d4455b86391046388a0b8c85f06de0dc40bc8ab68283041404e836d06d605040e28ad6828304141b6836b005e05cc0e2814102e22b5428a8819207e412a0b8c36b06da04140868141038a216c35686ab0d4212dc71a84dd02e20dbc0bc8ab106fa2b8a0bcc119096e1a0c13f83af0cae13d4381417186d60db408281a115c505060e2855b15c50436082802106da0dac0868909038a240a086c10500420db41b5810d037e2b62086c1c1020b00841b686ad1366041428f8515135626bc40189b4820b02741b689b1004226cc1b489a706d626a42738105134a0dc416c8fdd20e21f7c3f387e9039607343b3874f0ee23f649c98399051e40e42ac848d0b1d04161b6802113660dac4d481cb06622372017c10502f202741b6802f028204340b889b082830db40108179020a00bc0de836b15aa072c482410d86da00840bc8105005e06f4086868706d647040e1890311ba05043ea41c382f20db43438021020a00bc0de91c1021a0dac08489a9028226f20decb0102fe2422017c33102f200bc1b689a506d6008455881c5156d05f600b939e82f304043568e3506d605e4017838902fa2d2c198893a82fb0dac0bc810f13e505e60bc86ad020238d40be41898be243ea0bcc179021e008435681011c6a00bc0e28b6c82fb0cc4884417b8be205f20bcc17902021ab471a802f02f6145429189c50662239a0bdc0210202) (ReplayFast.packedGroup 6 0x17ac22385e518e9124e09e83ac891b17944fe447d843217945ae446d870e393a232c3d305be0bca151c6610545114e25b855304b61e1a227cd010aae33aa223d27b005a17ac53744458a4a14644b5444381620b3218cc31904a10fe626183c887c70f642a7928487a312f41f143bf87b201cc71387d284af0f5c651421984ae179465183f90bca08641a6c48b154d095e1a68219077e17cc2f1822b0d6a0ca4794833104ad0efe10c85e30b4e0d341df9330869b08641a6820b04320f4421bc5e5154d0d3621b821907a2178c1a6843b8bca328a21bc21907a20fe62f285eb18e90f4632f85a70be60ff435a92fb07a10f8e107820300550f4619485e322d649b4107802a865f40a419742578b4e1a0432f85e107f2095a1cfc5a90b560bca12bc6811ba2429c12b853887370e6c1cf43cda48a284a1e4c68326690efe1d79032877b0f7c7328a4a876f0f4481943b58b860f4470e43ad8b520412140c281279632b21d5c9870a2a25aa1d1c1f505050e4e2a486ae82f305e4679438fa31211f41c3438da4f231a21c3c4b90a961c5c0778544870b198432d869f09bd06e619485e30bc219542d785ad084606e21c1c31300550dee3308fdb25e50dde1ed8437008a13921aac53f0d52196a1a8d2cd197d0d3e1c28387017d0d2e010828885e7047417943238aa60c8426f84dd079e1c0a190c55309763f6c38183e109c90c562d786550b5a1c0c26f4313a76a137a188c52518c10c3e23a82aa814b02948c6430d8286435a10cc32b0bca0864198898f061a06fc61a4219843249ea186c5e5147217ac4fd821987f60862179c117005508662f2821914720cac2f28c3506620ade0df898e851b3f6c397421986560862140c5110a0625aa10cc2191442306c19881bf12ed086610c83310bd60a3210cc3110662086461d8941184614442b186e084330c441988327043208ac3358681061e0a0428889951302158c1868931056e0b8c1929313217e23ea140c28107ea08ac3358681065244bc3ee87a505e60dbc189919b1cda0f6c54e8d5b06490c4e34084af0cb20c9409584f085e70bcc51f81bf13290c46340828106620c9c10c8311061e304a188c5490d3219847308e4f0b0203bc1df92ee861f25ac0df8a148433131c281890b04310ade1b782b70d710c362b1862b09dd0bce82787e90ee23f94312839885030a041958c2b066248ec518428185020cac4f88331039623b2140c32b233a17ac314861d05020fec0e282f2861318a430e87bc85e730ec3de8c1a85b3099493542d386fa4cfc2ad817306410b3e2a8859e8597175c2ad856318b50b2608790588587154406042a3896e4b1a14dcfdb09bd0a5e9d88580851b2ff44fd81bf12a10a065fe89fb038a319a13fc2c1058e02fa13cc225218509d61518300829b0b2c161409d86360532044c09d011109c604088b100563f6c12dc3cf26ad095e89681488447088c18042558a963912126d0ad0dc64d8a111c65909c5086689786dd101d07ce25c86f483cb023c7da41e187be154c8a541df8bf60f6434b86a51ccd0776084880e83af197c34d928f23f9075633092ef09b216920e9d27b1a3d07462c68fca839b008414541c380f201fc78a41bd86d20d6a0ddc66b0e2504e67ed84e2826704e409941b98e0613820d5c5490d7a4c8a0d0c30704d60a4c276874a833305641114181833606647a640f7834e0c1c8c880f682f713ac2b640eb815a02ec255405b81d6016c4f24179a4de343a0b8c55b0aae3182088c6611a990416983900e8207162495540ff87160bac72c40618062032c0ad8060818b0384255409d89ce4a64635850b12a9023e27d8d2681134a644bd8c5f0a42338a01dce6d09ca3864017c4bd023d008601d802f148a0084017809d007602243c980c506d2023c5f186ad0206330c07f810102f503fe67c8173037a2e340df80ff1315040e67c817326861d4487281aa81ff0684061403b811200ec0e280ff00761a9c35086ab0d5a0da41b680c502e202243c992b9068e040c0e588e711c223bc08286770f9204440c0879b0f461d74872875b261e3f640bc9254830313341e0920711d905e610c81b88207040c19989c482071f5c46d82d3066626fa07fc0890076027407f8347039623a207fc03b011f0714044403b813a008435386a10d561ab41b4836d018a05c404487930076289c65a8bd72572318c04780cf868e25fa047c51b019e33ca01dc6a70d421aac356817100760d1c4ee8bcb021e24bc95c833317724bb428d818905e900ee33d86a70076284c0478697068e23ac3e4851b0c0227e2047c34723c500ee0b9803b011e041c1a38968811f06f45b68335037e25a201dc17309ce12cc087934303761d443ac87ad21ca1c843a38de90a621d046fd84d308da00ec047856b0f6e1bba044c793018a00bc010809d06da0da41b586ad0d561a8435380ff175630844f78c3102e605c46089343021e12cc3a887590f5a1c843a38de91bf6134c21c80890782118460240ff813a0dac07f8c2301fe02741b586a70d421aac356836906da03140178c2702e2303c5d489ed0f2646945fc8513019f033c90340ff86d600bc62080c501fe0dac35386a10d561ab41b4836d02e2305207fc02106d61e4c1b486a70206144c0bc867b0d2e09d40c0860101fd06060b993430b124b0c3a84179898e)) (q (ReplayFast.packedGroup 6 0x2ba44d1810f15050af60c58a7884270cec00541bd9542062e005833b031619b4005803901f20b440de834d04261a2c82c87dd0fd23f843b882bd021e088c66942bd906e19b401c868b0fd21dc43ee875d1fc21f7c3a982d1148e44c491192d71c7640c43058609057a066c0f187aa8427002c0c580f9037a0d34168866d0072084c4f941bd81f20b440c5866d007230dc82c81bd1476043c66341bd8cda00e434587dd0eba1f7c3b380f905a24164080847303f628ec164919b27560f840de858317cd06f632c8369263606f2164c1c51a15084e1648c148317002c19d818b0cda00e434587df0ea6084c07c418b870e19b460480390d161f7c3a980f92086040423981fb05a21f743ae87670a9e393c8cd84e5193a0f9450488a7037a32340c58bc4870f302450481c51929084e504935d190504e657483df14d6084c09c436d88fe0a121b3c3df27550d7e074845c85c30da498d82e10e050d364028a6b0642292a180c80507be292c951832085d30da4170c2e904c240941b08008842f12e498191888017002c10b89210a22149428e8b7b16be2dc469c8b66842f19b401c821712861a2c3f487710fba3f844cd8223a446188496b42178016147410b8c15037e286210bc217001614941708223037e27fa111cd3904450b865ff8d391811085e0058511183a06fc51141bd9fb619641448261042e489c0de4279840a1702103c5a7098903068fd83891275002e0058b57124206fc4e6400b840e030400580390cda1a243ee8fe104f244c452381bf133509e652081bf132d081e5338943007219b434487df0ea627cc84880f90016089c1038c3704f230548fb8109184a13541e0843d0b8216a460482dd8a9a4cda13cc20704f23022111c22312c10b6605180a885133f6c13090c284f338cc402839f15d109d620282678772137201dc5ff007508962d383ac80af102c02b409f8bf6027a106c5a9076d070e03d81c283f312ec36b416f8d420a2c0b78288810719c404140f58cda03d20eec15f04cd000e0cf800280af107402b418382be1c12090c35f03050306343834881230f3428a8509141d002e19d800a808f02448e4400b841a0db410381f904ea12ac023800b066e0c9c016868703ba03042a8854d1a16331c6908df119f9030633f82dd06ce1a6c1b6866301821b0c112812104db007404980532471048634d812105b203bc076834c844b1a6c25f856f230a196c988900e83bb002c080803903761a2c3ef8227132213b40ee8cc683f308342558207008e002c16e836706da0f7408e82791fc607e412d82f2844706fc5044047866e088c2fc820d040e0db401686630956202c023824b08960a2c13a826d012602f4156822505c20c040908265004e463480e42e187fa0b8214ec09304d30a2c14482c104d9089601c8687093a0c9c0dd82690d11011e10684ab053a0c9c1c5855306da081c1ee880b0cc6089402383e326a60a8a14ec20d064e00b401c81bb0d1609a63ee87e91fc21dc413486210ede1adc69042258cb20bec1eb4129870e112405d8129071d088e19b822507f608341118327005a4b84285422584460834255802d040e14c411283fd09ee0c9c63882ef0b8a00e41c584451f223ec47c38fbf03b60a7402081fd22ea0c1227bc36d0cc60fb4049805305121ce41804225864e00b42958c7084470cdc10684f7095614c4405855306da081c0168c7107ba198c1128223023a0bec7f1853d096e14b4963453da6ae192c9644531840e474c11a844a844b202c1b6820707ba0c9c01683cf07c20b840158fe3044a14ac359852d8d6a4b8a295c50b0a27149428689788a170e2c01c876f1f6113de19b820d0d0e12ac26986c30aa60304328876289a70f542a9849b1cda116c25c90288957134c106c20d15410fa632d83b309b20fa2223c5190a4a25ca1f1c69920f212fc96343d78dae0b7c17981f705c10dde3619354869b403c2b98e5883f308940fc421fa59e4b4201cc039043e0cec51d8991037e0cdc61b421f8bca111c2f1821f243243ec12bc20b14f1087e1a68ca28077126c1eb403981f2087c22382570bc600e42a7837707c600ec1ea8c9c83f309840fc427984f23f6a12bc4ab0bca33342f2925d132e00e422385e31c32179422382571a3112ae22384ab243213c227ac3fb050112ae22383fb0956331c2818ce68957331c9278a3a886f1b04311421f8956179401c844709ea087c21b8ca289eb087c223927f0955087e22384ab193a34e468586290c3a087a255c0f90bca12ac27b43d787ae3862255c4f5088e486425544f58bca13d465144f7999a29049288d1089eb3274278c02d14f110de69c9219270a40d201cc4f1088e13d490c8039086d13d601c8a7889e300e455044ed942a203c510421f9a421ef467341b98cd619b45bc4039807206e4223849b09da0f5469c85e3043e1d8c25d87d2843f01cc10f44ed888e122c27644ef87b210f221dc4bb1cd906e621d80398072111c26981b9043f0f542a987630142398425d84bd0f4e48e20dcc495065202843b181150976017c32583290e060894861821f037109e61308278807300b42238039005a13b6343876489a700b464e43cb89be0f2c38144cd8a2a142465741dd83ba339a1a8d25306a112ae6638d0b24a228ea1d5cb9f075512966068371179109d616f8274888f) (q (ReplayFast.packedGroup 6 0x170412580a30153008496d40a38d5e1164145400d8c9e1a64350802d0416476c30885c1014602a4006824b0515028e12580a28acb082c134455f83be154c1b490bf0aca4a72225c9cf021e2dca184c50f20a505b62af830902d9101e205840725b610149d680270296112a384c7f524451c1600d93a08e070c9c07c46f58a5215e2377d21f03191b8653580d914951b762fb93068db717f49bd46d38b4e17bc33c86d28daf1d4c11382f50c724982368c5f726dd02ae00b80aa873f1d6c3b6839e89ff1a2c3d7866918ed024604884fe8d770a4489f46b78d5a48122b0c0550ac11ace02a83d903d11a066c183d683d307a419382148cef1b3c9d692db08b519ce1c580a88ccb1744808463782be355214cd0eb02ba058414c4531931a24741ba893e854b14c41524635804e1652161c6bd05850bee33182fa880f101c20280b1173116862d0840486f3154c53b412186f2048230ec3df0b85183657481208c17436c17c460984b6327a150c2950c0e0a82114c579045117c613c80d91cd9113e26e83d30e050a7670885b5053908a6114844e84f316ac13c40d98caa03647ed45e9834a42da0b6d2810a1205b2146c54f051a3f6c1e984dc8bbf183487a45d7811e18447a545d385920d621e8c1df0dfe0f4452545ad947e16b459445cf8c0e34822d6c10f199516963dd8a448b4306942ed41f9834a07e22cec2c51545113e308844e8b2b298c1f584e08a8b1b3c2e98460888b154c2a28444893b1274693456b80a208522b2c65906250fb600b802307da4cea017c763005e0282266c4cd0ad5148e98884fc8797354c3cc8d7e8643154c19083ca8a3b268c2c68a8281073f843ae808289e308ac2d8449389262c7219dc2190675124e4c38a3121222e22236c6070bd10e7628880f484b70d6464e42178a96085a0efc4bb04b5027e04f81de854f1a6481480a90d360a9c1ce932684e3012c13843e98b4e124a1dfc5ff077d0d5634c83548207155408142978a960a5c72743cd8a3216321d8c99124ba331a1c3c5650a12148c4bc435989e2048216ccc870a06320a096c3cd0b3d04861d8812d02420fa42ca412d82420ec416c832706b204b4643850d18910d662a7880301850486090859d070d04861d88121025b0f648948e6c824332a419382d90762030c2ce80390d1e1f743d287e50e861f7c3b3875301f2328c53c8c09141211b41cf8bc5226e04b425c83690a9e0f941e985a5012e0d64090438da4520e32236cca3191a4be464340c38a9e030c2d0431186221444286895686230c444be43b188da0ec419882d888db0c9c01c8c8301f2163450443b1990614744b041b187ca06c2094c46d1c9e395c1d881288b4b36048f78540879312dc71a83130791168683486bf096e0f260d283c9023d167619582d88b1b043c44c91c70d110b660058a7923e2151c01682c51b963f5c12885ff05b20d04974832700160d0401c858c85b3002c53c91f11b960b1401685471fae09442ff82d900720c9c1a0858d0b2b312428f8c948b1b1a3c3ef87530b190b66162802d06d6197c1f183932006184416c458fa0ae4d722c6c0f914122d9c84889608b0f23fc6aa403785260e5c01b44a98d5a0a2a223c44718ae14744ab43938d820e4a056c0ad0951160e1d9857e8b032a8c54c851515010b3e96982ce8aff07b46d244998932167a2bad24b199115be2a793208ad7490c66044ff946a286c27f8a248acb338428889888ac3013c134455d89020722055c0ab00e90fa61ec91d485f70bec1f442658056099407684fc876f0edc4a44559a472012c83f809508b602c49104545a0fe116a19dc5e517210c9e193833a86e30dc42bf8b3489ab13542a281cb146915266868c39038a28f22a2c94509aa27d229ec3d526e50cf60058ca6867714f419b833b067a002c4cc81bf148914f619b800b067a3102298c16102ae3b12296c5eb154514ae28d8cd0897f12fc479450b89be38d432592ca86fb142c1be83751745142e59b8373169113de05e923489db480c669437197ca30cc1b88b8e8467211c119837d16762e9a04bc09705050796301822103c9123e2478d2289ab07040df8c308983002c55544bf931607144a243938d320e4a232c65708ca1702221c0bd088512ae06e828a817302e405682cc893b344c2af8cee891f179468e444f811e3f420bcc179245e113a114ccdb04521c442ab8cf088ff06dc27e43f9804e0fe220cc47f09f90f5e24783d7083e104c20c8eda891f0f5c2478415081a3bb2247cee108363eea23fc0bb2129089611285c088973d747fc8ec687af0f5c225840f08223bc2225cee9082e3f1a043cfb1010e4c12224d0b9060a0a447d143b7891e2572044c08925320eda222c55308c10f8e2a7902287bb3bc40aa8f6087af3efc7db841d1db90b2e02983ec818b11d406241718596175c0b88c6c879b11dc2cc43b9890245f21dbc3b70a42141c4bd43b79316143c67143ad83b613041f7438f9c222a748474389a5aa165a15ecceb0a222652109c5250a1a25da0c5ce911fc64bca005c213031627341c780f9057a002c1c4830116e2493c28c803b16bd0e7e3a0818f03190e3e0c58b57139a07145c5438983162d9a164c80515d238cc08a81191c210af60c58b92837b496c5b7418b80160cec0de818b0cda00e407c82d1057a11cc82c81fb0202) (ReplayFast.packedGroup 6 0x215408441f785ca0b8c01085608127008425b809303ee014413441cd808612ac03a40a58532257a017c02f02861a0c1fb84c307f613f419882e7004e073419381230cc20f6499981b7065602942bf41cd805e0cc4193812307aa0f6412d8333193d038e26a84be805f00bc11f832b005e038c0a182e70d064cca071c331005e050c34183f900320c9c00f802709860094132848105ce06dc0718043048e029419983831322074c0a340e3805e0cc40918019003e009c341802504ca4ecc0718019004e0fe42f983ea81c71a0c013801f0032009413281b709020f7c9be80a5066600840888287048a3f7c07185930d8500be19883270246136c1e4916b07ba092401781cd15410f761738327024619841e481430d06130c013832b003e00640128265090208ac19281b7014a406c8b5825104fe2a820a3c3dd02ae051a1c6ca8324ba23f2188c31115590e1e29d83132456137a188c4811ada17d43c8414782c23b220a0c141271e21dc0a341078e56041c4e2810b1349051e0a3929a828312dc71f814109f90b660d2812308064c1c25b8418828f006400e91ff028d087696d83d6822b0874188811519ce0c0464341158a1a045410e831105b231c4624834d14dd0b662698c9d114e0a7453c421d85b2140c10e8cc685b3339c10ed2e5022a0c4401d82d8822b13341938039070e04041c681150a1213fc0fd83091a1504561888115116a087467344ff8cd6182c07c438789fe0e1c64a44ff8a3e142462e80a1190d0e1e050838c86230e1c18892e10a2613fc2da851110220a7447e45b5916a0a74546431199ce14444c842bd857a0f6418844ff92a6144462e418d831a2f82232ccc51991097e12f898e8893445c5f043f1868e25ba0f9c33701f1061e72781f30c6a061a017cdcb0096048c017804287c701441864349864e0d221e8c2190d150f1e01c868a861b03cc27243098dfe0d6217ec4b50ac6177c18441898312410a10ac6750429073e0ce81ce853b0f642f8424d8cc20f8a121c415053904868b581208273201409c421b900a0f420f2c61103c9083e0ed844883c70bf423240fb967a38d2009cb5f18e20ccc0098c7901f629bc01683df0782086427f87df044e1d4c629905113fd03ee537820b06b231e2009cc7116be086c2d392a30666465430880fb0b86078c11e8c710b4e004c1278ecf1dc63b4435d80410e6e1c541e383a907e23b9a009c0cd00263e347be804100ca1b9438a83c707520fc47c740138522083c7c2803500264d8a107c033049a1aea0f1c5e318e2169c125824f047a3e0476b8f8b03c61f3c3ce84ff18f1078e117863081f7169c30891950b52192419985d705c61a6c32f820b041e16d407d832b047e08c47d28329043200ac63e8c011a4a19bc868830d048503ee3089195048a08c4538821909fe3f047798f930fbe00d49b182910ea61b8c0f180fa843731c42e082472065004e37186e5215a1c5410d8013078d175e1998c7b18f227fc2eb8bba8c1b07ec080916b0c19175e01c92eb243a07ec080810f22d6183462945698416028c1ac449b84321eba1c4c3cd1981079e1ea8d39093639b431181e709720e24860448d9e923e847788f25091a3ec209cc553027112360c9856888fb08641da847d1a4a042c12f447d843233221cec5e518ba123423e839d15d5172e8f886c28b7f11cc07c45b381e6195485242558972150412a9267245516ae33c86d08b470f642a787ff00a203ca260c2ff233d11ae19884c08897112c55d43838cbe11aa084c1df0705041e08481071565151e1b383df0aa604640ef834d0a4f48e404a923f08891166025922a868b16fc1a2445793420c9c52a8a81085e043c9068e290a322a245368aa50cce0fec54f85e522020cc452e442f864e0ec407c43e98246367210ac5a30b9500a6014801d04290ed637c8b2685bb033421742a98aaa13f20e8c1732221040e08181d1255502be05782a90a4d073e06881ce859300e463c429d806a06b212fc5e5132503ce091811f01e61372114c327023d07a613b81e8844b36a46d386ae8153082c1ac40a3841608942e1802d091602a432f800d041608942e180a30c2e1e0c10582250b86197c00686af0a9a20e430b80a3045a0d1c114422d8662002a114c20b0c3a00b41da91db0916175a051c36b058a028a112c48b041600b4193800d0cbe17f422c822d044a0dac8ec86af0c2e044441c80930a9a384411483e904bd089601684590b6616a424582dd005a11642d985a90916151c112820b08ae0b2411684590b5617f4245802d001a185c41c829d0baf0fa4114d1cd0451089632f8e030a9a00341b486170416115c164802d0bfa08b422c85b30cae122c2eb82252399175e1148225844a0cc409f8d1a88af00b422c85b30b52122c22b8551266d115e01684590b6616a424584570a8f1ab499b4457845a17f4245802d064e0034088825f82461de44a785d6845b11642d5848b041600b43508021107208b414e825f07f2002a12fc5ab058a151c98583a4845b082c3508021001a044430b865f0d5e11642d985ab0bfa122c01683270e1e47642a3845704be093c195822d0682048c4a791251e6e3cd47608f451e821044117470f8d420084105883908b2122c016800b04960a2c04983f91c211a86016848b08b216a420244598916082c016800d0cbe))))) (q (q (q (ReplayFast.packedGroup 6 0xd042354007848e001a017c36524e5001e12282ff034a357c003802f02460ef48198e5700f6169c3e980ab14f101ee2d382450d02041404481710af20b247e7402f85fe048c10583df14f1001e17f81230b460914123807d00fe0f7c017800700f501fe17f81230a9e0f8a017c05105fe047c2db81230cc20914123800725de01f4017807f0d0a08642f38d2480ff0bfc09185a3048e0f7c03e802f12a60e74625407d85fe048c0d285a3048a091c00386fb040e298417f8123048e0694122800700a2169c382816f06f60dfc17f934d0245001e1188006805f0bfc09185a3005e09142a7870502de01447ed86611abe1bec0d280f3077a16dc03e82071d1a0d241bf912707360e84118812d028e021c2aa85430c0a258c8f382bc80fb0bfc09185a3005e153c1de85a100f70bfc091854f0cc2030c1a4902314f1001e323864f0b761ad401c85e1011e001a03cc3df0b8640cc10682550ab101de03f8079072a002c03b807b00fa233446c849b0fbe1d4c3b3835310fe1a6c171811110a20c9c07c818d106e22ac0e2809314d6232445980d9053a3a34053889b08da2342088c07f119a0d64105885080f301fc0888079078d044603f86670cda04444384079919a214438187df0e3a01ec03c88371bf6065408088ab027222920c6c07b0e3a01e407c8dfb106d0446195889080ff0734088807f10890446088807f03da06fc4004111902a01fe0d588d5039a01ec03f807903e2230c41e8897022222b46f487b50e4606fc6fd8813067e219a088c8d503d607c446586bd107a06ac461818d00f601fc03c854f022222dc25a85350f6a1c8c0ca8101038507c60f581ab11aa073403d807f106e07c444688b903ea33040fb871f0e361d843d685370a6614d48d988af0aaa18cc31c867b012613f4436812b1c7107de0f581f1106e01ec03c81ab032a04040fa8cc1118e04e445041f59172073444688d500f601fc03c8de90f6a1c8c0df8dfb101a0cfc07c41f191aa1af40d581f100f601fc45f8de90a6622ac2aa86ec83e323343da876d11aa1af40c681cd00f601f4448835310fe0da430b88a4835706ac46c41ed868e23520d5c1ab03d720dc0e281cd112106ae0e681eb11aa063403d807900fa20dc43f889111920d4c1b981ab0ed61db445987210ff619c435c8555114a0b0c07c8dfb068a22aa0f5c8a5039a22442a688d5031a0da47f88837038a23220e1c54f269a1ac48cd859b1fea166429d81c283cb042c660409988a202620e6c34311a906368b18dde831736746cb86271b5505be00b827a8167063407c40098012024c069833c80130db481480930156062c1b69069016607342b9800900421afc0ef808101fe157c2b881b10a9e002c59f81e502de0c541a4416f8cfe1afc83484b70cc24bbc120827f02dd07360c5828508aa165a059c0930362062c010854f0cc2117c2c8800b016506c634d86728167153c0c5845f06da1afc14280ab012600843f585992356485434e81b1010a02cc05a8d43103d06c60c581df0156024c25b8661021200ac1c58b3f03ca19fc0f681f48317062c14285490126002a0c5c18b015638fc1d783eb00aa18220c5c0ab087d05be0498021096e198433f84c505da07ac1d14111804204440558e090899050e68580c59322070451d40ab815634e421e8c9c815734e41ec8c9c805700ac17593c4812712dc3418093050e0314198801f015601540a1864f03ee0e120a1c01f01260a1c062833101561a0c25b866107f6160a055cd7d1c7e1a7c84783fb02dd007e00f8331018a0a1c19980930d0612dc330832b0156423c1dd857e81570c9c0618247005e0864071402f848a16ea00fc0c5041208ac04980ab031606c400f81cd005e1984341809302860c942a9839b050a008408883330d85073604980ab0cc21a0c0c58021022206c41158143064a154c1cd833320d21b0a0d8c0ab0316154c049833105462154114906881571a7c25b83fd07fe1374198802103620ca40558869049616ea0d8c327231a1a640d891a1096e031434f92650c9e024c3418385040209920d8c4b7018a1a7c9328331036241a2062c331018a34e40c5c287193905be193829e818b0cac0629069066605bc2a9825b01c505be25b84df018b0a1c0498683004212dc330883904da031400d801d00960a2c134816f24e216c42ec83ff064a0b1c1a740c5850e024c34184b70cc20a9c84782ad018a07c427840c5855a0a9c1368021039a062c1678093211e0a1c2d884b70cc2406c14280c507ae31c2062c0c504a10b3e1368093054e423c15685af02090ab604982a70d0619846cc42a784da062c25b82da8317008441c8287012612dc7f783af09024c1c1f5802f0d3a1a64153918d05060ab48d081b7059d00be25b8661005e062a136c26d00a607da16dc69f09b907d60fa834a84db0a1c1998e5705b618242a9826c85b7050c114428789de00341998021096e082c14383e50d7e0b6c70484e30096172a16dc3330d4a154c2b48ca6850f008410588390126003484785a9096e0e0c1fc838e83ef0c9c0d8c02f023d024e32b81b123c20b6c17182e505ce06c464e85532676024c229811f228d06c60fb82e505ce0a1c040802b079e194c0d88c9c850f07dc17382db050e41a4198811e850f0b941738287193a0b9417180210ac90a1e25b8d390aa6) (ReplayFast.packedGroup 6 0x19141398361063e09f409f8661003a198c09383a70cee17140e98e371b3637742ee80e908ba386a04ac0dd00da1b3c354822d0a8a221404a845a83a70374354806d045a1514442865f0cba09a411c81d31d0109a606e86a900da08b433b86410c7a0042116c24b0cbe198406e83e7029a004a0c6c4131aa5025606e806d272e004c04a814d81c2051620f84151d01038673d84171d45025603680dd14c2007407086a9200e02542a2413f806a00cc6fe4137849609246ac412d8d56197c11f8839109d03ae1a8857481bb092c32f86610cc601bc12480dd0246242c69681611b41037633186a90cbe1aac351866101ba048c485822481bb19744cc865f04321f6416288fa8173063c6f540af8cbe197468f408f811e3aaa037c341045a01bc32f86a30cba188c64f406f86620d0432f865d00161522036c0af065601b41ff80af0c8a1aac05c806f029902e6057834100da0fec05c93e70cba19844a7826881730924036865d0cc20fec00993e701d6253c749841d1aa502d601f8d8a815f092c03683fb016a01b441f80b9015e0b3406e812d002604dc74c8d5908363a8a09bc0130cbe197429640af8c8218f405e80ae825b02e441f86410c7a038409b9301059902d605a806d049608fc12487d907fa0fec0c683ff04fe4f9c075813f0026197c33083d7059605a2071c65d0cc2305c1ba8cd4816b02d40a2806d0c7a1914321822b08fe14e205ac06d0c8218f407180b5017a092c05740e380da19841fd801301c60864096891903ea09a61258ea2825b1aa432f866101c21c1c05b83ed094d038e036833107f61aa432f86a30cc2038c09685990b3e038425383ed0ded038e32e80e280db092c03642658cbe197464f40f78cbe19841d5406fa636205a036c65f0cba09b42ce826d00da1974308808f1d5d01b6036865d04da3494134865f0c7a191435586430442123c03782350fb20fdc802828504fe04fc27e93190aee46845ac8e170b9239d2037c0f705820b1c03682690c7a19143218265017e051403788d323424cb2132c65f0cba0fdc11040f78cbe19741368aa280db09b4134865f0cba190c07b822104ca1f6417b8285058e0b0403642858cbe197455142658cba09b4692865f01ee123c337822104d20ae432286ab27ce0cc49e483f71d4e459413f835b09f62d648688a6881ef139c35486ab0d46099411a8e2b03b60a140a8833127ce3a8c753803f1ce2089407b81631b990a1627386a90d561a8c1408225007e3a8a140c6610cc6048a137c331085d09b601c86111d5e197c68c865f0b9d09a632f88ce84cb08fc70542559d323564009857d08223a020c6c6ab107220fa041c37505a212c417a87510eb2020c3a384ce8027004c0c6834317fe31ec5af8255031a0994536938703f609a41938a4c84d30844310892c84cb09540168c7084ab095463a40d98a9e036212ac2550686063212ac703002629bc12a8753031a31246388b5f13fe481c9ae83df18a509563fa801318f62d7c8988bfe80270c0c0098702831b31e412a8a6f0e0631c4624800d031a002a12ec4730c1a441a12aca6f18e231e4193889d18d231244ff82550dc2314a068d13101a1025e1308205012d095692880f8848303e41c48a308453091412785bc829f09740a7407d864e01f452741f58a3207d2106c32714a100563988014840f2e6c67785a51ce5080e8db856b000107de54d8515150507ae01c825b03f611cc5c941ab889203e2068d223237211c41ba82d10ee21d6c36f839924aa40c4068819f03d506760ce8293039e1c640d5400d8aa200348af41f1843207c408a868e83e307c404982190f5e2a940f880d303e2024c10c87af14f907d628f8cc083e307c41e8866904321a3c3d781f5199e146463b80a71a3907d610c868f0f5e0fec198844683e30f4433482190f5e2aa410c868f0f5e2a1c28c83fb14e501de03b8490800701dc00141ed80ee44aa0f5c07721bd073603b9026838701dc36241ab80ee18fa0cac0771cb9005603b801480d71214035418d8606004a040c081091905268be80bb0291036606c844f09bd05c665b8a2902234944087826e81e733dc51592511971030e52d899f08e6441c08781fb020229fc0508358814f082c09040998112342404c8c65014e027c68040a78132319468080a7065e3242053c0891a12029c1a38984814f02246848cfb197a34041938b1b014e2e1c168810b0a2e47b41e092071525029e0448d09022234040448d090cfa026463283350bf626149b780c28113022454b809918ca34040538cbd01e628bc928832f19f505be087925105f206a486d40f381523402053cd011922026463288c507b209e406c8762813303cc0538a9701320c9c58d8a2f249e32f40798d010416174a079c327163602644c280f31a1205bc6148a2f02e21a3c3ef875321220cac5c3417181e617ac684416f930a06fc5174111868630a2079c98501e633ec0e08a2e81e703cc2d5833319ba261404c8b870262101a079c98501e63402082c10b0dad03ce1a18c290bfa4dec061c1cb19f502666808099130a1494290850f1a1233ec36d8cdc81330264053c3471a11026668088c50a32147c2868cbd19f6337418486bf04060a32044c3271635021e35186ab074a1f6203fc04d01310186364806080fb448c52c407b850233a2003c20b000e)) (q (ReplayFast.packedGroup 6 0x3c02f865f0852004c2ea85d108ea1714330806300da129c1f380db00ee01fe0088d41082a392a036c01300521714008865f0cc201b46a08e5f1c26105485c8e4b215a11541d782cb0dc635c431b8d9680db00a400985c50d52197c330806d0a8a139c1fe803f00020b2c03bc077082a34ec1d68d288003363c1d6800080ef386c1d68d7680db004c131888500da386c20a8d3a80db17140ed83ef0e6e42b488586e300ce35246ae806b85e2352a033c65d0cc24f0c292852a80c70044014800f00be10a42e885d50b8a354c72a8e6b1d4a389402c80cd052642e41d6873721e641f46bf910b04c622147448e7b075211bc22081cd032a01dc2948e9f032e371c27c914080c3004c33081f51509017e0088d591cb6382c7388ea3019a00cc01b840b0942019201bc4750d521aac3518013028a45f405784e700a600fc112403585ba3902014c0110052396c6ac800f019a3fec7408027006e1bac3638034806f019412180e0806b004472d826b1ce100a632f865d0852180a013c13f1a92010469b400f81ba00a401c803506620d04013865d0cc2003c0718b72801f00d4013800f006e0cc41a0865d0cc2198c4db844b06ea292201bc331068219743308663021e26dc22583751661009e118800f006a054401483290bc603a4205803700d601b4366833100c6009c27383f309f204f401f805f1d3e38940cf80111caa0334018805d00ce1b8c1488061205635fc03f8e88804f1f4c01392a880c7018c731406d82a20044320863d07f617841988e8700da391c7318e6b1bb203340c781dc80db3a1c20586a90d46197433081b3056a026c24c80db01724ea4048406b8652178c354865f0c8218f4351865d0cc235246a28d53063606cc265803f08ca139c2f08e87056a34cc24c818f0121018e2658e6a806f003c01a810102d1003e32e80290cbe01ac11886cd0cc60ed401a815101d2102c0fd801100da023c06584f909ce00dc7238d451c2e39ac7318dbd019a18643c584c903360c2c0cc86e305a2489400790ad0ea20fbc2e3863a806f197432f823102d2014419886cd0cc60ed40a880110c8a1aac33084c1239e03941ae818101da03ac07f81251b7237041cb803724a2018a092c65d0cbe0c1c19d8b9481ff00447098e251b6603340cc40ed802203b2065c5e30cc619843e98027038e032a076cd411a76068469740eb802203ac6dc83811c2503ae30c86e90e32073a065d1d7036a20a2047c035005201ac19480e901961aa432f86410c7a1914351865d0c8616649c28355007218440bc808e81971aa432f863d0d46190c1f984fd0b32058c09e8da11b46017c2c48a9880db00a4035803501d201b40db80cb0bc619843e98027098220a2065c035005203a41f984f902d201440db833106820ca435580cb01de03fa065c3290cbe017c550406d806a1974014865f00d60ca407486a90c7a1a8c33086430b3201b41f984fd027a058c02f85811b4101b601a80290662178c07486610cc61f4c01392a9038e05a2035c03502a200a419485e301d20044354865f0c8218f4351865d0cc20fec11885e100da058c0768d411caa36e470980cb22ae391c035859901d501ae35486a3056a06dc24c806a81db18ac01440b9879635fc0c88de280db17140a880110cbe198c6968d971b36363c6e982910dc61b9485686f121320c146c981d900da36bc101406d84ee161c00040638cbe19740668dd30dd61b1c15f8293051e1bbc5f44035806a1984331808d0246368201ac02901d2197c3308663006a0a044858d2c806b058432f865d0cc2097c27a8998805303a420581fb00221aa435586a30cba1984331842927d2356472d8ea3006a00a411293630dc642ec031812501da03bc6e68deb02b21c2c2df899880c70d0485d90ad00c6004472d81631b9a08c4715878b060603340a891571ce2066c14880590cc201b409a80e5098101b627384eb270a3aa474787c31bca3aba031c0111cb6058c6e682311c561e2c18180cd02a2455c73882910c8218f42e285e1060a003c3c6834109d61f0c754402981d210a46ac80111cb603349f480351d46102c32f86410c7a198c0af803f00c6139c37190ad00da00a411887d31c5617842e29099055e3902036c12d01d2102c2148d5927d200d40088e5b019a3a8c0af80630dca1c5401f84e7099601b43e983a7078901b600884291d4600fc27393e9099604046ac8e5b019a00d420585c507ea04dc0c181690022396c0368e87017104de355801110d2039402f412d81d210a47518d5902be4fa4265865f0cc225aa036c66106060cb418e831b00da30541cb8e1681d3091c00980e9029a3562074c0e90026049e20b818c81d3091c0098d49028a39ea06ec055015f197c33084230f8901b6148873526c5004606e806d0022092400980e9015e120c8be818d1a9103a60088136815f092405780110072092c6ac40af815e037403686a90cee0992057c24b0c8218f42f08011046e02566ac8039015d004606e806d0d52190431e822d0cee025411a8010812b037400980e9082e01b436786a9045a1514442845b14c2009c3218095025a11d413f864504e60d8418f827d027e198400e8663024e0e9c33b85c50d561a8c33285dd1c5608946f5835f1c8103a606e806d0d9e1aa41168545110a116c53080270c860254096847504fe) (q (ReplayFast.packedGroup 6 0x3a4a013c24f0001003e32e8027001e2664001865f0cc23324282807b07f61842007c06f0007000435486ab0d46004c0148167049e000c6d082250826003c6cd4003804e4f6c014800100660044355803105160d0411d80d710d205940a88013004e1aa432f86a30cba000c72a8dc71c4a06847358bf10b321522019c245000100c601382848053009c000824500860044355828b0509009e33086050cc6009c2aa80290066479c14a806f006100ce018802700020044194821900e22fc403980868063004c2f58029002600c4000824f1d4500c6286803e805300a400980010d521aac3518037049e17ac112402980de00dc6d0865f0cc200a427a93d8805300dc00086a90d561a8c2168224804f0004013842b006e009c01486610c0a00443318031006600d472a8e9f1d26035423491c5198203e40bf810f106628dc0ce8fe4806b198426587ed198100ce01b800100e603dc6d040318cc200cc3f68cc1006a00c46cd4037800219843318167024500d62138000806700040088e551d2639ec219862f1d45009e01486610002197c00981f5004e00cc9f08e7a806719840fa865f0cc63a4c8e2840f0481009e013800080531aa43518598804f037c23c400f8002197c33093e08007140401f4001804e18b40078029006e00040018011006a15ec0a891790dd61b1c0138d891c41000e01480130022003c02682510bf200dc00080350af605448bc86e50daa1b8c02c8027000600cc0ff81db0c5a3882001c2bb1c020e5c313800300c101360008027048e18ac3168e98806f000401b8281011a367201bc62d004d00d601380010c5a353a014c027001e004432f865d081600a469d80351a9200dc1288d370c0617141d688851a5100de205865f0cc200a401a8d49075e497a01ac0010052353c2068d528053000401480350c263a4a01ac0290816197c33083e70002003c71080270d520ebc442925f162235ec70085c5075900a6013800f082210740148e2b1c360d5c3138e2c805300a412380568053009c20d840b001e004432f865d04a2180c70285c50836104420587db0e6e1bc473d80c7110a35fa013c00f0002004432f865d0cc239446a08e130af6009c37190ad0052102c208841d1c96396c07883570c0637d44ce938a805300d400080111a82003c70980290cc2198c091833102020044728857b0d52197c351865d0682058c72a8db90b3e455c0cd8069073203e43bd87530a92410c0de40358022365c01a803727a100d600880351ae2365c32f86610326285201ac0111b2e00d49e840378062395201ac0111a820004728857b004e1b8c856800f1c26197c01a85e304a201342f2909903d238c201ac0111cb6091c1178df48063140c01f4029802200a46cb815f1ca900a60a88280804f00443308663004e01948bc803102a200d2013c01108363952007c0110002003c32f865d004e08f474c82310d561984331802905063f5c198847d07d100d60918d96804f08f41188011004e003c32f865d0cc2198c01a8fd706320cc418e803708fa18bc00886610912365a01bc011000215ec72d8e0b1ce237340198293034e189c757861504aa3a3c205846703d900d611e8011001e1aac11882830052004472d86270c223aba013c23d0129003e013800f000217542ee8e990c4e3aba013c00f0022175472d400f8022003c00086291ca1003e00086250c5e177474d40018022003c00085e3004e350412880350bba18946ae4035801e004400085e3004e35041288625006a3572013c0010bc600dc029800f004e00440318e5500be1bac399825100ce197401c8d250022197c247861b0c0e397a033c40b0b8a00e42f640638c560002030ce0d1bf2326c7034053884600de000800f0026014c093806108aa00da030cd49083e39ea029c001001e11d425380db006f0044355828b0053197c32e8028806b0acc6e2402980722a8a000c0290002197c24a8c9c8053000401484291d4500a602980370002102c014800f002210a42118e5b1c16009c06680650dc61b9485d90ad0de21f6c71580350562382c0088e5b0d5607bc03080db0516361437e808b032237aa030c08504b235940d78ea91b9a051c0bd8dea80a700dc000840b001e004435486ab0d461714214842327d2396c01380cd00ca1b9438a805308120e9c0309365044901863308663038d014e000840b001e108c01380370852004472d80cd00ca1b9436a86e321761cfc2e2802909ce1aa435586a3007e089470580111cb60dbc18c82511fae118c3738e4103b23734147913b02b215b46b381fc806f356421480018052003c008865f0cba00dc30185c50002350469b80531a9217442ea8d5d1a761f6c1d687371a52442c131806a80a734dc6a980111a821aa432f86ab0cc20f9c22a83ed051634a403080c7092e127c37993e321e602fc3ed82b11a750006007801308ea000470284151bfa45f405784e700a602d2000c65f0cba00dc00886030b8a17542e8847500c6019c8be80af110a139c029803f0002365a033c0130cbe197401b86030b8a17442ea8063082a01fc70d87db215a1b8c0334063802239547528e25041e0eb439b8d7f2216098c4428e8905e239ea01bcd59006e3a8a02fc40b035900a6007865f0cc211d402f8429002600a469b8e05082a37f48be83af0596139c05a40298052) (ReplayFast.packedGroup 6 0x154c1938595053612f414490c304a6052429c836f053203e454589328083002c198806c8077002c036803707c21a9c0238011066201d201cc00b0aa60044036801f0ced00de005806d0022007c2a986cf08b6077c53040338972003a013c21b0015001e00580070656009a003c007001600440538a78800f00cc003869b00160934019800b0656009c0558341001601b419381bb043e1a343ef8753092601cc4af4033865600da003c32b0016009c01c80330016048434380071c8500ce01c80330016009c08a812103f601b403e4039806600de005806d14ed00ce195800b006e01b4193825b03f601aa005c03b00e2029c0198039002601dc29283270016048c016861109da3d2a01cc00b064e4492019c03b00e2029c00980770a4a082c01987df044e1d4c01c870302160f3402982f505aa18e416b84d100820f0c0ff872d106a070a03bc00b12de00ec03880a70072004c0058703079a23c2038c7030762002e01d8071068209bc0054071866200da01dc703007607dc038403b9506115c3818a79071a00ec009851900e21c0a01bc0a7006d01ce0e08a0680e300e428e406f8d02004a036c011004d01ae01c8af719424bac5f340698a7e003a033d189001d0196181837d0949011e023825a80af154402b403383e200ca000c001061d018e000839280c3000480d405f80020aaa02cc0011c05015e000902280a300041d9404b8002196a008c327002100be6b38be0802300441a38056805318043e94011864e00bc02c8d3909a600a40dc8e610022087c193800f07aa154c0bc868d0fbe1d4c3d4806080530c9c014802f80220f542a984dd0b660282014c4d30022017c4cc4011805e016426983d5014204640148445087200442a984dd095e0404730800f1a72086c0bc852f0f621d5491e402f8142046c014821b14a900a62a983d526760c8413c80a10202046c26980591a72347c08a802921fe03e2008ce6107aa00bc05080111cda077c09d82e9097a0144138402f9cc201641ea8553267600bc031804b0692028419082e91545012e193804a80a304742a9933b05e60ba4293404b8aa6018c01783d500ca02841868051009647c455140658aa60f5499d8e6101420c841748aaa80c7398469c8579064e018c1ea843c80c748642a98d39077e17fc03c81e0805f00042a98059005e4274005402f80b234e40dd855307aa4cec730800f0d86045401c86890fbe1d4c3d4802f02f2018c03080a106420ba455040638672050a017ce6106020c9c1b3855307aa4cec38281f92472012c22c82eb087a00ba030c21f092612b4243845b087214bc7ea8639161a28849ac897680bf34340e08a3c80b30cc4193805787aa154c02b80190619015e19380a10aa60f5408f804b0a7a4904230405382160324878404d834a15ba01bc20b0065009e01b821b004d00fe2a28475252900de0198257004d00ce01383090016009c1ac8013006600dc0fa800d150500de1938033001603e45b88a1901ea0d044b740338072004c28c800b064e03e42c689cd220e0d04884402b8a9a003a013c00b004e2a82014cb97171205b45bc4027804e07cc19b8341246e00a482780c50fbe1d4c2494029972e28fc07a8994804f1b041b581f3066e00e40148b9705a219b4239905903f604042d6802704b500a600080390d820dac0f98337147607ac0188fed0726003c01487af220e1f7c3a9876703a204048cd814e805300040f98a3b06d607ac1c9800f0aa2408c8b186c1006200e45a081730d96093c6f640258a42004a007c02500520d1c0078a948053003c01980290d7a3412014c00f005233fc00780a3191d00a61a38025806e260a007ccfd004a28ac0078cb904321c0c019924f02de14640fd8013065e096a012c0290015003e19380f9006616140d48037001e23a451485d303f600e434587df0ea60be408086b107be2812007c00f004a1c34012825b040a00dc019895b113e0362012ca75006e0c0447c400f9522003c01b8981117a322c19182e503e21fa40148c23004a2f641cf8088804b0c8c012801b03be0b84130802b06c202840c34037945606fc0148c24806b06fc60a400f8052003c5c04033806a00cc5158029184206fc0674035945600a40e28c24806700a4019800b1a0900ce01983331a0900ce67b8327152603e404c816d19b2024c07940318002183a014c32b0686341419380f9006200a40548033006200a400680f2806700c401480390e1a096c0fd832715e611cc5b04031864e00a4018803314a2296c4cf8a7f05a2044453a85eb086e004a019c033002617ac10681f514b6267c2c78a7e806700e4061820c806300a4193803914b60974528402997022a4401c836b064e2c54168809902e211cc88381fb0202096c2a98e3519ae05b467986c1004f3fb48cd401183ce0282007c3030015000e21392da80030004007842b001e000403986610cc6048c000800f00e6197433086a30052000c27381330d52167a001c0290006004401f818a801f000c000865f0c8218f432e8027001e00c4110400f8002003c2b3802900061aa4320863d0d561a8c112803f09ce00c49d6400f80060004320863d004e003c018c23b0bc100a601380111caa000c75286251d45003e00180110cbe19741108eaf1cb6189c74c400380060004008800f004e3954751842b0c5e)))) (q (q (ReplayFast.packedGroup 6 0x166205acd1500fa0dd45c4406180c202d45b440cb8aae158c68a40c9811a026a02fc00b09ba120432c84f300bd031e24080658016008c20487e304cd01860308064800f0c4400340c58da6001a061c0610a6103060308a66817f018460340bd80c213da05cc06106e102de0308232816b01841be40b180c2030204fc09f000d016e030805a815f018407e400580c20012055d37b000d02a68328006814f4a2400340a580c23962050d207000d0276380800681371a5c00340998d2a001a04bc6bd000d0256349800681271a4400340918cfa001a047c67b000d023633c80068117018461b408980c22d5a043c061183902160308c1481030184602407f80c20e2a03ec061185501ee030894080f301845a9407780c2299203acceb0ab6337a039c061088501c60518960806b00d450a406f806a2712036c03511cd01a60308c34803f02ec05880bd08ee007a02ac023077201a2027c00b00464b6c13a4035806a013a028c347000d013e1f88006806b018401a40498666001a01dc601000d00e62fe80068053079407c401fa196008200ec01d008200ec76f401d9dd600e47dc401b80364bd44c6401b8ac6007200cc00b26fe41ec26f400b800e1a942a9854f00161a5c325801b003e006453b401f800e1a9400586970c96006c2a98023003e01b404f8a76803f001c352800b0d2e192c2a986490452006c53b401d8ab625d2005c0070c02001c2fe800a802f17dc003400b86f2005c00584bb0046007200bc55309ae05f49c78877002e04ba00dc0170016001c26d855300460d1c00d86010bfa093c02880a48037154c00386a50d2e192423d8c9c8017001c01184dd26ae1a9419383470bd2006c00e86970cf2002c6e586b6803b001c30085f70809006e0038245048e1a5c33c800a8033001c04f84a2802f001c011801d06261a9400b870107b613840228028802f001c18986a5003a008c00b84e1008a298420285f700d9005e189854f0036005c00c801f09460c4c02a804f095201243528023049601b600386970cf20032028c0070aa61a7c1f5938f02960c9c33e831700a101ae0df8a1e80d31b3c01040578ce21ae42aa856300cd0086019802080971b3c22d803f807e128a011c007068e008c71a86a501f64ae42fb804a8047008c02b806900d610fa034c34700ae0c9c33d80691afa0b64352858a80d7077c035834706861e0a035c67b00ae1af49b786dd0dd9015e011810c809743b471f80230cf601a40a0402380d601b40118e3501f638fc3568d6b07ca0f4c2dc80b725fd008e036806b01a6027c33d834300d212dc08e811700ae187c02582df03c6008c80c406d80d60d1c04f867b00d20b642fe80fa80d70d1c069809f0cf646bc2f785a707fa1a7407d90a5206616f417d827b03a901a6199806b01a601a2035c09300e1014602885e880d30ccc049806c80c703bc9cd40618686001a02bd24903610086010806880a70404026c0330042137a009c4210025011e208801280831074009403b881e004a01cc417002500de28d8012805f107c00940278a0e004a007c541001d00862a5800e803f154c084400d843a004a005c7d300dd002601780f8800f001c01b80570016003401d800900420dda006c06b0016018c0068671004e007c01c83730d721fec1cf8702803f015c003854b097200dc00f800b008e0164361832700a601340208a4b070e085a029c36900a5009e2738057000e152c25c8037003e011c2aa8073004e0da402080538602036418980968083015c0038327052d009e02b80070aaa46240b58703001a002c031803906e6001c00f803700ae359c0208128800f00340078057001600dc02980090076011c00f829d0026018403a82fd000e151c0134061806e00b400f40538016018c02981c500d5015e01b806100ee015c0058063001a0dd400f807900d61d549ae870280f300343fb9013005a01d203bc06b0016018c0df8331000f001c4cc4075800e3492039c007093901c60038a7a80db001c551406b800e2912031c007188101860038cd080af001c5cd4053800e344a023c00711ad00ee0038cee8073001c5f7400d800e349a005c007006e002c6898007004e003468f400b800e00e45f7803b0b0a002a01cc0070076003c01c8cd109660184693869b006e009c02b91f91a260c9c07c805306060dac46b90430312081c3a891dd008e196432686571a3e0fcc8f581d68073001c34d8037004e015c6898a451a3e0d3401c4061800e329c003832701f200dc0208d1e80a7001c1958b9a808f1eb47f0928b2091010600381010272169201dc007148a001c01b836b00c6344c1a08039800e07044cc4037800e2aaa013c007194d007e0038d1e8017001c689800f1a4e29141698b9b03820cc44cc40078016007c10d800714f1007e5508007800e061412d4007800e082c0058011002601b400f80410426082410082190606154c1938231047e091c12293051ab60274040829a800f002c03683310016154c01c8037004e001c2cf87728073002c0ef806d0022007c5304037801601b401c822b100e00dc1f083cf153a1a7401382190022007c009832700760104109804709b2356c29c836f00a6001c15c824b0db2051c4a04053845601841284047801601b4008801f100e00dc1f083cf153a00e411580410076009c0f887df0ece) (ReplayFast.packedGroup 5 0x88c003cc8919d6028c54740058396088c672400380da000600d80050192001c000800b0012137401180028003013c0068009000a008c00584df0022072405d8063000a006c04d8091017a02ec32680090016137400080a506c601cc35980ca8023006400d8005013619340488011013e000405680a515410066004800b09be004400680ef015a4e6a006c023001a4e14010400d800a008c032801f001a0014011855c8013001400d80a6800b00ec00b804e8003012400080050036027406340058002002403f8023003a054400c80251f560014152402580020044030401d8002002403f802d00823eaa002c00b003610d421892df0135000600d802f000200242c2800500fe008c02a86f5003a3eaa002c00100aa093c0048023016e009c2ab85850dea00947a38eef02b600140b48e871eee063c02d40258012008c05b80272702093c7af8eef02aa00b2000c095001600242c2807f0046137432886590066093c37a8025016e009c2ab8eef1f7a011c0008fc4804b00047d54009801202e4003c54f000e0092016c0510009002601680090a9e001a016c0250013008c0048087064e03e45f0803f00d600b201fcce516ee021c67692e700a2033c4ba4009801200fc020c4290016006c04d864b0846137201fc009003a006c017c09b011a013a00ec023012a002c00e84dd0ca21964000401d80464e5a003c0cd0036008c9cb843b000d0026381802517c201fc26382ef25da00740178009007e05cc0ba81771a2a158c02b8faf1f5a1fd43a981ab016600f40ae8113072100fe7b78f7126b6158c27484eb0ed240f45c740098016009400d802302d6002408085db09ca137c0539325084a02ec200402f804a019c026816b02020022012c01b2699007601186f50aaa0bbc68a86710d721fd43a980530165006e00d8011013e3272004cfab0011006e028801b008608ec01183270d4a02640278545018a142c022843f0619006e028804f018a00fc01280230092006434e809701261b3c00e83b700360ee402f401b8132025c011802100363f2c7e2802f1dd50076352869d0132025c04980230532051c21f84dd00be00cc03a801c804b00fc024804f018a008c0288019064e1a9c3528099012e077c02583e122fa01545568545017a030c4c88299054a116494e80b9016e00942ab8eef00823f12061c1470206006c0618fb280971a9404b804a807f008c3528097007d031604c8023013e43ec99780c4805b008c02888f7004600b44bb40cf85a21fd43fb87530ec20bd40a98e3a8197012401d9000806300c452e40a586d20292058c295020e0dd405880f880eb032c03a40cd812e)) (q (ReplayFast.packedGroup 4 0x1d4c3b0877f208638ec01e80e703fe005439682150345000e028800511fa000c0038005012e01c2003c005015e2622001c005064e001c024800301f2043c4ca807b123e07140418987015625da003c8ed000b0c9c0248001000a054414a8001000e03e4002810b010a00240a9815b02ba002c06792231c7603443b087890efa0e6431286270025002600080f9000a042c0428009039600a2004c00102a203e4002810b010a02a400580cf0542488a003c00102a202c4002c703000e00140248088800f00140e58007001200140248a5e80130024002800f009206fc4e3400f801e0014024809710e62d9c2a880a300b22d02007c0050092002e000806e801302ac0e58005000f01245c540058002001c002808505a247b41e080c10142022a003c001000a021428280370a2e021c055807d0102122c03b4005a0861d443ae80050012001400585050a2e345404b80ab000d002e00290430ea21d74004800119a500260ab8e3a800b410c3a9877b0ea23f841118001000a002465980ab03963302004c00120861d443ae81311c7606fc50e4005a0861d643a387530ef61d447f091ad0016001404b80088017410c3a88fe10eb21d1c16891ed24c212bc1e0875d0156002c0e58d0f01422a6a006c08f0a46003a005c08f1c7646e409582a88013) (q (ReplayFast.packedGroup 3 0x247c000800b0c0e178c003805101f2001403d4001801a0024000800719010026003800d0016181c00480f9017e001c02481050e122d92006c001000e00d407c800b0c0e00240038099001a012408287f503964b9c8099223168200c405a400d8002001c024808500f2042c95f818900560004042810b009201443a887591fc21d1c87a91ad24c220642aa8087095e0032005c0071a41002601d80f9001200dc005800700a22652005c03b001200dc2f1800700920144303807b123e00160028210801300040038ccb00020214003804900a225ac5b780cf2261001e01c8002800b0dd430385cd202601740ed87f50fee) (ReplayFast.packedGroup 1 0xc9c0038003002e00140008a3900a20ada002c00100d2005c00140018006001c02480510002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33751 : (runProg 6 (evenMask 217) (s33751,get4 s33751 0) p33751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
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
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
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
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h30 h46 h54 h56 h64 h78 h84 h92 h99 h108 h117 h120 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s33751 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3983 u22 22),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z891 84),(R (R Z5001 u78 78) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5596,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u84 Z2712 84),Z6382,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4408 u53 53) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1119,(R (R Z5271 u22 22) u50 50),Z1119,Z1119⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R Z5711 u38 38) u50 50),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z3059 121),Z6622,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z440,Z4785,Z440,Z440⟩,⟨Z1339,Z5375,Z1339,Z1339⟩,⟨Z2244,(R (R Z5827 u50 50) u127 127),Z2244,Z2244⟩,⟨Z3388,Z6892,Z3388,Z3388⟩⟩,⟨⟨Z641,(R Z4877 u50 50),Z641,Z641⟩,⟨Z1577,(R Z5482 u50 50),Z1577,Z1577⟩,⟨(R Z2452 u127 127),Z6090,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3620,Z7521,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4068 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z942 u20 20),(R (R Z5023 u50 50) u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1843 u35 35),Z5625,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u56 (R u54 Z2882 54) 56),Z6430,(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4527 u38 38),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1149 7),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2074,(R (R (R Z5742 u38 38) u50 50) u127 127),Z2074,Z2074⟩,⟨(R u126 Z3199 126),(R Z6692 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4809 u53 53) u117 117),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u92 Z1377 92),Z5401,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2260,(R (R (R (R Z5859 u50 50) u53 53) u117 117) u127 127),Z2260,Z2260⟩,⟨Z3456,(R Z7005 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4931 u22 22) u50 50) u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u92 Z1643 92),Z5509,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨Z2507,(R Z6154 u108 108),Z2507,Z2507⟩,⟨Z3713,(R Z7728 u108 108),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4196 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1008 84),(R (R (R Z5047 u53 53) u78 78) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1897 u53 53),(R (R Z5648 u53 53) u117 117),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2951 121),Z6486,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z334,(R (R Z4636 u53 53) u117 117),Z334,Z334⟩,⟨(R u84 Z1209 84),Z5328,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2123 121),(R (R Z5770 u53 53) u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3306 126),(R Z6744 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z529,(R Z4832 u50 50),Z529,Z529⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5425 u50 50),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2344,Z5986,Z2344,Z2344⟩,⟨Z3519,(R Z7148 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u16 Z771 16),(R Z4953 u78 78),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1712,(R Z5532 u38 38),Z1712,Z1712⟩,⟨(R Z2611 u118 118),Z6202,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3762,Z7817,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4297 u53 53) u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1054,(R Z5222 u22 22),Z1054,Z1054⟩,⟨(R Z1975 u118 118),(R Z5679 u127 127),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6532,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4737 u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1271 121),Z5350,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2186 u108 108),(R (R Z5798 u53 53) u117 117),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3341,Z6861,Z3341,Z3341⟩⟩,⟨⟨(R u16 Z564 16),(R (R (R Z4855 u38 38) u53 53) u117 117),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨Z1498,(R Z5456 u38 38),Z1498,Z1498⟩,⟨Z2409,Z6030,Z2409,Z2409⟩,⟨Z3575,(R Z7288 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4975 u53 53) u78 78) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1756,(R (R Z5568 u53 53) u117 117),Z1756,Z1756⟩,⟨Z2661,Z6274,Z2661,Z2661⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4004,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z902 84),(R (R (R (R Z5008 u38 38) u53 53) u78 78) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R (R Z5604 u38 38) u53 53) u117 117),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u56 Z2833 56),Z6392,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨Z247,Z4437,Z247,Z247⟩,⟨(R Z1127 u118 118),(R (R Z5279 u22 22) u50 50),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2035,(R (R Z5724 u38 38) u127 127),Z2035,Z2035⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6658 u108 108),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z453,Z4792,Z453,Z453⟩,⟨Z1360,Z5380,Z1360,Z1360⟩,⟨Z2248,(R Z5837 u127 127),Z2248,Z2248⟩,⟨Z3424,(R Z6897 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4885 u53 53) u117 117),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1600,(R Z5488 u50 50),Z1600,Z1600⟩,⟨(R u16 Z2461 16),Z6108,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3660,(R Z7574 u108 108),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4084 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z950 84),(R (R Z5030 u50 50) u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u99 Z1850 99),(R Z5631 u127 127),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u56 (R u54 Z2890 54) 56),Z6440,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨(R u7 Z317 7),Z4564,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),(R (R Z5306 u22 22) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2080 u120 120),(R (R (R (R Z5749 u38 38) u53 53) u117 117) u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3205 126),Z6702,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4815 u38 38),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u92 Z1424 92),(R (R Z5407 u50 50) u127 127),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2295,Z5954,Z2295,Z2295⟩,⟨Z3471,Z7037,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z723 7),(R Z4939 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),Z5513,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),Z6164,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3722,(R Z7783 u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4220 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R Z5056 u78 78) u127 127),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R Z1920 u117 117),(R (R (R Z5659 u38 38) u53 53) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2955 121),Z6500,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4659 u53 53) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1222,(R Z5334 u50 50),Z1222,Z1222⟩,⟨Z2138,(R Z5777 u50 50),Z2138,Z2138⟩,⟨Z3319,Z6762,Z3319,Z3319⟩⟩,⟨⟨(R Z541 u67 67),(R Z4838 u38 38),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u92 Z1443 92),(R Z5432 u38 38),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u126 Z2377 126),Z5998,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3546,(R Z7168 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u16 Z776 16),(R Z4958 u78 78),(R u16 Z776 16),(R u16 Z776 16)⟩,⟨(R (R Z1738 u38 38) u50 50),(R (R Z5541 u38 38) u127 127),(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,⟨Z2620,(R Z6220 u108 108),Z2620,Z2620⟩,⟨Z3799,(R Z7845 u108 108),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4320,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1073 u117 117),(R Z5245 u22 22),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1986 7),(R (R Z5689 u53 53) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3020 57),Z6584,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4743 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R Z5357 u50 50),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2195,(R Z5805 u50 50),Z2195,Z2195⟩,⟨Z3355,(R Z6874 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4861,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R u126 Z1535 126),(R (R Z5463 u38 38) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2425,Z6040,Z2425,Z2425⟩,⟨Z3593,(R Z7339 u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4980 u38 38) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1760,(R Z5575 u50 50),Z1760,Z1760⟩,⟨Z2674,Z6284,Z2674,Z2674⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4036 u53 53) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z907,(R Z5013 u78 78),Z907,Z907⟩,⟨Z1831,Z5610,Z1831,Z1831⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6404,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z289,(R (R Z4455 u53 53) u117 117),Z289,Z289⟩,⟨(R u7 Z1135 7),(R (R Z5286 u22 22) u50 50),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2049 56),(R (R Z5731 u38 38) u127 127),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u92 Z3104 92),Z6672,(R u92 Z3104 92),(R u92 Z3104 92)⟩⟩,⟨⟨Z460,Z4797,Z460,Z460⟩,⟨(R Z1365 u28 28),Z5388,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2252,(R (R Z5843 u53 53) u117 117),Z2252,Z2252⟩,⟨Z3430,(R Z6913 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u16 Z654 16),(R (R (R Z4890 u50 50) u53 53) u117 117),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R Z1604 u127 127),(R Z5494 u50 50),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2482,Z6120,Z2482,Z2482⟩,⟨Z3670,(R Z7628 u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4092 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u92 (R u84 Z998 84) 92),(R (R Z5036 u50 50) u78 78),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1857,Z5636,Z1857,Z1857⟩,⟨(R (R u56 Z2903 56) u64 64),Z6450,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4596,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),Z5314,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),Z5759,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3228,Z6712,Z3228,Z3228⟩⟩,⟨⟨Z503,(R Z4820 u50 50),Z503,Z503⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5417 u127 127),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5964,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3491,Z7063,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z746 71),(R Z4944 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),(R (R Z5517 u53 53) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2556 u117 117),Z6180,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3737,(R Z7792 u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4239 u22 22) u53 53) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1019 84),(R Z5200 u22 22),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1954,(R Z5666 u50 50),Z1954,Z1954⟩,⟨(R u121 Z2959 121),Z6514,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z4695 u53 53) u117 117),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u57 Z1239 57),Z5340,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2160 u58 58),(R (R Z5784 u53 53) u117 117),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3323,Z6817,Z3323,Z3323⟩⟩,⟨⟨Z546,(R Z4843 u50 50),Z546,Z546⟩,⟨(R (R Z1470 u30 30) u61 61),Z5436,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2388 126),Z6012,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3563,(R Z7211 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4965 u78 78) u127 127),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1744,Z5549,Z1744,Z1744⟩,⟨(R u99 Z2645 99),Z6240,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3829,(R Z7850 u108 108),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4367 u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1104,(R Z5256 u22 22),Z1104,Z1104⟩,⟨(R u7 Z1997 7),(R (R (R Z5694 u50 50) u53 53) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3030 57),Z6594,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4747 u53 53) u78 78) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z5362 u127 127),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R Z2213 u35 35),(R Z5816 u127 127),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3373,(R Z6879 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z606,Z4866,Z606,Z606⟩,⟨Z1554,(R (R Z5469 u53 53) u117 117),Z1554,Z1554⟩,⟨Z2432,Z6058,Z2432,Z2432⟩,⟨Z3609,Z7367,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4985 u50 50) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1764,(R (R (R Z5583 u53 53) u117 117) u127 127),Z1764,Z1764⟩,⟨Z2695,Z6352,Z2695,Z2695⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4060 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,(R (R (R Z5017 u53 53) u78 78) u117 117),Z935,Z935⟩,⟨Z1835,(R Z5616 u127 127),Z1835,Z1835⟩,⟨(R (R Z2876 u120 120) u127 127),Z6416,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z296,(R Z4468 u127 127),Z296,Z296⟩,⟨(R u7 Z1143 7),(R (R Z5292 u22 22) u50 50),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2061,(R (R Z5737 u38 38) u127 127),Z2061,Z2061⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6682,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z481,Z4803,Z481,Z481⟩,⟨(R u92 Z1372 92),Z5395,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2256,(R (R (R Z5853 u50 50) u53 53) u117 117),Z2256,Z2256⟩,⟨Z3446,(R Z6955 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R Z4899 u53 53) u117 117),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5499 u53 53) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6136,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3696,(R Z7683 u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4108 u53 53) u78 78) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1003 84),(R (R Z5042 u50 50) u78 78),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1871,(R Z5641 u50 50),Z1871,Z1871⟩,⟨(R u57 Z2947 57),Z6472,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4623,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,(R (R Z5323 u53 53) u117 117),Z1182,Z1182⟩,⟨(R u121 Z2115 121),(R (R Z5764 u53 53) u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6732,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z518,(R Z4827 u38 38),Z518,Z518⟩,⟨(R u92 Z1432 92),Z5421,(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨Z2332,Z5976,Z2332,Z2332⟩,⟨Z3501,(R Z7114 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z4948 u53 53) u78 78) u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5525,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2602,Z6190,Z2602,Z2602⟩,⟨Z3754,Z7809,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4263,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1047 u22 22) u53 53),(R (R Z5211 u22 22) u38 38),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨Z1968,Z5672,Z1968,Z1968⟩,⟨(R u121 Z2963 121),Z6524,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4719 u53 53) u117 117) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),Z5345,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2171,(R (R Z5792 u53 53) u117 117),Z2171,Z2171⟩,⟨Z3333,(R Z6852 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z555,(R Z4849 u38 38),Z555,Z555⟩,⟨Z1487,Z5441,Z1487,Z1487⟩,⟨Z2403,Z6022,Z2403,Z2403⟩,⟨Z3569,(R Z7268 u108 108),Z3569,Z3569⟩⟩,⟨⟨Z811,(R Z4969 u78 78),Z811,Z811⟩,⟨Z1752,(R Z5560 u50 50),Z1752,Z1752⟩,⟨(R u99 Z2655 99),Z6258,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4396,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1110,(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),Z1110,Z1110⟩,⟨(R u71 Z2013 71),(R (R Z5703 u53 53) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3046 121),Z6610,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4776 u22 22),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5369 u38 38) u53 53) u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u99 Z2233 99),Z5821,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3382,Z6887,Z3382,Z3382⟩⟩,⟨⟨Z620,(R (R Z4872 u53 53) u117 117),Z620,Z620⟩,⟨Z1563,(R Z5475 u50 50),Z1563,Z1563⟩,⟨(R Z2448 u127 127),Z6080,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3614,(R Z7393 u108 108),Z3614,Z3614⟩⟩,⟨⟨Z859,(R Z4995 u78 78),Z859,Z859⟩,⟨(R u99 Z1797 99),Z5590,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u84 Z2702 84),Z6366,(R u84 Z2702 84),(R u84 Z2702 84)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3984 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z894 84),(R (R Z5002 u38 38) u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5598 u38 38),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R Z2713 u120 120),Z6384,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4424,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1124 u118 118),(R (R (R Z5273 u22 22) u53 53) u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R (R Z5713 u38 38) u53 53) u117 117),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z3060 121),Z6626,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z447,Z4786,Z447,Z447⟩,⟨Z1341,(R Z5376 u50 50),Z1341,Z1341⟩,⟨Z2245,(R Z5831 u127 127),Z2245,Z2245⟩,⟨Z3390,Z6893,Z3390,Z3390⟩⟩,⟨⟨Z644,(R (R Z4879 u53 53) u117 117),Z644,Z644⟩,⟨Z1579,(R (R Z5484 u53 53) u117 117),Z1579,Z1579⟩,⟨(R Z2453 u127 127),Z6092,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3632,(R Z7535 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4072 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z943,(R (R (R Z5025 u53 53) u78 78) u117 117),Z943,Z943⟩,⟨(R u99 Z1845 99),(R Z5626 u50 50),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u56 Z2884 56),Z6432,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u7 Z313 7),(R (R Z4532 u38 38) u50 50),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u71 Z1158 71),(R (R Z5301 u22 22) u50 50),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2077 u120 120),(R (R (R Z5743 u38 38) u53 53) u117 117),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3200 126),(R Z6694 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z489 u78 78),(R Z4812 u127 127),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1384,(R Z5403 u50 50),Z1384,Z1384⟩,⟨Z2261,(R (R Z5862 u50 50) u127 127),Z2261,Z2261⟩,⟨Z3458,(R Z7023 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z4933 u22 22) u53 53) u78 78) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u92 Z1650 92),(R Z5510 u38 38),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u57 Z2521 57),Z6158,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3715,(R Z7729 u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4200 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1009 84),(R (R Z5050 u78 78) u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1899,(R (R (R Z5649 u53 53) u117 117) u127 127),Z1899,Z1899⟩,⟨(R u121 Z2952 121),Z6488,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4647 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1213 84),(R Z5329 u38 38),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2125 121),Z5772,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6753,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z535,(R (R Z4834 u53 53) u117 117),Z535,Z535⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5426,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2345,Z5988,Z2345,Z2345⟩,⟨Z3521,(R Z7159 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u16 Z773 16),(R Z4954 u78 78),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1714,(R Z5535 u38 38),Z1714,Z1714⟩,⟨(R Z2612 u118 118),Z6212,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3763,(R Z7838 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4299 u53 53) u117 117),Z163,Z163⟩,⟨Z1060,(R (R (R Z5231 u22 22) u53 53) u117 117),Z1060,Z1060⟩,⟨(R Z1976 u118 118),Z5680,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6570,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4738 u78 78),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u121 Z1274 121),(R Z5351 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2187,Z5800,Z2187,Z2187⟩,⟨Z3351,Z6862,Z3351,Z3351⟩⟩,⟨⟨(R u92 Z575 92),(R Z4857 u38 38),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨Z1499,(R Z5457 u38 38),Z1499,Z1499⟩,⟨Z2413,Z6032,Z2413,Z2413⟩,⟨Z3579,Z7292,Z3579,Z3579⟩⟩,⟨⟨(R u1 Z825 1),(R Z4977 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1757,Z5570,Z1757,Z1757⟩,⟨Z2666,(R Z6278 u108 108),Z2666,Z2666⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4012,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z903 84),(R (R Z5010 u38 38) u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1818,(R Z5606 u38 38),Z1818,Z1818⟩,⟨(R u56 Z2834 56),Z6394,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R Z268 u22 22),Z4441,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1128 u118 118),(R Z5280 u22 22),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u56 Z2036 56),(R (R Z5726 u38 38) u50 50),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6660 u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z456,(R Z4793 u50 50),Z456,Z456⟩,⟨Z1361,(R Z5381 u127 127),Z1361,Z1361⟩,⟨Z2249,(R (R (R Z5839 u50 50) u53 53) u117 117),Z2249,Z2249⟩,⟨Z3425,Z6898,Z3425,Z3425⟩⟩,⟨⟨(R Z650 u78 78),Z4887,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1601 u127 127),(R (R Z5490 u53 53) u117 117),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u16 Z2463 16),Z6114,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3661,Z7587,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4088 u78 78),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z952 84),(R (R (R Z5032 u53 53) u78 78) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u99 Z1851 99),(R Z5632 u50 50),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u56 (R u54 Z2891 54) 56),Z6442,(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4575 u53 53) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5308 u22 22) u53 53) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2081 u120 120),Z5754,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3206 126),Z6706,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z493,Z4816,Z493,Z493⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R Z5408 u53 53) u117 117),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2308,Z5956,Z2308,Z2308⟩,⟨Z3472,Z7048,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z725 7),(R Z4940 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1669 1),Z5514,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u121 Z2542 121),Z6166,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3729,(R Z7787 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4224 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u92 (R u84 Z1014 84) 92),(R Z5195 u22 22),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R Z1921 u117 117),(R Z5661 u38 38),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2956 121),Z6502,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4671 u127 127),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u84 Z1225 84),(R (R Z5336 u53 53) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2151,(R (R Z5778 u50 50) u127 127),Z2151,Z2151⟩,⟨Z3320,(R Z6775 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R Z543 u67 67),Z4839,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1447,Z5433,Z1447,Z1447⟩,⟨(R u126 Z2380 126),Z6006,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3547,(R Z7169 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u16 Z777 16),(R Z4959 u78 78),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1740,Z5544,Z1740,Z1740⟩,⟨(R Z2634 u35 35),Z6224,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3823,Z7846,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4340,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1074 u117 117),(R Z5248 u22 22),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1987 7),Z5691,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3021 57),(R Z6586 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4744 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),Z5358,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,(R (R Z5806 u50 50) u127 127),Z2196,Z2196⟩,⟨Z3357,Z6875,Z3357,Z3357⟩⟩,⟨⟨Z599,(R Z4862 u50 50),Z599,Z599⟩,⟨(R u126 Z1541 126),Z5465,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2426,Z6048,Z2426,Z2426⟩,⟨Z3595,(R Z7349 u108 108),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z845 65),(R Z4981 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1761,(R (R Z5576 u50 50) u127 127),Z1761,Z1761⟩,⟨(R u56 Z2683 56),Z6286,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4047 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z909,(R Z5014 u78 78),Z909,Z909⟩,⟨Z1832,(R Z5611 u50 50),Z1832,Z1832⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6406,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z292,Z4464,Z292,Z292⟩,⟨(R u7 Z1137 7),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2052 u38 38),(R (R Z5732 u38 38) u50 50),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u92 Z3106 92),(R Z6674 u108 108),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨Z462,(R Z4798 u127 127),Z462,Z462⟩,⟨(R u92 Z1368 92),Z5390,(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨Z2253,(R (R Z5848 u53 53) u117 117),Z2253,Z2253⟩,⟨Z3441,Z6923,Z3441,Z3441⟩⟩,⟨⟨(R u16 Z663 16),(R Z4892 u50 50),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R Z1605 u127 127),(R (R (R Z5495 u50 50) u53 53) u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2488,Z6122,Z2488,Z2488⟩,⟨Z3689,Z7632,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4093 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1000 84),(R (R (R Z5038 u53 53) u78 78) u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1860,(R Z5637 u127 127),Z1860,Z1860⟩,⟨(R u57 Z2940 57),Z6452,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4607 u53 53) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),Z5317,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),(R Z5760 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3231,Z6713,Z3231,Z3231⟩⟩,⟨⟨Z514,(R (R Z4822 u53 53) u117 117),Z514,Z514⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5418,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5966,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3495,(R Z7064 u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z748 71),(R Z4945 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1694 65),Z5519,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2589,Z6182,Z2589,Z2589⟩,⟨Z3739,Z7794,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4240 u22 22) u53 53) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R Z5201 u22 22),Z1023,Z1023⟩,⟨Z1957,(R (R Z5668 u53 53) u117 117),Z1957,Z1957⟩,⟨(R u121 Z2960 121),Z6516,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R Z4696 u53 53) u117 117),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u57 Z1242 57),(R Z5341 u38 38),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R (R Z5785 u53 53) u117 117) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3324,(R Z6825 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u16 Z547 16),(R (R Z4845 u53 53) u117 117),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5437 u50 50),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2391 126),(R Z6014 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3564,(R Z7223 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u16 Z781 16),(R Z4966 u78 78),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1746,(R Z5550 u127 127),Z1746,Z1746⟩,⟨(R u99 Z2647 99),Z6244,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3830,(R Z7851 u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4368 u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1105,(R (R Z5257 u22 22) u127 127),Z1105,Z1105⟩,⟨(R u71 Z2007 71),(R Z5696 u50 50),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3031 57),Z6596,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4749 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5365 u38 38),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u99 Z2226 99),(R Z5817 u50 50),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3375,Z6883,Z3375,Z3375⟩⟩,⟨⟨Z609,(R Z4867 u127 127),Z609,Z609⟩,⟨Z1557,Z5471,Z1557,Z1557⟩,⟨Z2434,Z6060,Z2434,Z2434⟩,⟨Z3610,(R Z7384 u108 108),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4987 u53 53) u78 78) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1793 99),(R Z5586 u127 127),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u84 Z2696 84),Z6356,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4061 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z938 u20 20),(R Z5019 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1836,(R Z5619 u50 50),Z1836,Z1836⟩,⟨(R (R Z2877 u117 117) u127 127),Z6418,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4499 u53 53) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5294 u22 22) u53 53) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2067,(R (R Z5738 u38 38) u50 50),Z2067,Z2067⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6686,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z482,Z4805,Z482,Z482⟩,⟨(R u92 Z1373 92),(R Z5396 u127 127),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2257,(R Z5855 u50 50),Z2257,Z2257⟩,⟨Z3451,(R Z6967 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R (R Z4900 u53 53) u117 117) u127 127),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R u92 Z1633 92),(R (R Z5504 u53 53) u117 117),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R Z2504 u80 80),Z6138,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3707,(R Z7701 u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4116 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R (R (R (R Z5043 u50 50) u53 53) u78 78) u117 117),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R Z1893 u38 38),(R (R Z5642 u50 50) u127 127),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6476,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),Z4624,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u56 Z1191 56),Z5325,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u121 Z2117 121),Z5766,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6737,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z519,Z4828,Z519,Z519⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5422,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2334,Z5978,Z2334,Z2334⟩,⟨Z3503,(R Z7124 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u16 Z761 16),(R Z4950 u78 78),(R u16 Z761 16),(R u16 Z761 16)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5528 u53 53) u117 117),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R Z2607 u118 118),Z6192,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3756,Z7810,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4264,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1049 u53 53),(R Z5214 u22 22),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1971 u118 118),Z5673,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2964 121),Z6526,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4720 u53 53) u117 117) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1265 121),(R Z5346 u50 50),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2180,Z5794,Z2180,Z2180⟩,⟨Z3335,Z6858,Z3335,Z3335⟩⟩,⟨⟨(R u16 Z557 16),(R Z4851 u38 38),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1495,(R Z5442 u127 127),Z1495,Z1495⟩,⟨Z2404,Z6024,Z2404,Z2404⟩,⟨Z3570,(R Z7279 u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u1 Z814 1),(R Z4971 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1753,(R (R Z5562 u53 53) u117 117),Z1753,Z1753⟩,⟨(R u99 Z2656 99),Z6260,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4400 u50 50),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1113,(R (R Z5266 u22 22) u38 38),Z1113,Z1113⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R (R Z5704 u53 53) u117 117) u127 127),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z3047 121),(R Z6614 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4778 u22 22) u50 50),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u92 Z1317 92),(R Z5371 u38 38),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u99 Z2235 99),(R Z5822 u127 127),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3384,Z6888,Z3384,Z3384⟩⟩,⟨⟨Z621,Z4874,Z621,Z621⟩,⟨Z1564,(R (R Z5477 u53 53) u117 117),Z1564,Z1564⟩,⟨Z2449,Z6082,Z2449,Z2449⟩,⟨Z3615,(R Z7394 u108 108),Z3615,Z3615⟩⟩,⟨⟨Z864,(R (R Z4996 u50 50) u78 78),Z864,Z864⟩,⟨(R u99 Z1799 99),Z5591,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2706,Z6368,Z2706,Z2706⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3988,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,(R (R Z5004 u38 38) u78 78),Z897,Z897⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5601 u38 38),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2825,(R Z6386 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4432,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1125 u118 118),(R Z5275 u22 22),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2023 71),(R (R Z5716 u38 38) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3069 u127 127),Z6628,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z450,Z4789,Z450,Z450⟩,⟨Z1353,Z5377,Z1353,Z1353⟩,⟨Z2246,(R (R Z5833 u53 53) u117 117),Z2246,Z2246⟩,⟨Z3413,Z6895,Z3413,Z3413⟩⟩,⟨⟨(R Z646 u78 78),(R Z4882 u127 127),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1590,Z5486,Z1590,Z1590⟩,⟨Z2454,Z6094,Z2454,Z2454⟩,⟨Z3633,Z7545,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4076 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z947 84),(R Z5027 u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u99 Z1847 99),(R (R Z5628 u53 53) u117 117),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u56 Z2885 56),(R Z6434 u108 108),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4539 u38 38) u53 53) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5302 u22 22) u50 50) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2078,(R (R Z5746 u38 38) u127 127),Z2078,Z2078⟩,⟨(R u126 Z3202 126),(R Z6698 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z490,Z4813,Z490,Z490⟩,⟨Z1393,(R (R (R Z5404 u50 50) u53 53) u117 117),Z1393,Z1393⟩,⟨Z2262,(R (R Z5864 u53 53) u117 117),Z2262,Z2262⟩,⟨Z3469,(R Z7032 u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z720 7),(R Z4937 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1656 u80 80),Z5511,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u57 Z2522 57),Z6160,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3716,Z7732,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4203 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R (R Z5052 u53 53) u78 78) u117 117),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z1902,(R Z5652 u127 127),Z1902,Z1902⟩,⟨(R u121 Z2953 121),Z6492,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4648 u127 127),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u84 Z1219 84),Z5330,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2126 121),(R Z5774 u50 50),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3317,Z6755,Z3317,Z3317⟩⟩,⟨⟨Z538,Z4836,Z538,Z538⟩,⟨(R u92 Z1439 92),(R (R Z5427 u53 53) u117 117),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2346,Z5994,Z2346,Z2346⟩,⟨Z3522,(R Z7163 u108 108),Z3522,Z3522⟩⟩,⟨⟨(R u16 Z774 16),(R Z4956 u78 78),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R Z1734 u38 38),(R (R (R Z5538 u38 38) u53 53) u117 117),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2613,Z6216,Z2613,Z2613⟩,⟨Z3787,(R Z7843 u108 108),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4300 u53 53) u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1070,(R Z5240 u22 22),Z1070,Z1070⟩,⟨Z1977,(R Z5686 u127 127),Z1977,Z1977⟩,⟨Z3018,Z6572,Z3018,Z3018⟩⟩,⟨⟨Z387,(R Z4739 u78 78),Z387,Z387⟩,⟨(R u121 Z1276 121),Z5353,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2188 u108 108),(R Z5801 u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3352,(R Z6870 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u92 Z580 92),Z4859,(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u126 Z1530 126),(R (R Z5458 u38 38) u50 50),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2415,Z6036,Z2415,Z2415⟩,⟨Z3589,(R Z7316 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4978 u78 78) u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1758,(R Z5571 u127 127),Z1758,Z1758⟩,⟨(R u56 Z2671 56),(R Z6280 u108 108),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4023,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z905 84),(R (R (R Z5011 u38 38) u78 78) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1829,(R (R Z5607 u38 38) u127 127),Z1829,Z1829⟩,⟨Z2842,Z6398,Z2842,Z2842⟩⟩,⟨⟨(R Z269 u38 38),Z4443,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1129,(R (R (R Z5281 u22 22) u53 53) u117 117),Z1129,Z1129⟩,⟨(R u56 Z2038 56),(R (R (R Z5728 u38 38) u53 53) u117 117),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6664,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z458,Z4794,Z458,Z458⟩,⟨(R Z1363 u28 28),(R Z5384 u50 50),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2250,(R Z5841 u50 50),Z2250,Z2250⟩,⟨Z3427,Z6899,Z3427,Z3427⟩⟩,⟨⟨Z651,(R Z4888 u127 127),Z651,Z651⟩,⟨(R Z1602 u127 127),Z5492,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u16 Z2472 16),Z6116,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3663,Z7611,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z35,(R Z4089 u78 78),Z35,Z35⟩,⟨(R Z969 u67 67),(R Z5034 u78 78),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u99 Z1854 99),Z5633,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u56 (R u54 Z2894 54) 56),Z6446,(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4587 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),(R (R (R (R Z5309 u22 22) u53 53) u117 117) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2082 u120 120),(R Z5755 u50 50),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3209 126),Z6708,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z497,Z4818,Z497,Z497⟩,⟨(R u92 Z1426 92),(R (R Z5413 u53 53) u117 117),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2310,Z5958,Z2310,Z2310⟩,⟨Z3488,(R Z7049 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4941 u38 38) u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1678 1),(R Z5515 u50 50),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2547 121),Z6168,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3733,Z7788,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4228 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1015 84),(R Z5196 u22 22),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1923 u117 117),Z5663,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2957 121),Z6504,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4679 u50 50) u53 53) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1232 u120 120),Z5338,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5779 u53 53) u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3321,(R Z6802 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R Z544 u67 67),Z4840,(R Z544 u67 67),(R Z544 u67 67)⟩,⟨Z1461,Z5434,Z1461,Z1461⟩,⟨(R u126 Z2382 126),Z6008,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3548,Z7179,Z3548,Z3548⟩⟩,⟨⟨(R u16 Z778 16),(R (R (R Z4962 u53 53) u78 78) u117 117),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1741,(R Z5545 u50 50),Z1741,Z1741⟩,⟨Z2635,Z6226,Z2635,Z2635⟩,⟨Z3824,Z7848,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4343,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1075 u117 117),(R (R Z5252 u22 22) u50 50),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1992 7),(R Z5692 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),(R Z6588 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4745 u50 50) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1282,(R (R Z5359 u53 53) u117 117),Z1282,Z1282⟩,⟨(R Z2210 u35 35),(R (R Z5807 u53 53) u117 117),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3359,Z6876,Z3359,Z3359⟩⟩,⟨⟨Z602,Z4863,Z602,Z602⟩,⟨(R u126 Z1544 126),Z5466,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2427,Z6052,Z2427,Z2427⟩,⟨Z3596,Z7362,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z847 65),(R Z4983 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1762,(R Z5580 u127 127),Z1762,Z1762⟩,⟨(R (R Z2690 u20 20) u50 50),Z6288,(R (R Z2690 u20 20) u50 50),(R (R Z2690 u20 20) u50 50)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4055 u22 22) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z915,(R (R Z5015 u50 50) u78 78),Z915,Z915⟩,⟨Z1833,(R (R Z5613 u53 53) u117 117),Z1833,Z1833⟩,⟨(R (R Z2874 u117 117) u120 120),Z6408,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4465 u127 127),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1139 7),(R Z5290 u22 22),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2057,(R (R (R Z5734 u38 38) u53 53) u117 117),Z2057,Z2057⟩,⟨(R u92 Z3115 92),Z6678,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨Z470,Z4799,Z470,Z470⟩,⟨(R u92 Z1369 92),(R Z5391 u50 50),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2254,(R (R (R Z5849 u53 53) u117 117) u127 127),Z2254,Z2254⟩,⟨Z3443,Z6926,Z3443,Z3443⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4893 u50 50) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1606,(R Z5497 u50 50),Z1606,Z1606⟩,⟨(R Z2501 u108 108),Z6124,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3690,(R Z7639 u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4105 u53 53) u78 78) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z5040 u78 78),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1863,(R Z5638 u50 50),Z1863,Z1863⟩,⟨(R u57 Z2941 57),Z6460,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4608 u53 53) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),Z5319,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),Z5761,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6727 u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z515,Z4824,Z515,Z515⟩,⟨(R u92 Z1430 92),Z5419,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5968,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3498,(R Z7091 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4946 u50 50) u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),(R Z5520 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2590,Z6184,Z2590,Z2590⟩,⟨Z3741,Z7796,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4248 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1044 u22 22),(R (R Z5202 u22 22) u50 50),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1963,Z5670,Z1963,Z1963⟩,⟨(R u121 Z2961 121),(R Z6518 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4715 u53 53) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1244 57),Z5342,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5788 u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3325,(R Z6835 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u16 Z551 16),Z4847,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5438,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2401,(R Z6016 u108 108),Z2401,Z2401⟩,⟨Z3566,(R Z7244 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u16 Z782 16),(R Z4967 u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1749,(R Z5558 u127 127),Z1749,Z1749⟩,⟨(R u99 Z2649 99),Z6248,(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3833⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4372,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1107,(R (R Z5260 u22 22) u38 38),Z1107,Z1107⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z5698 u53 53) u117 117),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u57 Z3032 57),Z6598,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4750 u78 78) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5366 u38 38),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u99 Z2230 99),Z5818,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3376,Z6884,Z3376,Z3376⟩⟩,⟨⟨Z615,Z4869,Z615,Z615⟩,⟨Z1560,(R Z5472 u127 127),Z1560,Z1560⟩,⟨Z2438,Z6068,Z2438,Z2438⟩,⟨Z3611,(R Z7388 u108 108),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z854 65),(R Z4989 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 Z1794 99),(R Z5587 u38 38),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2700,Z6358,Z2700,Z2700⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4063 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z940 u20 20),(R (R Z5020 u78 78) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1837,(R (R Z5621 u53 53) u117 117),Z1837,Z1837⟩,⟨(R u56 (R u54 Z2879 54) 56),Z6420,(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4500 u53 53) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),(R Z5296 u22 22),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2069,(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),Z2069,Z2069⟩,⟨(R u126 Z3195 126),Z6688,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z486,Z4806,Z486,Z486⟩,⟨(R u92 Z1375 92),(R Z5397 u50 50),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2258,(R (R Z5856 u50 50) u127 127),Z2258,Z2258⟩,⟨Z3452,(R Z6978 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R Z4921 u22 22) u78 78),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R u92 Z1637 92),(R (R (R Z5505 u53 53) u117 117) u127 127),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R (R Z2505 u80 80) u108 108),Z6150,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3708,(R Z7708 u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4119 u78 78) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R (R Z5045 u50 50) u78 78),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R (R Z1894 u38 38) u53 53),(R (R Z5643 u53 53) u117 117),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u121 Z2949 121),(R Z6480 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4628 u50 50),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u56 Z1202 56),(R Z5326 u127 127),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u121 Z2119 121),(R Z5767 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3302 126),Z6739,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z523,Z4830,Z523,Z523⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5423,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2336,Z5980,Z2336,Z2336⟩,⟨Z3505,(R Z7141 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u16 Z768 16),(R (R Z4951 u78 78) u127 127),(R u16 Z768 16),(R u16 Z768 16)⟩,⟨(R u65 Z1703 65),Z5530,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2608 u118 118),Z6198,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3757,(R Z7812 u108 108),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4276,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1050,(R (R Z5216 u22 22) u50 50),Z1050,Z1050⟩,⟨(R Z1973 u118 118),(R (R Z5676 u53 53) u117 117),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6528,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4735 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1268 121),Z5347,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2183 u108 108),(R Z5795 u127 127),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3337,(R Z6859 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u16 Z559 16),(R Z4852 u38 38),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨Z1496,Z5449,Z1496,Z1496⟩,⟨Z2405,Z6026,Z2405,Z2405⟩,⟨Z3572,(R Z7283 u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u1 Z817 1),(R Z4972 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1754,(R Z5565 u127 127),Z1754,Z1754⟩,⟨(R u99 Z2658 99),Z6262,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4405 u53 53) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R (R (R Z5267 u22 22) u38 38) u127 127),Z1114,Z1114⟩,⟨(R u71 Z2018 71),(R Z5707 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3048 121),Z6618,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4780 u22 22) u53 53) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1322,(R (R Z5372 u38 38) u127 127),Z1322,Z1322⟩,⟨(R Z2238 u108 108),(R (R (R Z5824 u50 50) u53 53) u117 117),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3385,Z6889,Z3385,Z3385⟩⟩,⟨⟨Z623,(R Z4875 u127 127),Z623,Z623⟩,⟨Z1566,(R Z5480 u127 127),Z1566,Z1566⟩,⟨(R Z2450 u127 127),Z6084,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3616,Z7500,Z3616,Z3616⟩⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R Z4997 u78 78),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u99 Z1805 99),(R Z5592 u50 50),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u84 Z2707 84),Z6370,(R u84 Z2707 84),(R u84 Z2707 84)⟩,(R (R Z3958 u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4000,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z901 84),(R (R (R Z5006 u38 38) u50 50) u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R (R Z5602 u38 38) u50 50),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u56 Z2830 56),Z6390,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4436,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1126 u118 118),(R (R Z5276 u22 22) u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2030,(R (R (R Z5721 u38 38) u53 53) u117 117),Z2030,Z2030⟩,⟨Z3071,Z6656,Z3071,Z3071⟩⟩,⟨⟨Z452,Z4791,Z452,Z452⟩,⟨Z1358,(R (R Z5378 u53 53) u117 117),Z1358,Z1358⟩,⟨Z2247,(R (R (R Z5834 u53 53) u117 117) u127 127),Z2247,Z2247⟩,⟨Z3422,Z6896,Z3422,Z3422⟩⟩,⟨⟨(R Z647 u78 78),(R Z4883 u50 50),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1591,(R Z5487 u127 127),Z1591,Z1591⟩,⟨Z2459,Z6100,Z2459,Z2459⟩,⟨Z3635,(R Z7562 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4081 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z948 84),(R Z5029 u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u99 Z1848 99),Z5630,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u56 Z2888 56),(R Z6436 u108 108),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4540 u38 38) u53 53) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5303 u22 22) u53 53) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2079 u120 120),(R (R (R Z5748 u38 38) u53 53) u117 117),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3203 126),(R Z6700 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z491 u78 78),Z4814,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5406 u50 50),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2264,(R (R (R Z5871 u53 53) u117 117) u127 127),Z2264,Z2264⟩,⟨Z3470,(R Z7033 u108 108),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z722 7),(R Z4938 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,Z5512,Z1659,Z1659⟩,⟨(R u121 Z2535 121),Z6162,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3719,(R Z7772 u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4216 u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R (R (R (R Z5053 u53 53) u78 78) u117 117) u127 127),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨Z1919,(R Z5655 u38 38),Z1919,Z1919⟩,⟨(R u121 Z2954 121),Z6498,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4651 u50 50),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1220 84),Z5333,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2136,(R (R (R Z5775 u50 50) u53 53) u117 117),Z2136,Z2136⟩,⟨Z3318,(R Z6760 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R Z540 u67 67),(R Z4837 u127 127),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5429,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2347,Z5996,Z2347,Z2347⟩,⟨Z3545,(R Z7167 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u16 Z775 16),(R Z4957 u78 78),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨(R (R Z1735 u38 38) u50 50),(R Z5540 u38 38),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨Z2617,(R Z6218 u108 108),Z2617,Z2617⟩,⟨Z3789,(R Z7844 u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4311 u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1072 u117 117),(R (R (R Z5243 u22 22) u53 53) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1981 7),(R Z5687 u50 50),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3019 57),Z6580,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4741 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),Z5356,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2189,(R (R (R Z5803 u50 50) u53 53) u117 117),Z2189,Z2189⟩,⟨Z3353,Z6873,Z3353,Z3353⟩⟩,⟨⟨(R u92 Z586 92),Z4860,(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u126 Z1533 126),(R (R (R Z5460 u38 38) u53 53) u117 117),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2423,Z6038,Z2423,Z2423⟩,⟨Z3591,(R Z7328 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z840 65),(R Z4979 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1759,(R (R (R Z5573 u50 50) u53 53) u117 117),Z1759,Z1759⟩,⟨(R u56 Z2672 56),Z6282,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4024,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z906 84),(R Z5012 u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1830,Z5609,Z1830,Z1830⟩,⟨(R Z2851 u53 53),Z6400,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4444,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u7 Z1132 7),(R (R Z5284 u22 22) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2047 56),(R Z5730 u38 38),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6666,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z459,(R (R Z4795 u53 53) u117 117),Z459,Z459⟩,⟨(R Z1364 u28 28),(R (R Z5386 u53 53) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2251,(R (R Z5842 u50 50) u127 127),Z2251,Z2251⟩,⟨Z3428,Z6900,Z3428,Z3428⟩⟩,⟨⟨(R u16 Z653 16),(R Z4889 u50 50),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R Z1603 u127 127),(R Z5493 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6118,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3665,Z7622,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4091 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z997 84),(R (R Z5035 u78 78) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1856,(R (R Z5634 u53 53) u117 117),Z1856,Z1856⟩,⟨(R u56 Z2897 56),Z6448,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 Z321 71),Z4595,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),Z5313,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,(R (R Z5757 u53 53) u117 117),Z2083,Z2083⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6710,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z499,Z4819,Z499,Z499⟩,⟨(R u92 Z1427 92),(R (R (R Z5414 u53 53) u117 117) u127 127),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5962,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3489,Z7059,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z745 71),(R Z4942 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5516,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u121 Z2548 121),Z6172,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3735,(R Z7791 u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4232 u22 22) u50 50),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R (R Z5197 u22 22) u38 38),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨Z1951,Z5665,Z1951,Z1951⟩,⟨(R u121 Z2958 121),Z6512,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4680 u50 50) u53 53) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1235,(R Z5339 u127 127),Z1235,Z1235⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5782 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3322,Z6805,Z3322,Z3322⟩⟩,⟨⟨(R Z545 u67 67),Z4842,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5435,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),Z6010,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3550,(R Z7184 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u16 Z779 16),(R Z4964 u78 78),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1743,(R (R Z5547 u53 53) u117 117),Z1743,Z1743⟩,⟨(R u99 Z2642 99),Z6232,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3828,(R Z7849 u108 108),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4356 u53 53) u117 117),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1103,(R (R (R Z5254 u22 22) u53 53) u117 117),Z1103,Z1103⟩,⟨(R u7 Z1993 7),(R Z5693 u50 50),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3029 57),Z6592,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4746 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,Z5361,Z1288,Z1288⟩,⟨Z2212,(R (R Z5812 u53 53) u117 117),Z2212,Z2212⟩,⟨Z3372,(R Z6878 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z605,(R (R Z4864 u53 53) u117 117),Z605,Z605⟩,⟨Z1553,(R Z5467 u50 50),Z1553,Z1553⟩,⟨Z2428,Z6056,Z2428,Z2428⟩,⟨Z3606,(R Z7366 u108 108),Z3606,Z3606⟩⟩,⟨⟨(R u65 Z849 65),(R Z4984 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1763,(R (R Z5582 u53 53) u117 117),Z1763,Z1763⟩,⟨Z2694,Z6292,Z2694,Z2694⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4056 u22 22) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R Z5016 u78 78),Z917,Z917⟩,⟨Z1834,Z5615,Z1834,Z1834⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6414,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4467 u127 127),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1141 7),(R (R Z5291 u22 22) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,(R Z5736 u38 38),Z2058,Z2058⟩,⟨(R Z3118 u108 108),Z6680,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z476,Z4800,Z476,Z476⟩,⟨(R u92 Z1370 92),(R (R Z5393 u53 53) u117 117),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2255,(R Z5852 u127 127),Z2255,Z2255⟩,⟨Z3445,(R Z6928 u108 108),Z3445,Z3445⟩⟩,⟨⟨Z705,(R (R Z4894 u53 53) u117 117),Z705,Z705⟩,⟨(R u16 Z1614 16),(R (R Z5498 u50 50) u127 127),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R (R Z2502 u80 80) u108 108),Z6126,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3691,(R Z7656 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4107 u53 53) u78 78) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1002 84),(R (R Z5041 u78 78) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1870 u108 108),(R (R (R Z5639 u50 50) u53 53) u117 117),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u57 Z2946 57),Z6462,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4619 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1177,Z5320,Z1177,Z1177⟩,⟨(R u121 Z2112 121),(R Z5762 u50 50),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6731,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z517,(R Z4825 u127 127),Z517,Z517⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5420 u38 38),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R Z2321 u61 61),Z5974,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3500,(R Z7103 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z751 71),(R Z4947 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5522,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2596,Z6188,Z2596,Z2596⟩,⟨Z3750,(R Z7808 u108 108),Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z87,Z4256,Z87,Z87⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R (R Z5204 u22 22) u53 53) u117 117),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z1965,(R Z5671 u127 127),Z1965,Z1965⟩,⟨(R u121 Z2962 121),(R Z6520 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4716 u53 53) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1245 57),Z5344,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2167,(R Z5790 u50 50),Z2167,Z2167⟩,⟨Z3326,Z6838,Z3326,Z3326⟩⟩,⟨⟨(R u16 Z553 16),(R Z4848 u127 127),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨Z1485,(R (R Z5439 u53 53) u117 117),Z1485,Z1485⟩,⟨Z2402,Z6020,Z2402,Z2402⟩,⟨Z3568,(R Z7261 u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4968 u38 38) u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1750,Z5559,Z1750,Z1750⟩,⟨(R u99 Z2651 99),Z6252,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3835⟩⟩,⟨⟨⟨Z194,Z4392,Z194,Z194⟩,⟨Z1108,(R (R (R Z5262 u22 22) u38 38) u50 50),Z1108,Z1108⟩,⟨(R u71 Z2012 71),(R Z5701 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3033 57),Z6600,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4775 u22 22),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5367 u38 38) u50 50),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u99 Z2232 99),(R (R Z5819 u53 53) u117 117),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3378,Z6885,Z3378,Z3378⟩⟩,⟨⟨Z618,(R Z4870 u50 50),Z618,Z618⟩,⟨Z1562,Z5474,Z1562,Z1562⟩,⟨Z2440,Z6070,Z2440,Z2440⟩,⟨Z3613,(R Z7392 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4990 u78 78) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 Z1796 99),Z5588,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u84 Z2701 84),Z6360,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4064 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z941 u20 20),(R Z5022 u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1838,(R Z5624 u127 127),Z1838,Z1838⟩,⟨(R u56 (R u54 Z2881 54) 56),Z6428,(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4524 u38 38),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1148 7),(R (R Z5298 u22 22) u50 50),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2071,(R (R Z5741 u38 38) u50 50),Z2071,Z2071⟩,⟨(R u126 Z3198 126),(R Z6690 u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4807 u50 50),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u92 Z1376 92),(R (R Z5399 u53 53) u117 117),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2259,(R (R (R Z5858 u50 50) u53 53) u117 117),Z2259,Z2259⟩,⟨Z3454,(R Z6988 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z4929 u22 22) u78 78),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R u92 Z1639 92),(R Z5508 u127 127),(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R (R Z2506 u80 80) u108 108),Z6152,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3710,(R Z7719 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4192 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R (R (R Z5046 u50 50) u78 78) u127 127),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R (R Z1895 u38 38) u53 53),(R Z5646 u127 127),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u121 Z2950 121),Z6484,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4635 u53 53) u117 117),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1203 u20 20) u22 22),Z5327,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u121 Z2121 121),(R Z5768 u50 50),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3303 126),Z6743,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z526,Z4831,Z526,Z526⟩,⟨(R u92 Z1436 92),Z5424,(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨Z2342,Z5984,Z2342,Z2342⟩,⟨Z3517,Z7142,Z3517,Z3517⟩⟩,⟨⟨(R u16 Z770 16),(R Z4952 u78 78),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨(R u65 Z1704 65),(R Z5531 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2610,Z6200,Z2610,Z2610⟩,⟨Z3760,(R Z7813 u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z141,Z4288,Z141,Z141⟩,⟨Z1051,(R (R (R Z5218 u22 22) u53 53) u117 117),Z1051,Z1051⟩,⟨(R Z1974 u118 118),Z5678,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6530,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4736 u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1270 121),(R (R Z5348 u53 53) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2185 u108 108),(R Z5796 u50 50),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3339,Z6860,Z3339,Z3339⟩⟩,⟨⟨Z561,(R (R Z4853 u38 38) u50 50),Z561,Z561⟩,⟨Z1497,(R (R Z5450 u53 53) u117 117),Z1497,Z1497⟩,⟨Z2407,Z6028,Z2407,Z2407⟩,⟨Z3574,(R Z7287 u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z4973 u50 50) u78 78),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1755,(R Z5566 u50 50),Z1755,Z1755⟩,⟨(R u99 Z2659 99),Z6272,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4407 u53 53) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1116,(R Z5269 u22 22),Z1116,Z1116⟩,⟨(R u71 Z2019 71),(R Z5710 u38 38),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3058 121),Z6620,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z436,Z4784,Z436,Z436⟩,⟨(R u92 Z1328 92),Z5374,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2243,(R Z5826 u50 50),Z2243,Z2243⟩,⟨Z3386,Z6890,Z3386,Z3386⟩⟩,⟨⟨Z625,Z4876,Z625,Z625⟩,⟨Z1574,Z5481,Z1574,Z1574⟩,⟨(R Z2451 u127 127),(R Z6086 u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3619,(R Z7518 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z4998 u53 53) u78 78) u117 117),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨(R u99 Z1808 99),(R (R Z5594 u53 53) u117 117),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u84 Z2708 84),Z6380,(R u84 Z2708 84),(R u84 Z2708 84)⟩,(R Z3976 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33751 ok33751)
