import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s11077 : Store4 := (node (node (node (node (node (lf 155653) (lf 105565935485086) (lf 8412580087702768582708) (lf 155653)) (node (lf 1237015) (lf 15101304993) (lf 1026926275271098432) (lf 1237015)) (node (lf 15369412773) (lf 210015244697662) (lf 1130496975025029142) (lf 15369412773)) (node (lf 1369121227842879504) (lf 3490133) (lf 1369121227842879504) (lf 1369121227842879504))) (node (node (lf 79791760533807327459983364) (lf 44535120437257) (lf 12214288438) (lf 79791760533807327459983364)) (node (lf 10604478619) (lf 7449960523) (lf 13691076684) (lf 10604478619)) (node (lf 11879620745) (lf 3293453) (lf 1130494776672829472) (lf 11879620745)) (node (lf 99517816152213) (lf 3359103) (lf 99517816152213) (lf 99517816152213))) (node (node (lf 81605370723245044590002182) (lf 101553310987325458780586000) (lf 125356540198966) (lf 81605370723245044590002182)) (node (lf 2214846487) (lf 1666396739890462770) (lf 15301853284) (lf 2214846487)) (node (lf 1425579) (lf 3178785) (lf 138001058676774) (lf 1425579)) (node (lf 9076653868811560468630) (lf 15301640216) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 10805715085) (lf 14832853197) (lf 116556688949306) (lf 10805715085)) (node (lf 53330676293657) (lf 2040055) (lf 1130534357481406472) (lf 53330676293657)) (node (lf 3288719403) (lf 3506485) (lf 138001460527166) (lf 3288719403)) (node (lf 12953559197) (lf 11543314476) (lf 12953559197) (lf 12953559197)))) (node (node (node (lf 872488965) (lf 175926223028272) (lf 12080300084) (lf 872488965)) (node (lf 1294487) (lf 7047258149) (lf 105561572851776) (lf 1294487)) (node (lf 1324083581831888902) (lf 3162371) (lf 1130534358420930582) (lf 1324083581831888902)) (node (lf 12953460909) (lf 3514795) (lf 12953460909) (lf 12953460909))) (node (node (lf 352267) (lf 58829979639883) (lf 8265006136212335362102) (lf 352267)) (node (lf 1286173) (lf 876645) (lf 125358553464916) (lf 1286173)) (node (lf 15637881009) (lf 3244303) (lf 1130507970812559392) (lf 15637881009)) (node (lf 9002857885867424645268) (lf 3506559) (lf 9002857885867424645268) (lf 9002857885867424645268))) (node (node (lf 11678236816) (lf 6107619411) (lf 1116992771602710582) (lf 11678236816)) (node (lf 10805829783) (lf 2056371) (lf 1130485978969063432) (lf 10805829783)) (node (lf 3288703019) (lf 3162407) (lf 1130500274902138922) (lf 3288703019)) (node (lf 12953526453) (lf 123155772080156) (lf 12953526453) (lf 12953526453))) (node (node (lf 14026940553) (lf 14832803997) (lf 123153758814266) (lf 14026940553)) (node (lf 123708011454621) (lf 206716307161192) (lf 1130494775330652172) (lf 123708011454621)) (node (lf 4228243499) (lf 3359035) (lf 1130534361105285182) (lf 4228243499)) (node (lf 1564735) (lf 1026915280154820652) (lf 1564735) (lf 1564735)))) (node (node (node (lf 2483134469) (lf 106115691389105) (lf 98964503085108) (lf 2483134469)) (node (lf 1269787) (lf 16376438948) (lf 704584) (lf 1269787)) (node (lf 11879637157) (lf 3449251) (lf 1130496975293464602) (lf 11879637157)) (node (lf 3959873587) (lf 3375481) (lf 3959873587) (lf 3959873587))) (node (node (lf 80999653353768227677749252) (lf 44535388921869) (lf 864791192469504054) (lf 80999653353768227677749252)) (node (lf 88521223397517) (lf 827437) (lf 868438) (lf 88521223397517)) (node (lf 1400875) (lf 3195157) (lf 1130494776941264932) (lf 1400875)) (node (lf 65425170161687) (lf 7114014727) (lf 65425170161687) (lf 65425170161687))) (node (node (lf 3288473613) (lf 1540295949585891350) (lf 105560230330426) (lf 3288473613)) (node (lf 1302683) (lf 2007253) (lf 1130496974085505032) (lf 1302683)) (node (lf 97318390292621) (lf 3195179) (lf 1130534359763107882) (lf 97318390292621)) (node (lf 34638576115755) (lf 819749697295401004) (lf 34638576115755) (lf 34638576115755))) (node (node (lf 29139004497941) (lf 1835166) (lf 136347898544186) (lf 29139004497941)) (node (lf 1008911880453062800) (lf 9445854497302812360888) (lf 137998105133068) (lf 1008911880453062800)) (node (lf 11879702695) (lf 3350935) (lf 828750301493461000) (lf 11879702695)) (node (lf 69823350956091) (lf 136350985551916) (lf 69823350956091) (lf 69823350956091)))) (node (node (node (lf 73735) (lf 9445602264933595480224) (lf 981884780365168694) (lf 73735)) (node (lf 85231410240267290920763402) (lf 66527500738633) (lf 16643981384) (lf 85231410240267290920763402)) (node (lf 11879637129) (lf 3227913) (lf 137999044657178) (lf 11879637129)) (node (lf 1482805) (lf 3539321) (lf 1482805) (lf 1482805))) (node (node (lf 94568470151309) (lf 14765629580) (lf 12214517814) (lf 94568470151309)) (node (lf 8117414157133615939724) (lf 1958062) (lf 15033417824) (lf 8117414157133615939724)) (node (lf 90068884532267570048622602) (lf 3293463) (lf 137999715745828) (lf 90068884532267570048622602)) (node (lf 9076653869361651925158) (lf 8456192024) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 5435957257) (lf 2031840) (lf 112155286896698) (lf 5435957257)) (node (lf 1318945) (lf 8121147447) (lf 137997836648456) (lf 1318945)) (node (lf 792728653582860428) (lf 3244337) (lf 1130534360165761072) (lf 792728653582860428)) (node (lf 1414164371814563866) (lf 11543199788) (lf 1414164371814563866) (lf 1414164371814563866))) (node (node (lf 83417800140907063963435012) (lf 1843409) (lf 119859653066816) (lf 83417800140907063963435012)) (node (lf 1351717) (lf 2056381) (lf 1130488178931875862) (lf 1351717)) (node (lf 16040452267) (lf 3547567) (lf 855785095008075808) (lf 16040452267)) (node (lf 96111964126363120197550110) (lf 100067638165556) (lf 96111964126363120197550110) (lf 96111964126363120197550110))))) (node (node (node (node (lf 286725) (lf 105015575691422) (lf 864790091615698996) (lf 286725)) (node (lf 47832447000599) (lf 15101206689) (lf 125357211287616) (lf 47832447000599)) (node (lf 125906229502117) (lf 17249018081) (lf 1130500273559961622) (lf 125906229502117)) (node (lf 1369129474381430800) (lf 3539285) (lf 1369129474381430800) (lf 1369129474381430800))) (node (node (lf 1179785) (lf 57729259970569) (lf 1116992771199549494) (lf 1179785)) (node (lf 119857371906203) (lf 7449960491) (lf 136353133035596) (lf 119857371906203)) (node (lf 15637815461) (lf 3326221) (lf 1130496975696117792) (lf 15637815461)) (node (lf 101716973625493) (lf 3383707) (lf 101716973625493) (lf 101716973625493))) (node (node (lf 1302673) (lf 15034097868) (lf 12214681654) (lf 1302673)) (node (lf 4228128799) (lf 2056437) (lf 16643981418) (lf 4228128799)) (node (lf 1417261) (lf 3211553) (lf 1130507971215212582) (lf 1417261)) (node (lf 12416639157) (lf 868376) (lf 12416639157) (lf 12416639157))) (node (node (lf 11879456909) (lf 15101305045) (lf 119853881704506) (lf 11879456909)) (node (lf 87045020344130017658339344) (lf 16712130743) (lf 1130485979237498892) (lf 87045020344130017658339344)) (node (lf 3288719399) (lf 3522869) (lf 138001460576318) (lf 3288719399)) (node (lf 12685058221) (lf 8412634126500250615852) (lf 12685058221) (lf 12685058221)))) (node (node (node (lf 1409359877) (lf 175926223028256) (lf 123157382692916) (lf 1409359877)) (node (lf 1491095) (lf 16376463589) (lf 12885934144) (lf 1491095)) (node (lf 1324087979878400006) (lf 3187075) (lf 1130491477735243802) (lf 1324087979878400006)) (node (lf 12953460881) (lf 3285391) (lf 12953460881) (lf 12953460881))) (node (node (lf 614411) (lf 12175328513094859710474) (lf 864791191127326774) (lf 614411)) (node (lf 18143888236565) (lf 876621) (lf 14227947604) (lf 18143888236565)) (node (lf 15637815433) (lf 3260687) (lf 137999447310368) (lf 15637815433)) (node (lf 1499191) (lf 3539327) (lf 1499191) (lf 1499191))) (node (node (lf 1187857) (lf 186922681647172) (lf 954868679756480570) (lf 1187857)) (node (lf 1319071) (lf 137455464251570) (lf 1130488177992351752) (lf 1319071)) (node (lf 24741897609229) (lf 3227943) (lf 138001058709546) (lf 24741897609229)) (node (lf 136902151184565) (lf 125354795368476) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 14027071633) (lf 14832738461) (lf 15301640250) (lf 14027071633)) (node (lf 123708011454609) (lf 206716307161192) (lf 1130496974353940492) (lf 123708011454609)) (node (lf 7449468971) (lf 3391803) (lf 138004682096708) (lf 7449468971)) (node (lf 35738356244535) (lf 125355869110316) (lf 35738356244535) (lf 35738356244535)))) (node (node (node (lf 4630618117) (lf 141300197744801) (lf 12080627764) (lf 4630618117)) (node (lf 50029725442067) (lf 1958055) (lf 15033172040) (lf 50029725442067)) (node (lf 12416508069) (lf 3383707) (lf 1130500273828397082) (lf 12416508069)) (node (lf 3959840787) (lf 3408249) (lf 3959840787) (lf 3959840787))) (node (node (lf 81000834017446539126980612) (lf 14765654221) (lf 12214403126) (lf 81000834017446539126980612)) (node (lf 86322065875085) (lf 630829) (lf 1032278) (lf 86322065875085)) (node (lf 32438747504683) (lf 3162391) (lf 1130496975964553252) (lf 32438747504683)) (node (lf 11437512784544503578646) (lf 7114014731) (lf 11437512784544503578646) (lf 11437512784544503578646))) (node (node (lf 5435957261) (lf 16711950549) (lf 12885426234) (lf 5435957261)) (node (lf 12819095703) (lf 2007221) (lf 1130500272620437512) (lf 12819095703)) (node (lf 95119232770189) (lf 3244331) (lf 138001058758704) (lf 95119232770189)) (node (lf 34638576050203) (lf 100067101294636) (lf 34638576050203) (lf 34638576050203))) (node (node (lf 46731190542357) (lf 1786014) (lf 12885491776) (lf 46731190542357)) (node (lf 2617548835) (lf 2056411) (lf 1130534357749841932) (lf 2617548835)) (node (lf 12819243183) (lf 3375425) (lf 855785093397463048) (lf 12819243183)) (node (lf 69823350956087) (lf 819754092120686644) (lf 69823350956087) (lf 69823350956087)))) (node (node (node (lf 188423) (lf 9445602263833815416992) (lf 1008906378532044854) (lf 188423)) (node (lf 85232590831888008332066826) (lf 1908965) (lf 1032264) (lf 85232590831888008332066826)) (node (lf 12416508041) (lf 3293449) (lf 1130517866014703642) (lf 12416508041)) (node (lf 169328347856932) (lf 3187075) (lf 169328347856932) (lf 169328347856932))) (node (node (lf 918828892453732493) (lf 5436465227) (lf 981884782781349942) (lf 918828892453732493)) (node (lf 8117414155484147122316) (lf 974931) (lf 15301689444) (lf 8117414155484147122316)) (node (lf 90068884532267569981440010) (lf 3195163) (lf 1130534359360454692) (lf 90068884532267569981440010)) (node (lf 9076653869361651925142) (lf 12885426200) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 3288604689) (lf 1794139) (lf 119852807815226) (lf 3288604689)) (node (lf 35736342732825) (lf 8523800663) (lf 137997836697608) (lf 35736342732825)) (node (lf 846773498580123788) (lf 3260721) (lf 138001461477438) (lf 846773498580123788)) (node (lf 1414162721943142426) (lf 8412580083304722071596) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 117110136348821) (lf 1843361) (lf 981890280339488832) (lf 117110136348821)) (node (lf 55528894341157) (lf 2105565) (lf 1130491477466808342) (lf 55528894341157)) (node (lf 16040452263) (lf 3195211) (lf 1044936279357980704) (lf 16040452263)) (node (lf 96114251527134608856825886) (lf 819754096684089396) (lf 96114251527134608856825886) (lf 96114251527134608856825886))))) (node (node (node (node (lf 286739) (lf 1581121) (lf 864790092957876276) (lf 286739)) (node (lf 84022336846697872777953286) (lf 17248821409) (lf 12885770304) (lf 84022336846697872777953286)) (node (lf 1368103) (lf 17249018049) (lf 1130507970141470742) (lf 1368103)) (node (lf 11879702701) (lf 3490135) (lf 11879702701) (lf 11879702701))) (node (node (lf 106507) (lf 57729796874249) (lf 7822284278442500816950) (lf 106507)) (node (lf 14631010459) (lf 7181262891) (lf 13691240524) (lf 14631010459)) (node (lf 12416491657) (lf 3162383) (lf 1130500274231050272) (lf 12416491657)) (node (lf 9002857885867424759972) (lf 3408255) (lf 9002857885867424759972) (lf 9002857885867424759972))) (node (node (lf 1433745) (lf 15034097808) (lf 1116992771199942710) (lf 1433745)) (node (lf 4228112411) (lf 2056439) (lf 1032298) (lf 4228112411)) (node (lf 26941055131685) (lf 3244321) (lf 137999849963558) (lf 26941055131685)) (node (lf 12953526455) (lf 105563585773596) (lf 12953526455) (lf 12953526455))) (node (node (lf 10805715081) (lf 15101304989) (lf 119855223881786) (lf 10805715081)) (node (lf 87046200935750735069642768) (lf 2023607) (lf 1130491476795719692) (lf 87046200935750735069642768)) (node (lf 4228259887) (lf 3359031) (lf 1130517868430622782) (lf 4228259887)) (node (lf 12685058205) (lf 918828889097732140) (lf 12685058205) (lf 12685058205)))) (node (node (node (lf 2483101701) (lf 175926222913568) (lf 125356405981236) (lf 2483101701)) (node (lf 18143619768341) (lf 134155989721252) (lf 1116998269160849472) (lf 18143619768341)) (node (lf 1324087980348203014) (lf 3227907) (lf 1130493676758532122) (lf 1324087980348203014)) (node (lf 3691421747) (lf 3359091) (lf 3691421747) (lf 3691421747))) (node (node (lf 1155085) (lf 12175328519692063694858) (lf 105565330604086) (lf 1155085)) (node (lf 18143888236557) (lf 876589) (lf 14228111444) (lf 18143888236557)) (node (lf 15637880969) (lf 3293455) (lf 1130517866417356832) (lf 15637880969)) (node (lf 34638307680279) (lf 112155286781959) (lf 34638307680279) (lf 34638307680279))) (node (node (lf 1140957193) (lf 186922681647124) (lf 981890277923356730) (lf 1140957193)) (node (lf 10671579287) (lf 2040053) (lf 1130491476527284232) (lf 10671579287)) (node (lf 26941055082509) (lf 3260711) (lf 1130507971483648042) (lf 26941055082509)) (node (lf 16711622837) (lf 10469851164) (lf 16711622837) (lf 16711622837))) (node (node (lf 1812127763) (lf 1835226) (lf 868410) (lf 1812127763)) (node (lf 1008911880453079196) (lf 25233924214) (lf 1130500272888872972) (lf 1008911880453079196)) (node (lf 4228243495) (lf 3244351) (lf 138004682096714) (lf 4228243495)) (node (lf 35738356244527) (lf 11543593004) (lf 35738356244527) (lf 35738356244527)))) (node (node (node (lf 2483200005) (lf 9445602264933595545776) (lf 864791188308705334) (lf 2483200005)) (node (lf 50031738724379) (lf 135255904026790) (lf 15301640264) (lf 50031738724379)) (node (lf 11208532105) (lf 3178761) (lf 138001058578458) (lf 11208532105)) (node (lf 12282405043) (lf 3424633) (lf 12282405043) (lf 12282405043))) (node (node (lf 112710479126669) (lf 13960323212) (lf 116560447045686) (lf 112710479126669)) (node (lf 88521223348365) (lf 1957999) (lf 125358956118106) (lf 88521223348365)) (node (lf 58827831877675) (lf 3227927) (lf 1130500274499485732) (lf 58827831877675)) (node (lf 105015777091751) (lf 8456585227) (lf 105015777091751) (lf 105015777091751))) (node (node (lf 2214731785) (lf 1835220) (lf 1116998268757737530) (lf 2214731785)) (node (lf 1302679) (lf 8523817079) (lf 138001058430984) (lf 1302679)) (node (lf 97318390243469) (lf 3309867) (lf 1130507971886301232) (lf 97318390243469)) (node (lf 1414164371814629418) (lf 864785690750566444) (lf 1414164371814629418) (lf 1414164371814629418))) (node (node (lf 46732801155093) (lf 1843297) (lf 116561118134336) (lf 46732801155093)) (node (lf 2885984291) (lf 2105595) (lf 1130494775867523092) (lf 2885984291)) (node (lf 16040468655) (lf 3440961) (lf 936849886690279432) (lf 16040468655)) (node (lf 34638576148527) (lf 7084369478396991160372) (lf 34638576148527) (lf 34638576148527)))) (node (node (node (lf 319495) (lf 55531042054213) (lf 1026920777309962294) (lf 319495)) (node (lf 85232590957989897477251082) (lf 2040041) (lf 1026932872340865100) (lf 85232590957989897477251082)) (node (lf 15637880999) (lf 3178765) (lf 1130534358689366042) (lf 15637880999)) (node (lf 169328347856916) (lf 3219847) (lf 169328347856916) (lf 169328347856916))) (node (node (lf 385041) (lf 7449747535) (lf 1008906380545622070) (lf 385041)) (node (lf 8117414157133615890572) (lf 974899) (lf 125352782151780) (lf 8117414157133615890572)) (node (lf 11678351531) (lf 3244315) (lf 1130496976098770982) (lf 11678351531)) (node (lf 9076626847213796245654) (lf 589848) (lf 9076626847213796245654) (lf 9076626847213796245654))) (node (node (lf 5436219409) (lf 137453719216282) (lf 589882) (lf 5436219409)) (node (lf 53328528777241) (lf 8523800631) (lf 1130517864806744072) (lf 53328528777241)) (node (lf 846771849111306380) (lf 3375413) (lf 16845832266) (lf 846771849111306380)) (node (lf 12953559221) (lf 864785693569187884) (lf 12953559221) (lf 12953559221))) (node (node (lf 12080873621) (lf 17248821457) (lf 123158187999296) (lf 12080873621)) (node (lf 12148121765) (lf 1153058959936684220) (lf 1130493676490096662) (lf 12148121765)) (node (lf 1450033) (lf 3342673) (lf 114361557975108) (lf 1450033)) (node (lf 105565935550638) (lf 864790088797077556) (lf 105565935550638) (lf 105565935550638))))) (node (node (node (node (lf 9518673074317735018500) (lf 35738356162593) (lf 12080185396) (lf 9518673074317735018500)) (node (lf 12215107735) (lf 6778806309) (lf 1116998268758081600) (lf 12215107735)) (node (lf 10846928735012479320070) (lf 17248821441) (lf 137998776221718) (lf 10846928735012479320070)) (node (lf 12953460911) (lf 3318163) (lf 12953460911) (lf 12953460911))) (node (node (lf 221195) (lf 58829979623499) (lf 8043645207327418089526) (lf 221195)) (node (lf 14631026843) (lf 61030076604459) (lf 14227783764) (lf 14631026843)) (node (lf 12416589961) (lf 3211535) (lf 138001058627616) (lf 12416589961)) (node (lf 9002857885867424759956) (lf 3441023) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 1433759) (lf 5839167571) (lf 100064014712886) (lf 1433759)) (node (lf 10805829787) (lf 2023603) (lf 1130480481410842632) (lf 10805829787)) (node (lf 26941055131661) (lf 3277089) (lf 1130534359494672422) (lf 26941055131661)) (node (lf 16711622839) (lf 10469572636) (lf 16711622839) (lf 16711622839))) (node (node (lf 11879456905) (lf 14832804045) (lf 15033172026) (lf 11879456905)) (node (lf 87046201075363972919787536) (lf 2039929) (lf 1130493675819008012) (lf 87046201075363972919787536)) (node (lf 3154468903) (lf 3424567) (lf 1130531062570352702) (lf 3154468903)) (node (lf 12684992669) (lf 112161729380396) (lf 12684992669) (lf 12684992669)))) (node (node (node (lf 4630585349) (lf 106115691421857) (lf 12080463924) (lf 4630585349)) (node (lf 18143619768329) (lf 134155989721252) (lf 14227767368) (lf 18143619768329)) (node (lf 1499303) (lf 3293443) (lf 1130494776270176282) (lf 1499303)) (node (lf 3959857203) (lf 3252619) (lf 3959857203) (lf 3959857203))) (node (node (lf 42334217805837) (lf 1679437) (lf 9150449851752004452406) (lf 42334217805837)) (node (lf 1279039888305586188) (lf 827469) (lf 15033172054) (lf 1279039888305586188)) (node (lf 828759099600830600) (lf 3178773) (lf 1130534359092019232) (lf 828759099600830600)) (node (lf 34638307581975) (lf 119852807700487) (lf 34638307581975) (lf 34638307581975))) (node (node (lf 2214731789) (lf 134155184283796) (lf 1008911876090232890) (lf 2214731789)) (node (lf 12819095707) (lf 2007269) (lf 1130494775062216712) (lf 12819095707)) (node (lf 97318390292645) (lf 3309863) (lf 138000118399018) (lf 97318390292645)) (node (lf 16711688377) (lf 98967589650476) (lf 16711688377) (lf 16711688377))) (node (node (lf 1220629) (lf 15034171550) (lf 8456585274) (lf 1220629)) (node (lf 1008911880453079184) (lf 25233924200) (lf 1130507969470382092) (lf 1008911880453079184)) (node (lf 7449600047) (lf 3277119) (lf 1130534362313244752) (lf 7449600047)) (node (lf 35738356244511) (lf 94566456573996) (lf 35738356244511) (lf 35738356244511)))) (node (node (node (lf 4630814725) (lf 9445602264933595545760) (lf 954863182198292534) (lf 4630814725)) (node (lf 50031738707987) (lf 1908841) (lf 868424) (lf 50031738707987)) (node (lf 12416589991) (lf 3211529) (lf 1130507970409906202) (lf 12416589991)) (node (lf 12215287987) (lf 3449251) (lf 12215287987) (lf 12215287987))) (node (node (lf 112711552966797) (lf 120960239378572) (lf 954863185017077814) (lf 112711552966797)) (node (lf 8117414157133615939732) (lf 69826438324303) (lf 14630600794) (lf 8117414157133615939732)) (node (lf 90067113590792198824411146) (lf 3277079) (lf 1130507971080994852) (lf 90067113590792198824411146)) (node (lf 7010591510958326464662) (lf 10469212184) (lf 7010591510958326464662) (lf 7010591510958326464662))) (node (node (lf 3288473609) (lf 2031828) (lf 105561572507706) (lf 3288473609)) (node (lf 1564831) (lf 8121147479) (lf 1130507969201946632) (lf 1564831)) (node (lf 846773498580123812) (lf 3178801) (lf 138000521052208) (lf 846773498580123812)) (node (lf 1414164371814629402) (lf 94565114003500) (lf 1414164371814629402) (lf 1414164371814629402))) (node (node (lf 46732801187861) (lf 15101305041) (lf 954868682575216704) (lf 46732801187861)) (node (lf 2886000675) (lf 2056413) (lf 1130507970007253012) (lf 2886000675)) (node (lf 11745452199) (lf 3522881) (lf 855785094336987158) (lf 11745452199)) (node (lf 69823216705591) (lf 819754095341912116) (lf 69823216705591) (lf 69823216705591)))) (node (node (node (lf 9739988966106397196292) (lf 57729796874309) (lf 100062672142390) (lf 9739988966106397196292)) (node (lf 85232590957989897410068490) (lf 16712016101) (lf 125358016593996) (lf 85232590957989897410068490)) (node (lf 12416589989) (lf 3260685) (lf 1130493677161185312) (lf 12416589989)) (node (lf 169328347742228) (lf 3416479) (lf 169328347742228) (lf 169328347742228))) (node (node (lf 647215) (lf 7449731147) (lf 1026920777712959542) (lf 647215)) (node (lf 1302559) (lf 679987) (lf 136354743648356) (lf 1302559)) (node (lf 1409195) (lf 3391773) (lf 1130500274633703462) (lf 1409195)) (node (lf 9076653869361651826838) (lf 15033171992) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 9731940489) (lf 14832853205) (lf 13690830906) (lf 9731940489)) (node (lf 53330676293661) (lf 7986667575) (lf 1130531058946473992) (lf 53330676293661)) (node (lf 846773498580074636) (lf 3391797) (lf 138004682702958) (lf 846773498580074636)) (node (lf 12953559213) (lf 105564659515436) (lf 12953559213) (lf 12953559213))) (node (node (lf 14228357269) (lf 15101206689) (lf 1008911878103760960) (lf 14228357269)) (node (lf 15369347237) (lf 210015244697710) (lf 1130494776001740822) (lf 15369347237)) (node (lf 11215908654132681342992) (lf 3391829) (lf 1044949475108126800) (lf 11215908654132681342992)) (node (lf 105565935550622) (lf 98964502691892) (lf 105565935550622) (lf 105565935550622))))))
set_option maxRecDepth 524288 in
private def p11077 : Prog := (q (q (ReplayFast.packedGroup 6 0x3ee16a82ea819f0e5c1ca40c9870a0e241d440a5873e0dfa035c18f0339002e053800a809705042a64049840a0484067846e8017002c023859e80171684052800b05f20bd4035850f0092012c065821880d7145c17c82f5028201ac06483d707de07c41ee81c50429032617c80c880d7145c17c806b0193055c0898514810f0484228406b82660f5a025c0a50b420be417a81050092081410a8219038a029428985a10a2e059400582f30096045c1a4839b06ae05fc02e827f0a35012e2d08517035e021c27c40498a1e029428985a10a2e0594005804908de0ecc22881f3022e0d2c1c7835302720432024c0fb0a1603242d0850f014a144c28b800b0092012c02b80230995012609081ab003a059408e81f103de045c1a78387065a01241da80408093012415c806b0a3a08f428d4117803a045a08ec01d02fe0d641c7834b022f1674086c1410a2103ee2d0850f003a0294289851702ca002c103805b08a212240bf81f706b20e3c1a5810c8193168408b80fb0192142a08bc50f0a2e0b2416284f9038206bc090841e81f7029428985a10a2e0b24162820708a2048406a81c0814b002c2d0846d014a145c08e81f10989029623682c9058a029407d81170382047c090818902670fbc0fb83d0824304840f581f70911048622381f10855047e16180fb023e04a414680a505920b1408b81c10a6e159c08e8121051210fa090c46d02fa064409081d6823b0474242412184120dcc1b4411d83120fb207dc0a508da0b2416281bb01f606241f7811d07a103ee16482c5037611b407d842b091204760fb855a81f70b2416281bb08da156c0f881eb088d033e0f9841e819b16440cd400b801611b2063c2db060102ce0c7819a8017029c00540b18ab6044c08b8537028a1552053c0d103fd028e2b1823f0ad101e606782028017002c2d08516801702cc03c81e900160da41d1839106ba050c17c82c9058a0bd405380b103e2031c05180a5037610ac10a8187027a152a058c07903d202c405280a2818f0b0c06381c5038e070c244848708060b54175819b052e03e414680cc818f0b0c223842b0b7e073c0cd844501f203ec16a82eb087e0a5c14640a780f207a416482c5014d002e16482c5001607a403c81db0322029e0c780a3014a02c40f880c7014e044c2df81c10855029e05282f905e60b2416282f5037610ac0538216818f0b2416280c70b7e09f40dd83f6818f0be416182c9080610ac0e181a48147050c09f851080f304cc05180c7098a07c408e851500f2044c08f84cb0a1e144c00c80570b3a0c2c1a4411d8a1a05142898515058604a414680cd085610fc07d85be819b07140e1840301f61202063c0a303d20be417a81ab03ee07ac24480c70a2a044c08f850f043206bc27c80c9010d031e16182c90a1a09f40a284110a2603ec25e828d02521452051c0a3016707dc26240a3814a07440f482c9058a02c40f880a301f202cc08981c1085616fc0e7844503360b5405a40b3814a050c16482c50165028e052814305920b1405180b3837616a2051c2c90146070c13e842a8147029405882f905860bd405983f70856073c22282d5019a051407d814b087e0a34094821909da031c05140cd833602d61b1837907320bb2059c2c305920b140e081c5023a0a34158848081630b0c16482c5088e06ec0e08113023a0a3415884bc8017075c0ec81930322063c099800a802b02d410d400b8016168400a4079824e049428981450a1900560a1851709ae029428280cd09de017c01c80b3016213dc294808d014a141402f8039016214a406080b309ee006c0428333066e0e6c1c5832f069a01e42ce80150a86045429b40cd8296051c29b81210aa9002e17985a10a2e002c29480a7818e029a005c0a50a0a0154047800a814b03340ff400b8016006400f8315062e0e6c1ce8349066216742a1807909de052c0a385370222155203cc2f3016613dc03c80a9014902ce17980b280170bcc004800b09de13dc059c0b3014916fe0e281c907ed02d603080b48b7b144415385188b7705840b1853c8b73010c01c44e78b72139c27545b9829a051c2994319871e0c622dbc23f0a8916d602085b3864a0c2e18583570305139e0a284e68b330b1414a41818b320602069c0d30b3d16c6074821a8b5f017c01145ad825a0a52137c0e904dd16ae11f855684f709ec13740ef84f603ba000c01f000202122d4c42107a604d422145a7871e0cd22d2c2a70a0d00a601380290a21165e02e805709b902d605a80388ad7006c0068055011e007c02085970629005e07a80290ad6005c00341b5842206d40fe40a38162028a100c0d70401028e17980a28b47021400f833307360c522d0c0d70b3f0bcc139459d81ee041a2cdc17f0b3301041ab859787360c922cac0d70405164e05480ad007213ca0ffc2f3014d07f60ff804703f90e862c5831386260e822c2c58506d116461c9835f873e0d7a189c31307220bb2123c2470499163e06b82708b1b0afc0ce437386260dca2c5c2dd06010d961d183648b1306340ce4587810606ca2c2c3a307210c46188836703650a2e167828a8497091c125427d85a607240ee81a481e3019401140ed81e2010c076427784fa09dc17e427f819609fc137406980d2008a2c1c3a30741160616c82ec879f0f3c1568101081d0f3e07f8101079d) (q (ReplayFast.packedGroup 6 0x104194838f066a0c941cd8341012e1534291850101c6018c101410785260002072c54d02d615a2040c081011e0392007c00f0a4502e628084e309fa16e407a80b881ef000408680d10017002c2de851c81e70a9c116400f81a200040868511017e006400740e38002043429180d10a2202fc00c84eb015a003e06a8501011e021400781eb01c503060b4816e8157023c0074097812e02ac06b85548157025c02380ab0b560ae42ac40ab8002043404b854902d2034428981d3005202fc00c8041064e0e741a8837b0aae0a4c2ac82a702720acc1154097808e0ae404b80ab019614ba055c01901a2000404b85a1021a013408380ab05460302055c029001602ac060c0cb0a4502ae05f81d301560d441ce8327008202c606581668157052409c409785ea0be406c80010b42086408680d105e602ac058848b08f2114c24281350a22153404b809503ee0354280808f018102c6086820701621532055c001021a011c15c85a1009a0bd417c80d90432034405f8019015600a42cd848b08a6121415b81870ad102ae1038569015608fc2b140ab81a200040868029017e00640c0408181aa141202cc20703a60f52026c16102ca153200fc041040e16ca000c00101aa13fc06b8505019613ec16482c50382007c0248009009a034427c802702da015405f801900b20d3c1c3832d008208a4283405982da042200fc00101aa13fc02680d70a0a05b400c801f0211013602380f703dd007e00c800101aa035c28280d109f213fc06584fb00aa007c0b6834907360d5c02681830335013606a8001019613ec02a80d109f2009c27f80d70a0a05b405f8019069e0e1c196804106960e3c1b683530642011c026850101ee074c0fd813b056e06ea026c0d101aa13e401380cb09f60154023813d02a2050c08584e2803f05b405f804703fe0d2c1c7836d03f2074c0f74001817e011c00c82c9058a0204000801f01e6053c0f4816d035e07040558177009a032c02c81d909ca0d2c0a8838f0a460db40254177817e06bc0b680ab004e011c00c80cb03b20d3c1c3832d0082075c0b3c23f0a5501660d780ab03d20be417a80cb0432001c02c842a82c7050c09e40ab81a202aa0a9c0470571053e000810681e7000407981078196035c29440f3803e000404080d105920b140f481af0382074402480ab00b306bc0b680588173050c09b40598196009c05f801905e614ac136822904f214b402c804106520e3c1a581d88157032c285401f8002032c290400985e607440f581f308c9001e179842708f607dc226400181ae0004047805501a202fc00c80070012058c00f85170aaa01b404280c1066602a4056839b024213bc18a802100c6003429b401f817e001c004808f00aa05b40834009800e0344000808f00aa02fc02380190a1e150c03680850012030419a84e901520e3c1b685b9003e14f40b4804b83a607e2003c0d901a200040478055008e0064003850f0a8606c40d6800909d202e405480ab0b72007c02580d10a1e150c29e81d302d2050c27a8541004e02fc00c82f905ea14fc10c815703460ff40ce836306f20eac22b859b0b6e0bfa00fc143003205440a9853f0a620594006817f003e0c641ac40b9801213a4068850f0002023c02a80bf008e038c007834703ea074c1c5853d06b604f40a8814302fe14fa004c0d10a1e009c000808f00aa02fc02380ad01c6003c1a381d3071614f418f813d02860024018404b804e02fc023815100c614f4298816903a603d42dc8143026e0ae41a88547073a16dc0a7400f80da009c07980988003081400081ab03fa02e4003c1af0242012c068851700da009c04780550032003c010831507360c24003400f801e1582025c04701ee012a090c2f304da048413c8564824308842b040f385e60cec1ce834301cb039413a826c8173081400081ab03fa023c2a181eb03e60ee2000c08f00aa034405f8019017200042878027010a0ccc19b839b07160c5419580f300820484298800d003d048602a80430032007c00484e900c600e429f81530b75042e00481ec81e7035c2a1820702ee14fa000c08f00aa034405f81630412144c000850d0242059c2884001811e015405f801901e600041c3834f0215058e047805502c6041a104c019011e02fc11e41ed815a00c20b3c167020d02e60f682f905ee036406880b90032023c05f8209047b0214199839b062a0cdc1c5834d011e015400c801f0006042a104c08f00aa034405f8047020e058c0b3851302a214420f6c0d10152023c02a8081017e0064287802700da021419b833507160e3c195833d0132026c2a28027017e0b2416280d70382150c02481ed045201020b0c16902c215520b7c16f0aa1080e2b58532822714ec089855e83ff011c2ce81ef828214020ecc0470b3a05042914107803200041c3834f020e001400185a28003006418d83390001075e15c852e83a30bcc21d81f1083106ee15c8508833715540d7850280f305cc03c4193809211420c3c1870a39022606a8088830f074c2a8415182a204f20bbc5b70a8e05d60ba82b8829f0c9c02041338a92074c2aa40cf819e0832090c14f027d02160368084823f07c4104411d873e0daa060c01900aa030407180850b4e0d1208bc37d06e20c8a031c06302aa00e2067c0cf06e904360bb8140820b0d540038387061d) (ReplayFast.packedGroup 6 0x3a410b404f831e076a026c261005d012e0f2801c8093065400e4047831e0752019c1b7058e06fa012c025006501061cb8366807f0e7c19f403d86f20dda01dc37906c500e61c4838080630e8c1c682c0805f0bcc12e402b859e0a3a014c2cf0521009e168824e80430b4c0d3401f85a606a200ec2d30349006e16682f08003000426e40198002136a00bc00109b1004600084d0801f0004263400d8002137a005c1e302ad0026004800502e61652004c005058a0b2400480d303790026002817304220802002c0a70009001e00084d4800b000400380050996046c28a400580120014003800109ae046c2ad400585ea0be40058219000e0434000800d000a136a006c2f9000e002c17a8219001a01a4007800700160bd417c8219001a005c2d78010802f08ec11f856e8023001c086800b05ea0be410c800f002e074c17b82f3046e00441d783b1044e0eb2008c2f9000e043400582f50432003408a800f002e031401780290021005e2a485510a46081c15084848023004400b852500a2139200bc05b009e13b2008c041064a0e6c18e80170a4a14d427680ad0022052c018401789ce0602007c00f000d0036086800109a6003c00b400b800e000400680070002002c00d8007023200042708001021a006200dc00702e20ae2006c11909ad002e08c84da800f0024003850f003a1464015800b0a2e0034289850b0186016c02a851d047e007a004c2f3019609ea003c00700aa16642ad8001025a135a003c001000e008402a800b000e0b2416280090076006c0dc802705420122013c453091607dc216401b804e0314005800d00aa001c179827f0012032c01d823f003600e401e806501dd00f6179827f007a018406580ee807b000426e82f7098e08dc118845f03e2129201cc2c50071006e00d85528077000407884e080130bd4179827f001a031401382f9058a081410a8009047e006c01cc5ad0002133c2cb801d0b69006e00082c50b5a134a00cc4d103a600f2004c20505e609fc065800109c215642b78065024a08ec02e8019001213cc0a1826f0071006629d8051029a0022003c05500160034062802705f20b2416282f50432167c02380070a8a155c2b6852b003a081c02d80d50382141c04381af082a10c40e982b70a9e058c2cd40078b3e011c005805501aa050400340098a8e00742cd400785920b140e082f505f20864006803b000e1484291852f09f606bc00c4007800e0314013820700b6021c114800900360104195838b06de0a8406285470aa206bc025403b807604cc0c940178002138426884cd054e074c00b402181e2136a002c52b000a017c000802309b500162a7855705f20012005c59f008e00840ba81410015008601f80210002136c093855c8043167c023814105920b1402681c100aa0084095829480ab054c2cf403f800200fa026c0d50b3d00660e980188043000426881d3004100fe01f84d68043000426784c90042138201fc1270ab500f6153846c80130024284403b8aae15241538558805f0584026854880130a9c28040078012001a010c1af00330a9c20f4017840e1142007c17b05710006179800104e500360b2816d0a7d0016278815b028e0162001c179057100060238001057203da000c0cb0006015c02a80010a4a00140da8526800b000c02a852b0002043429181530a5e0a9c02b8525007a0344014852903a6035427d806d000a044428f40058032003407a81050275000e0008003052603da001c0cb00060344000810d005202fc00c82f301ae035401f8153000a003c00b833b073a0c9c02080850146074c232846301560adc29740178136027403681d30a09003e00080d7007e03440868029017e0064010800f008100160a980d501ae000c0688001021a00a405f801905e602a40178005010a028c03681d308ca118c04f82b7067a0e3c186801702250016054802f02a6000406b803f01aa000c068810d005202fc021801900820c9c1ce833b06a20dec002803b00da027c0e980f30ac500ee0798506805f054c00080d7007e0354086802101c5001629785690b26074c0a1809f000a04da001c0cb000202fc06b80d5000600fc01780810526028c0e98085015600ea042c509047e141a040c10d0526008201fc03f02d205ac1498568807f04342a68293018100be00180d501a200040868029017e00640208327073a0cec1a88293001e00bc04c800500da04ec2d28508805f000c007832507360d0406b80bf05e6074c0408528801f0ca41c78335064a0e6c1a080d700020434007854c8007000c0a9802f007702c4297402f80020434010803f01260254054809701a200a40218019015a00bc11f84f100c616e429c8143001a03d40828136805f02b401f8093012a15b42c984f30452050c0aa81390a76005c1a9838f061900862a7823f0aa1000e06b8001021a041c00180c101c9000e06b80d5020e025405480d10002043401480bf008600640208325064e0ca41cd839d071e0c541a0835106f60cd407180030a5e14ac153822b027208bc017814300761392001c0950152035406b809701a200040868029017e006417980ad0172023c04281ab04da09d407381090546023c0688001021a00a400c813b0092000c0908020821306ac2b4856d054a012205cc4e300c602e2071c0d10002043401480bf0032))) (q (q (ReplayFast.packedGroup 6 0x46c0f881f3082d0036005810a8013002400f80fd0012031400f4009801a008c2d78067026600340118009003a040400740098012098c013800d00460684014800f808603dc0268272801b003402f807f0131003602f805b05920024131800d050a04b2006c00104a6022c05481fd0016046404780de8013017c0048045015202c2004c02f04d9000600080090396045c12a800d02ca048c04e82c500d100360e5804b059201a2004c00103ba072412c80e904ca0594028825700f6008403c80b6800b090c11c8035048900060e481dd0002008c0c58065015e030412c40018126026c1318001012e0b2402a400180c6024c0ee809b04c6009c0028307002a0024080825303ba098c1838275046a015409b813f001a005c000800f002200640828013043e014c06880248013026c0ee830705a60a0c10d8111001209da031c0930136098c0ee830705a6048c10d80b9042900560318014818b0404073409b84b2026c04940c183ba072c182821a817f04ec073401f80fe007a05cc5a1027102be18380ea8137094c2c780cb0225024e04f8256810f0b840e6810680e7036c015403f855a0f7a015c3c501c20f22005c00b005a056a005c00300e2002c015803e80e300b405c402b853600ac057400b80160166073802d85360a2a005c06101a60bbc1c9835f005a002c15480f301be01c4060400b8006002c06f8071018900b600180d30171002e03080ef081d000e02f8003000b06240e4800a8007000c02f80d300e60014016804581fa026403f815d00b206140a0402d809203f40f1812900b200b2005c0fd0016043407e812f0b5e008c04d80450281000e0b4805f0006001602f807303c6012417382d303fa099c12c800504ee08ca039c08700bf051c073403f81ce02c401b82d905da02bc049839901f201bc01e80d700be030a001c1c903ba03f40c4805b0006055a016c0df0186031406d815b05b200b403980bf095500b617680cf072605f401f802d02bd028e06980a2810f034c058406180c2034c04380f900c202b41e780af0212110a043c08700c3059c0a780ad08820184235416782ce13020b4c2e704ad02b60568297051500be12f802e82cf0a6424d40ad815a053e14c80d4821f0aa425840ad821e0a5c26082e5015a0ad414a40eb81d6053a090c083024104f60c4813d01ad0336037805f80be033402c415d83ce00dc0ae4165860e07842d8413584be009a02cc1e700b1045e03d8134820b04142614025847608c412081170049040e14f8102808f11cc24c849b080e011c22e409983c60262015c0f90055058e0f981f107e5049e09383fe82c30aa4236415b88820aa422140df87820aa41e140a1877e0eec06f83b680070b1c0868003052900be050802e82b3099c013413b853e04ea042c1eb010905561228153808609c2065c0cb04e102160c880848067043c01940f583be062407a408f811e15ca0a8c1970595031e0f880c6829f062c10d4113860a0774089406983ca01a2024c1e301fa0122028c30703c20142096c2d30259049604f825882330464092414d885207dc227414b83e207cc20d4149886e11840f58476828f0404014408f8af2023c2bb404d814201320a1c2cd05a2095a081c2e3020504de16882f3026d032616d80c9018d04d613480268093070c02440d1826a1164113845a81430344050413d8b5e04ba09dc1010055008603d802080db0b74036858a8273084c10782fc82430b6c03680c6815702ac090408d811a082a018c18f006104de12f82fc8077029c0c7803a826703f40af405b83c6016a096c1e305f904ae26182ab09450496092848c824f07ac1fd405785ba015a092c47103d61122090c1f10415046608c8120815b0b54056412188aa07dc217411b889607dc212411983e607c4211406984ca01a208ac3f503ee0ff202ac30700a9044e0e5821681930324128409f839e027a073c0e7055a0aa41f5403b80ea00ea051c0a305560ab41f3410b89860ab41f84109855a0f4a083c29d0035027e14e809e820b12ec14c849681cf12ec15883ec81b3039c0cf4093831a024a066c17d01b102be0668580805b00b405740d981b20832081c1c7003503de07b810305620abc1f2410387d20acc24e40f785560aa415683e281eb03fc0ab40cd831a0332079c06b033a063420e40d783be035a077c2ef07260d7c035819d031a107a073c59105dd00ce0e2803281ab125c154849481230354261404f8122013a034c2cd00d1033e06782ec808f07c407d8585008d02f61c9835f014a02f2072c0cd05dd038e10e824a81af06240af40d5855212fa069c0ff0051030e0618484818b03041e640c38552120a060c2a9079502fe15484a8817b163412640b9881a0aa4207406185ba018205ac1f30b1502c605884bb055e1282058c2ab0552127a056c31305fd025604a82ee815700f41d5405f83ce017a054c1030051029e03a82468147128415983ec81030aec15e8080813f0b8404ec3050035026e07e8158813303f400f409783ba007204ac39306be01aa049c0b50339021e14b802a810b0b7c2c34081849a00ee0ce803b070501b618883a680ab0b4c02a405d83be0172034c30305f900860ca81e5004101860fb83a080bf09ac01b80bc80bb062410d405b81fa007202cc03702bd015e0c681f3036501560ee82fc80a3) (ReplayFast.packedGroup 5 0x4006401f8002007a019c0010185003e000800e800f0b84003402f800211d2015c00101d900a600084048037006c00340258002058c08a4015800e0a7400a4023800e002c2bf802504a615f402680230ae90096003800b05c2006c18182548047054c011402184a6001a00ec1c7000d002e14e80068003027c005809f0001005e023806c802b095c18182570056006a009c25f0091004617980488003000406980908017000408540078086000600a81690006005c00982ad002200540058035072604741af80070006000400e8021080200bc1ed4021802200740738015001602b4001802500e10076008800108d5004e00880010975004600a8169001602b4001802901f2056403780d900e1001e005803507260d7c0038003009600440734007801600740e2801305ea001c0788020803b071400e4011806601c2000c2a90962002c01a8393014a0004071804506be0aa4255801100de01ac2364011826a0114005803507260d7c1c8804902c202cc087828705ae0042017c0b300d603e4017404f82860542024c049005a12d2026c2230001012e1ec82ad08d9009e037802680930aa425b4047857e0322017c06f005d01160018070807f00fc20540438122034c085403f80d6119a01bc003081500d605682ee806702cc07c8028805f09ac0f38037005e0572018c225000100be05d8131009d00960c782ef012a0394012839880570b8412b401f803e0282012c0f9007a0332010c1c500b9002612d826c8003000401280610931000624d80d5001211cc0008407004a126407d839306be00a407c80208013009424c80fb07260d7c06a8003080e0024010c0b308b900261028025093203ec1cc803d00120f1c07c80a308ba011c08f8131028a05741f0400980420054012849900c200240ac806f012a1172004c02509320184004848e804b0ef4010845d031e126c0128433092207dc0904025804a124c06a849b02060c1423980e1092202ac063402589220094129848e804b000c203803b077900860018406803f00ac06e807308f9004e0e28125060e004c02e80e68027004c1078125060e0a040a182fc803b03fc07a810d0279006601f8484802f01f40ac4015814602c2009c089006500461248030801301dc04080bd05d1000e0018009009202fa001c0090092000c085400d8022052c0a64009828e002c00481cd01210026004813b0025002600481e30019004e00481e301cd002600980170012099400a802704ad00560098017002a002200bc303010d005603d82568027004c004826b000b001411940138026002c0954013827602c2008c46908fe07ac21e400f8292)) (q (ReplayFast.packedGroup 3 0x102404180170825003600283f88013001400c4001808a00240008005087200ec21040098002001c00284348003002400080d3006500260038009094e001c2c4835d06ca020c042805708c100262c4836100720d742c180a7016a12ca003c005000e003413a80090022000c027400d802600840064013804212bc010803700420024009819909720b6c18083a506be009c01f400b831a0e941d383ab06be010401e819d011a015a002c01d005a02c400a801f000e002c00d82fb0009007e003800b00360bec00a801f02aa008a00fc02b003e15ec01885710b5e08e200ac021002900660128127005100060008018801b) (ReplayFast.packedGroup 1 0x16406980df000600140038001001201d425680070012000403a802f001a10d4005858a801b001c004800100ea003a004c009001a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11077 : (runProg 5 (evenMask 217) (s11077,get4 s11077 0) p11077).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h76 h84 h93 h99 h100 h108 h111 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u103 := (R u111 (R u99 (R u71 Z2021 71) 99) 111)
  have u107 := (R u111 (R u108 (R u99 Z2220 99) 108) 111)
  have u44 := (R u108 Z2242 108)
  have u47 := (R u111 Z2401 111)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u97 := (R (R (R (R u99 (R Z1813 u67 67) 99) u100 100) u103 103) u107 107)
  have u115 := (R (R (R (R u99 (R Z1816 u67 67) 99) u100 100) u103 103) u107 107)
  have u113 := (R u121 (R u115 (R u97 Z2547 97) 115) 121)
  have u51 := (R u115 Z2613 115)
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u81 := (R u97 (R u65 Z33 65) 97)
  have u33 := (R u97 Z1659 97)
  have u98 := (R u99 (R u97 (R u65 Z1689 65) 97) 99)
  have u101 := (R u99 (R u97 (R u65 Z1698 65) 97) 99)
  have u105 := (R u99 (R u97 (R u65 Z1700 65) 97) 99)
  have good : Claims4 f s11077 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1603 u93 93) u127 127),Z5346,(R u1 Z5 1)⟩,⟨Z493,(R u108 Z2493 108),(R Z5639 u117 117),Z493⟩,⟨(R u84 Z905 84),(R (R (R Z3234 u47 47) u61 61) u64 64),Z6188,(R u84 Z905 84)⟩,⟨(R (R Z1205 u20 20) u56 56),Z3713,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨Z163,Z1831,(R (R (R Z5428 u56 56) u93 93) u120 120),Z163⟩,⟨(R (R (R Z646 u69 69) u73 73) u93 93),(R u54 Z2722 54),(R (R (R Z5747 u56 56) u117 117) u120 120),(R (R (R Z646 u69 69) u73 73) u93 93)⟩,⟨(R u84 Z1008 84),Z3378,Z6300,(R u84 Z1008 84)⟩,⟨Z1322,Z3880,Z1322,Z1322⟩⟩,⟨⟨(R u7 Z317 7),Z2052,(R (R Z5496 u56 56) u120 120),(R u7 Z317 7)⟩,⟨(R u7 Z710 7),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u7 Z710 7)⟩,⟨(R (R (R (R Z1075 u69 69) u81 81) u93 93) u117 117),Z3469,(R Z6412 u28 28),(R (R (R (R Z1075 u69 69) u81 81) u93 93) u117 117)⟩,⟨Z1393,(R (R (R Z4891 u56 56) u76 76) u120 120),Z1393,Z1393⟩⟩,⟨⟨(R u71 Z362 71),(R u126 Z2382 126),(R (R Z5550 u93 93) u127 127),(R u71 Z362 71)⟩,⟨Z777,(R u121 (R u115 Z3046 115) 121),Z6028,Z777⟩,⟨(R u7 Z1132 7),Z3569,(R Z6572 u98 98),(R u7 Z1132 7)⟩,⟨(R u126 Z1542 126),(R (R (R Z5255 u56 56) u100 100) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5387 u56 56) u107 107) u120 120),(R u1 Z36 1)⟩,⟨(R (R (R (R Z541 u67 67) u73 73) u76 76) u107 107),(R u54 Z2573 54),(R (R Z5649 u117 117) u127 127),(R (R (R (R Z541 u67 67) u73 73) u76 76) u107 107)⟩,⟨(R (R Z940 u20 20) u51 51),Z3317,Z6232,(R (R Z940 u20 20) u51 51)⟩,⟨(R u84 Z1219 84),Z3763,(R u84 Z1219 84),(R u84 Z1219 84)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1885,Z5436,(R u7 (R u1 Z206 1) 7)⟩,⟨Z652,(R u62 (R u54 Z2777 54) 62),(R (R Z5776 u56 56) u120 120),Z652⟩,⟨(R u84 Z1014 84),Z3385,Z6316,(R u84 Z1014 84)⟩,⟨Z1340,Z3885,Z1340,Z1340⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u57 Z2095 57),(R Z5508 u127 127),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u71 Z736 71),(R u121 Z2960 121),Z5964,(R u71 Z736 71)⟩,⟨(R u54 Z1080 54),Z3498,Z6452,(R u54 Z1080 54)⟩,⟨(R u84 Z1431 84),(R (R Z5039 u56 56) u120 120),(R u84 Z1431 84),(R u84 Z1431 84)⟩⟩,⟨⟨(R u71 Z367 71),(R u126 Z2393 126),(R (R Z5571 u93 93) u127 127),(R u71 Z367 71)⟩,⟨Z800,(R (R (R Z3092 u44 44) u58 58) u64 64),Z6052,Z800⟩,⟨(R u7 Z1143 7),Z3589,Z6600,(R u7 Z1143 7)⟩,⟨Z1553,(R Z5299 u117 117),Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1637,(R (R Z5414 u117 117) u127 127),(R u1 Z41 1)⟩,⟨Z599,(R (R (R Z2611 u98 98) u113 113) u118 118),(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),Z599⟩,⟨(R u84 Z997 84),Z3333,Z6248,(R u84 Z997 84)⟩,⟨(R u57 Z1248 57),Z3858,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨Z268,Z1928,(R Z5442 u127 127),Z268⟩,⟨Z680,(R u62 (R u54 Z2790 54) 62),(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),Z680⟩,⟨Z1023,Z3413,Z6352,Z1023⟩,⟨Z1360,(R (R Z4405 u93 93) u117 117),Z1360,Z1360⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z2212 u44 44) u47 47),(R (R Z5517 u93 93) u117 117),(R u7 Z337 7)⟩,⟨(R u111 (R u71 Z746 71) 111),(R u126 (R u121 Z2997 121) 126),Z5984,(R u111 (R u71 Z746 71) 111)⟩,⟨Z1105,Z3519,Z6492,Z1105⟩,⟨Z1458,(R Z5218 u117 117),Z1458,Z1458⟩⟩,⟨⟨Z452,(R (R u111 (R (R Z2452 u103 103) u107 107) 111) u127 127),(R (R Z5586 u93 93) u127 127),Z452⟩,⟨(R Z810 u76 76),Z3119,(R Z6080 u101 101),(R Z810 u76 76)⟩,⟨(R u71 Z1161 71),Z3613,(R Z6783 u28 28),(R u71 Z1161 71)⟩,⟨Z1557,(R (R Z5310 u56 56) u120 120),Z1557,Z1557⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1656,(R Z5423 u93 93),(R u7 (R u1 Z89 1) 7)⟩,⟨Z620,Z2680,(R (R (R Z5705 u56 56) u100 100) u120 120),Z620⟩,⟨(R u84 Z1002 84),Z3353,(R Z6272 u101 101),(R u84 Z1002 84)⟩,⟨Z1288,Z3864,Z1288,Z1288⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R (R (R Z1975 u98 98) u101 101) u118 118),(R (R (R Z5478 u56 56) u107 107) u120 120),(R (R Z294 u66 66) u69 69)⟩,⟨Z702,(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),(R (R (R Z5851 u56 56) u120 120) u127 127),Z702⟩,⟨Z1047,Z3428,(R Z6380 u101 101),Z1047⟩,⟨Z1389,(R (R (R Z4825 u76 76) u93 93) u127 127),Z1389,Z1389⟩⟩,⟨⟨(R u7 Z341 7),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R (R Z5521 u93 93) u100 100),(R u7 Z341 7)⟩,⟨Z758,(R u57 Z3022 57),(R Z6000 u98 98),Z758⟩,⟨(R Z1125 u118 118),Z3547,Z6532,(R Z1125 u118 118)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5232 u56 56) u93 93) u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩⟩,⟨⟨Z461,(R u111 (R u108 Z2485 108) 111),(R (R Z5629 u56 56) u120 120),Z461⟩,⟨Z864,(R u126 Z3199 126),Z6172,Z864⟩,⟨(R u71 Z1171 71),Z3620,(R Z7444 u28 28),(R u71 Z1171 71)⟩,⟨Z1574,(R (R Z5324 u56 56) u120 120),Z1574,Z1574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R (R Z1605 u93 93) u127 127),(R Z5348 u117 117),(R u1 Z6 1)⟩,⟨Z503,(R u108 Z2498 108),(R (R Z5640 u56 56) u120 120),Z503⟩,⟨Z908,(R u126 Z3302 126),Z6192,Z908⟩,⟨(R (R Z1207 u20 20) u56 56),Z3715,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩⟩,⟨⟨(R (R (R (R Z189 u66 66) u67 67) u76 76) u100 100),Z1834,(R Z5429 u93 93),(R (R (R (R Z189 u66 66) u67 67) u76 76) u100 100)⟩,⟨(R (R Z649 u69 69) u93 93),(R u54 Z2723 54),(R (R Z5750 u56 56) u120 120),(R (R Z649 u69 69) u93 93)⟩,⟨(R u84 Z1009 84),Z3380,Z6304,(R u84 Z1009 84)⟩,⟨Z1328,Z3881,Z1328,Z1328⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z5503 u56 56) u117 117) u120 120),(R u71 Z320 71)⟩,⟨(R u7 Z713 7),(R u121 Z2950 121),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u7 Z713 7)⟩,⟨Z1076,Z3470,Z6416,Z1076⟩,⟨(R u84 Z1422 84),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩⟩,⟨⟨(R u71 Z363 71),(R u126 Z2386 126),(R (R Z5562 u93 93) u117 117),(R u71 Z363 71)⟩,⟨Z779,(R u121 Z3048 121),Z6036,Z779⟩,⟨(R u7 Z1135 7),Z3570,(R Z6580 u101 101),(R u7 Z1135 7)⟩,⟨(R u126 Z1544 126),Z5262,(R u126 Z1544 126),(R u126 Z1544 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5400 u56 56) u120 120),(R u1 Z37 1)⟩,⟨(R (R (R (R Z543 u67 67) u73 73) u76 76) u107 107),(R (R (R Z2607 u98 98) u113 113) u118 118),(R (R (R Z5651 u56 56) u120 120) u127 127),(R (R (R (R Z543 u67 67) u73 73) u76 76) u107 107)⟩,⟨(R (R Z941 u20 20) u51 51),Z3318,Z6236,(R (R Z941 u20 20) u51 51)⟩,⟨(R u84 Z1225 84),Z3823,(R u84 Z1225 84),(R u84 Z1225 84)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z1894 u33 33),(R Z5439 u117 117),(R u7 (R u1 Z207 1) 7)⟩,⟨Z653,(R u62 (R u54 Z2780 54) 62),(R (R (R Z5783 u56 56) u117 117) u120 120),Z653⟩,⟨(R u84 Z1015 84),Z3386,(R Z6328 u101 101),(R u84 Z1015 84)⟩,⟨Z1341,Z3886,Z1341,Z1341⟩⟩,⟨⟨Z334,(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5511 u93 93),Z334⟩,⟨(R u111 (R u71 Z740 71) 111),(R u121 (R (R Z2964 u105 105) u113 113) 121),Z5968,(R u111 (R u71 Z740 71) 111)⟩,⟨Z1082,Z3501,(R Z6456 u28 28),Z1082⟩,⟨Z1433,(R (R Z5044 u56 56) u120 120),Z1433,Z1433⟩⟩,⟨⟨(R u71 Z369 71),(R u126 Z2394 126),(R (R (R Z5574 u56 56) u93 93) u120 120),(R u71 Z369 71)⟩,⟨Z804,(R (R (R Z3093 u28 28) u58 58) u64 64),Z6056,Z804⟩,⟨(R u7 Z1145 7),Z3591,(R Z6628 u98 98),(R u7 Z1145 7)⟩,⟨Z1554,(R (R Z5300 u56 56) u120 120),Z1554,Z1554⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1642,(R (R (R Z5416 u56 56) u120 120) u127 127),(R u1 Z42 1)⟩,⟨Z606,(R u115 (R u99 Z2658 99) 115),(R (R (R Z5690 u56 56) u100 100) u120 120),Z606⟩,⟨(R u84 Z998 84),Z3341,Z6252,(R u84 Z998 84)⟩,⟨(R u57 Z1254 57),Z3859,(R u57 Z1254 57),(R u57 Z1254 57)⟩⟩,⟨⟨Z270,(R (R (R Z1971 u98 98) u101 101) u118 118),(R (R (R Z5451 u56 56) u100 100) u120 120),Z270⟩,⟨Z683,(R u62 (R u54 Z2792 54) 62),(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),Z683⟩,⟨Z1025,Z3422,Z6356,Z1025⟩,⟨(R Z1364 u28 28),(R (R Z4407 u93 93) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩⟩,⟨⟨(R u7 Z338 7),(R u108 Z2280 108),(R (R (R Z5518 u56 56) u93 93) u120 120),(R u7 Z338 7)⟩,⟨(R u71 Z748 71),(R u126 (R u121 Z2998 121) 126),Z5988,(R u71 Z748 71)⟩,⟨Z1108,Z3521,(R Z6496 u28 28),Z1108⟩,⟨Z1461,(R (R Z5219 u56 56) u120 120),Z1461,Z1461⟩⟩,⟨⟨Z453,(R (R u111 (R (R Z2453 u103 103) u107 107) 111) u127 127),(R (R (R Z5595 u56 56) u100 100) u120 120),Z453⟩,⟨(R u1 Z814 1),(R u126 (R u121 Z3156 121) 126),Z6100,(R u1 Z814 1)⟩,⟨(R u71 Z1163 71),Z3614,(R Z6839 u28 28),(R u71 Z1163 71)⟩,⟨Z1560,(R Z5313 u93 93),Z1560,Z1560⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1658,(R Z5424 u93 93),(R u7 (R u1 Z99 1) 7)⟩,⟨Z621,(R u115 (R u84 Z2696 84) 115),(R (R (R (R Z5706 u56 56) u100 100) u120 120) u127 127),Z621⟩,⟨(R u84 Z1004 84),Z3357,Z6276,(R u84 Z1004 84)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z3866,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R Z297 u69 69),(R u7 Z1981 7),(R Z5487 u127 127),(R Z297 u69 69)⟩,⟨Z703,(R u57 Z2940 57),(R (R (R Z5857 u56 56) u117 117) u120 120),Z703⟩,⟨Z1049,Z3443,Z6400,Z1049⟩,⟨Z1390,(R (R (R Z4835 u56 56) u76 76) u120 120),Z1390,Z1390⟩⟩,⟨⟨(R u7 Z342 7),Z2295,(R (R Z5524 u93 93) u100 100),(R u7 Z342 7)⟩,⟨Z770,(R u57 Z3030 57),(R Z6008 u101 101),Z770⟩,⟨(R Z1126 u118 118),Z3548,(R Z6536 u28 28),(R Z1126 u118 118)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5241,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩⟩,⟨⟨Z485,(R u111 (R u108 Z2487 108) 111),(R Z5631 u127 127),Z485⟩,⟨Z882,(R u126 Z3202 126),Z6176,Z882⟩,⟨(R u71 Z1174 71),Z3663,(R Z7451 u28 28),(R u71 Z1174 71)⟩,⟨Z1577,(R Z5326 u127 127),Z1577,Z1577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1606,(R Z5351 u127 127),(R u1 Z15 1)⟩,⟨Z514,(R u108 Z2499 108),(R (R (R Z5647 u56 56) u117 117) u120 120),Z514⟩,⟨Z917,(R u126 Z3303 126),Z6200,Z917⟩,⟨(R u84 Z1209 84),Z3722,(R u84 Z1209 84),(R u84 Z1209 84)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1837,Z5433,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z650 u69 69) u73 73) u93 93),(R u54 Z2729 54),(R (R (R Z5751 u56 56) u120 120) u127 127),(R (R (R Z650 u69 69) u73 73) u93 93)⟩,⟨(R u84 Z1010 84),Z3382,Z6308,(R u84 Z1010 84)⟩,⟨Z1336,Z3882,Z1336,Z1336⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z2081 u100 100) u103 103) u120 120),(R Z5504 u117 117),(R u71 Z321 71)⟩,⟨(R u7 Z719 7),(R u121 Z2954 121),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R u7 Z719 7)⟩,⟨Z1077,Z3471,(R Z6428 u101 101),Z1077⟩,⟨(R u84 Z1425 84),(R (R Z4988 u56 56) u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩⟩,⟨⟨(R u71 Z365 71),(R u126 Z2390 126),(R (R Z5565 u93 93) u127 127),(R u71 Z365 71)⟩,⟨Z780,(R u121 (R u115 Z3059 115) 121),Z6044,Z780⟩,⟨(R u7 Z1137 7),Z3572,Z6584,(R u7 Z1137 7)⟩,⟨(R u126 Z1545 126),(R Z5264 u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5405 u56 56) u120 120),(R u1 Z38 1)⟩,⟨Z547,(R (R Z2608 u113 113) u118 118),(R Z5652 u127 127),Z547⟩,⟨(R (R Z942 u20 20) u51 51),Z3321,Z6240,(R (R Z942 u20 20) u51 51)⟩,⟨(R u57 Z1239 57),Z3833,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨Z247,(R Z1897 u33 33),(R (R Z5440 u56 56) u120 120),Z247⟩,⟨Z654,(R u62 (R u54 Z2781 54) 62),(R (R (R Z5787 u56 56) u120 120) u127 127),Z654⟩,⟨(R u84 Z1016 84),Z3388,Z6332,(R u84 Z1016 84)⟩,⟨Z1353,(R Z4377 u93 93),Z1353,Z1353⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5513 u93 93),(R u7 Z335 7)⟩,⟨(R u71 Z742 71),(R u126 (R u121 Z2992 121) 126),Z5972,(R u71 Z742 71)⟩,⟨Z1088,Z3503,Z6460,Z1088⟩,⟨(R u84 Z1435 84),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩⟩,⟨⟨(R u1 Z398 1),(R (R u111 (R (R Z2448 u103 103) u107 107) 111) u127 127),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R u1 Z398 1)⟩,⟨(R Z807 u76 76),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6060,(R Z807 u76 76)⟩,⟨(R u7 Z1146 7),Z3609,(R Z6672 u101 101),(R u7 Z1146 7)⟩,⟨Z1555,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1555,Z1555⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1654,(R Z5418 u93 93),(R u1 Z43 1)⟩,⟨Z609,(R u115 (R Z2661 u113 113) 115),(R (R (R Z5695 u56 56) u100 100) u120 120),Z609⟩,⟨(R u84 Z999 84),Z3351,(R Z6256 u28 28),(R u84 Z999 84)⟩,⟨(R u121 Z1265 121),Z3860,(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨Z288,(R (R (R Z1973 u98 98) u101 101) u118 118),(R (R Z5470 u56 56) u120 120),Z288⟩,⟨Z689,Z2825,(R (R Z5825 u56 56) u120 120),Z689⟩,⟨Z1032,Z3425,Z6360,Z1032⟩,⟨Z1372,(R (R Z4719 u117 117) u127 127),Z1372,Z1372⟩⟩,⟨⟨(R u7 Z339 7),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R Z5519 u93 93),(R u7 Z339 7)⟩,⟨(R u111 (R u71 Z749 71) 111),(R u57 Z3019 57),(R Z5992 u28 28),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1114,Z3524,Z6500,Z1114⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5222 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩⟩,⟨⟨Z456,Z2454,(R (R Z5614 u56 56) u120 120),Z456⟩,⟨(R u1 Z817 1),(R u126 Z3195 126),Z6120,(R u1 Z817 1)⟩,⟨(R u71 Z1165 71),Z3616,(R Z6843 u28 28),(R u71 Z1165 71)⟩,⟨Z1564,Z5314,Z1564,Z1564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1726,(R Z5425 u93 93),(R u7 (R u1 Z100 1) 7)⟩,⟨Z623,(R u115 (R u84 Z2701 84) 115),(R Z5739 u117 117),Z623⟩,⟨(R u84 Z1005 84),Z3372,Z6292,(R u84 Z1005 84)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z3868,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u7 Z305 7),(R u7 Z1987 7),(R Z5493 u127 127),(R u7 Z305 7)⟩,⟨Z704,(R u57 Z2941 57),(R (R Z5859 u117 117) u127 127),Z704⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),Z3445,Z6404,(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨Z1391,(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),Z1391,Z1391⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z2346 u101 101) u105 105),(R (R (R (R Z5529 u56 56) u93 93) u100 100) u120 120),(R u7 Z344 7)⟩,⟨Z771,(R u57 Z3031 57),Z6012,Z771⟩,⟨(R Z1127 u118 118),Z3563,(R (R Z6548 u28 28) u101 101),(R Z1127 u118 118)⟩,⟨(R u126 Z1539 126),(R Z5243 u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩⟩,⟨⟨(R (R (R Z487 u66 66) u73 73) u76 76),(R u111 Z2488 111),(R (R Z5635 u56 56) u120 120),(R (R (R Z487 u66 66) u73 73) u76 76)⟩,⟨(R u84 Z901 84),(R u126 (R Z3210 u118 118) 126),Z6180,(R u84 Z901 84)⟩,⟨Z1182,Z3696,(R (R Z7743 u28 28) u98 98),Z1182⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5327 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z1614,(R (R (R Z5360 u56 56) u100 100) u120 120),(R (R u1 Z18 1) u33 33)⟩,⟨(R (R (R Z540 u67 67) u73 73) u76 76),(R u54 Z2567 54),(R Z5648 u117 117),(R (R (R Z540 u67 67) u73 73) u76 76)⟩,⟨(R Z938 u20 20),(R u126 Z3306 126),(R Z6212 u101 101),(R Z938 u20 20)⟩,⟨(R u84 Z1213 84),Z3756,(R u84 Z1213 84),(R u84 Z1213 84)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1879,Z5435,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z651 u69 69) u73 73) u93 93),Z2735,(R (R (R Z5758 u56 56) u107 107) u120 120),(R (R (R Z651 u69 69) u73 73) u93 93)⟩,⟨(R u84 Z1013 84),Z3384,(R Z6312 u28 28),(R u84 Z1013 84)⟩,⟨Z1337,Z3883,Z1337,Z1337⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z2086 57),(R (R Z5505 u117 117) u127 127),(R u71 Z330 71)⟩,⟨(R u71 Z733 71),(R u121 Z2957 121),Z5956,(R u71 Z733 71)⟩,⟨Z1079,Z3472,Z6448,Z1079⟩,⟨(R u84 Z1429 84),(R (R (R Z4999 u56 56) u100 100) u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩⟩,⟨⟨(R u71 Z366 71),(R u126 Z2391 126),(R (R (R Z5569 u56 56) u93 93) u120 120),(R u71 Z366 71)⟩,⟨Z783,Z3071,Z6048,Z783⟩,⟨(R u7 Z1141 7),Z3575,Z6596,(R u7 Z1141 7)⟩,⟨(R u126 Z1546 126),(R (R Z5265 u56 56) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1635,(R (R (R Z5412 u56 56) u117 117) u120 120),(R u1 Z39 1)⟩,⟨Z551,(R (R Z2610 u98 98) u113 113),(R (R (R Z5669 u56 56) u100 100) u120 120),Z551⟩,⟨(R u115 (R u84 Z952 84) 115),Z3325,Z6244,(R u115 (R u84 Z952 84) 115)⟩,⟨(R u57 Z1242 57),Z3854,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z267,Z1924,Z5441,Z267⟩,⟨(R (R Z678 u30 30) u46 46),(R u62 (R u54 Z2789 54) 62),(R (R (R Z5799 u56 56) u107 107) u120 120),(R (R Z678 u30 30) u46 46)⟩,⟨(R u84 Z1017 84),Z3412,Z6348,(R u84 Z1017 84)⟩,⟨Z1358,(R Z4389 u93 93),Z1358,Z1358⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z2187 u98 98) u105 105),(R Z5514 u93 93),(R u7 Z336 7)⟩,⟨(R u71 Z745 71),(R u126 (R u121 Z2996 121) 126),Z5980,(R u71 Z745 71)⟩,⟨Z1103,Z3505,(R Z6472 u101 101),Z1103⟩,⟨(R u84 Z1438 84),(R (R Z5205 u56 56) u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩⟩,⟨⟨Z440,(R (R u111 (R Z2451 u103 103) 111) u127 127),(R (R (R Z5583 u93 93) u117 117) u127 127),Z440⟩,⟨(R Z809 u76 76),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6068,(R Z809 u76 76)⟩,⟨(R u7 Z1149 7),Z3610,Z6688,(R u7 Z1149 7)⟩,⟨Z1556,(R (R Z5309 u117 117) u127 127),Z1556,Z1556⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1655,(R Z5421 u93 93),(R u1 Z45 1)⟩,⟨Z618,Z2666,(R (R (R (R Z5702 u56 56) u100 100) u117 117) u120 120),Z618⟩,⟨(R u84 Z1001 84),Z3352,Z6260,(R u84 Z1001 84)⟩,⟨(R (R (R Z1282 u73 73) u81 81) u93 93),Z3861,(R (R (R Z1282 u73 73) u81 81) u93 93),(R (R (R Z1282 u73 73) u81 81) u93 93)⟩⟩,⟨⟨Z293,(R (R Z1974 u101 101) u118 118),(R Z5472 u127 127),Z293⟩,⟨Z701,Z2839,(R (R (R Z5832 u56 56) u117 117) u120 120),Z701⟩,⟨Z1044,Z3427,Z6368,Z1044⟩,⟨Z1388,(R (R (R Z4748 u56 56) u76 76) u120 120),Z1388,Z1388⟩⟩,⟨⟨(R u7 Z340 7),(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),(R (R Z5520 u93 93) u127 127),(R u7 Z340 7)⟩,⟨(R u111 (R u71 Z751 71) 111),(R u57 Z3021 57),Z5996,(R u111 (R u71 Z751 71) 111)⟩,⟨(R Z1124 u118 118),Z3545,(R Z6512 u101 101),(R Z1124 u118 118)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5231 u93 93) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩⟩,⟨⟨Z459,(R u111 Z2482 111),(R Z5616 u127 127),Z459⟩,⟨(R u1 Z823 1),(R u126 Z3198 126),Z6136,(R u1 Z823 1)⟩,⟨(R u71 Z1167 71),Z3619,(R Z7248 u28 28),(R u71 Z1167 71)⟩,⟨Z1566,(R Z5323 u117 117),Z1566,Z1566⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z1830,(R (R Z5427 u93 93) u117 117),(R Z162 u20 20)⟩,⟨Z625,(R u84 Z2707 84),(R (R Z5740 u56 56) u120 120),Z625⟩,⟨(R u84 Z1007 84),Z3376,Z6296,(R u84 Z1007 84)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z3875,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u7 Z316 7),(R u7 Z1993 7),(R Z5495 u117 117),(R u7 Z316 7)⟩,⟨Z705,(R u57 Z2947 57),(R (R Z5860 u56 56) u120 120),Z705⟩,⟨(R (R (R (R Z1074 u69 69) u81 81) u93 93) u117 117),Z3452,Z6408,(R (R (R (R Z1074 u69 69) u81 81) u93 93) u117 117)⟩,⟨Z1392,(R (R (R Z4886 u56 56) u76 76) u120 120),Z1392,Z1392⟩⟩,⟨⟨(R u71 Z361 71),(R u126 Z2380 126),(R (R (R Z5539 u56 56) u93 93) u120 120),(R u71 Z361 71)⟩,⟨Z774,(R u57 Z3034 57),Z6024,Z774⟩,⟨(R Z1128 u118 118),Z3564,(R Z6568 u28 28),(R Z1128 u118 118)⟩,⟨(R u126 Z1541 126),(R (R Z5244 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩⟩,⟨⟨(R (R (R Z488 u66 66) u73 73) u76 76),(R u111 Z2489 111),(R Z5637 u127 127),(R (R (R Z488 u66 66) u73 73) u76 76)⟩,⟨(R u84 Z903 84),(R (R (R Z3232 u47 47) u61 61) u64 64),Z6184,(R u84 Z903 84)⟩,⟨(R Z1203 u20 20),Z3708,(R Z7761 u28 28),(R Z1203 u20 20)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5339 u93 93) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11077 ok11077)
