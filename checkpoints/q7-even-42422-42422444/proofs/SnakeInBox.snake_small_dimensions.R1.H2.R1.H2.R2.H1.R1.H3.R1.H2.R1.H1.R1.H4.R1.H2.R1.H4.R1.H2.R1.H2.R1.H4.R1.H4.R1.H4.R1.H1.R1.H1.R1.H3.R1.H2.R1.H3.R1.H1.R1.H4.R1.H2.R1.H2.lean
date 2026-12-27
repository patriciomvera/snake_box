import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s33859 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 98959536390155) (lf 7453250308979743342630) (lf 90117)) (node (lf 11208532131) (lf 7084387477402337886232) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 8043681236124437119030) (lf 14161633475) (lf 14161633475)) (node (lf 66527500738633) (lf 7453223270889304653832) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10268778629) (lf 918833285130780683) (lf 936856481612562500) (lf 10268778629)) (node (lf 1417261) (lf 98964502642716) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 7896107289032050409536) (lf 57729259970569) (lf 57729259970569)) (node (lf 3187075) (lf 828747003226963980) (lf 3187075) (lf 3187075))) (node (node (lf 1543675923) (lf 918839882200645643) (lf 1543675923) (lf 1543675923)) (node (lf 103915996995733) (lf 7379517379178834346028) (lf 103915996995733) (lf 103915996995733)) (node (lf 1728595) (lf 8412697194487219961932) (lf 1728595) (lf 1728595)) (node (lf 3178801) (lf 7453223277486374420500) (lf 3178801) (lf 3178801))) (node (node (lf 101715094462613) (lf 1026940571136852058) (lf 101715094462613) (lf 101715094462613)) (node (lf 105016045559963) (lf 8043618184630142189620) (lf 105016045559963) (lf 105016045559963)) (node (lf 1558297154224275482) (lf 1103489671583268896) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3457383) (lf 7305631313796454940698) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1204359) (lf 117653515763723) (lf 855785095679164458) (lf 1204359)) (node (lf 10773348927598900822020) (lf 7527172385566955733016) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125907840344261) (lf 8412679167994082541622) (lf 125907840344261) (lf 125907840344261)) (node (lf 679987) (lf 7453277314084833198088) (lf 679987) (lf 679987))) (node (node (lf 42334217805837) (lf 837769590141796359) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460010125) (lf 1116994970222805020) (lf 103915460010125) (lf 103915460010125)) (node (lf 12175256455500754599946) (lf 9150539929242110165056) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 3178765) (lf 7305658327697637818380) (lf 3178765) (lf 3178765))) (node (node (lf 46732801122323) (lf 918844280247222279) (lf 46732801122323) (lf 46732801122323)) (node (lf 11437512784544503578662) (lf 8412580083304722071596) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698569875) (lf 981901275455766612) (lf 14698569875) (lf 14698569875)) (node (lf 3391803) (lf 7231979442191768993812) (lf 3391803) (lf 3391803))) (node (node (lf 50029725442067) (lf 8456552459) (lf 50029725442067) (lf 50029725442067)) (node (lf 1564735) (lf 900818888366293044) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 1103496271069052996) (lf 14832804045) (lf 14832804045)) (node (lf 3539321) (lf 855785094605422618) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2483134469) (lf 837764092583575563) (lf 7674755358550294872112) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 9150539907251877609496) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630151028807) (lf 9150449853951027707962) (lf 56630151028807) (lf 56630151028807)) (node (lf 2007221) (lf 7674728314962298044424) (lf 2007221) (lf 2007221))) (node (node (lf 385041) (lf 100062403674123) (lf 385041) (lf 385041)) (node (lf 11215908654132681342992) (lf 1026932871938015260) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121509793849541) (lf 8043699260418551283784) (lf 121509793849541) (lf 121509793849541)) (node (lf 3227927) (lf 7453367388276404027404) (lf 3227927) (lf 3227927))) (node (node (lf 954846693886673028) (lf 963882476215304203) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 7010591510958326464662) (lf 9150503889449974857772) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6376054855) (lf 9150612001129799385178) (lf 6376054855) (lf 6376054855)) (node (lf 3195205) (lf 7453178242589612261398) (lf 3195205) (lf 3195205))) (node (node (lf 10477894764999764770828) (lf 83571339657240) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 35738356162593) (lf 8412679166894570913844) (lf 35738356162593) (lf 35738356162593)) (node (lf 14899970208) (lf 7010429355525432049672) (lf 14899970208) (lf 14899970208)) (node (lf 774702708119928856) (lf 7453277327278972731424) (lf 774702708119928856) (lf 774702708119928856)))) (node (node (node (lf 73735) (lf 1026915282369413164) (lf 114361558171728) (lf 73735)) (node (lf 828759099600830600) (lf 954857684640038940) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1646665) (lf 954865382429720634) (lf 1646665) (lf 1646665)) (node (lf 2039929) (lf 6272559594774731063308) (lf 2039929) (lf 2039929))) (node (node (lf 5435957257) (lf 954865384912748602) (lf 5435957257) (lf 5435957257)) (node (lf 12282405043) (lf 125351171489820) (lf 12282405043) (lf 12282405043)) (node (lf 6375989319) (lf 8412697192288196706376) (lf 6375989319) (lf 6375989319)) (node (lf 3244321) (lf 828747003763834900) (lf 3244321) (lf 3244321))) (node (node (lf 7896026202252887867526) (lf 1117009264881107028) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288703129) (lf 1116987274044571692) (lf 106115288703129) (lf 106115288703129)) (node (lf 1108007568553853078) (lf 1103472078054785036) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3539285) (lf 936849887629803542) (lf 3539285) (lf 3539285))) (node (node (lf 35736342732817) (lf 7084360455804573614104) (lf 35736342732817) (lf 35736342732817)) (node (lf 869298094524989600) (lf 8043618185729653817398) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7047258149) (lf 6125012661583527231496) (lf 7047258149) (lf 7047258149)) (node (lf 963853892469833752) (lf 7305676355290286866468) (lf 963853892469833752) (lf 963853892469833752))))) (node (node (node (node (lf 155659) (lf 100064886702108) (lf 7305766428382346068006) (lf 155659)) (node (lf 11476983971) (lf 7896044216647034552344) (lf 11476983971) (lf 11476983971)) (node (lf 46734412161093) (lf 900819989488533558) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859755) (lf 7010510420318724866056) (lf 1859755) (lf 1859755))) (node (node (lf 13490135177) (lf 963869285364187188) (lf 936857581124190278) (lf 13490135177)) (node (lf 24741897609229) (lf 954863182198259740) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047028745) (lf 9150485886046581620800) (lf 7047028745) (lf 7047028745)) (node (lf 3260675) (lf 6051252709085342334988) (lf 3260675) (lf 3260675))) (node (node (lf 10134659219) (lf 963875882433953856) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 9150404810258172526636) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107619411) (lf 9150611993433217990732) (lf 6107619411) (lf 6107619411)) (node (lf 3309873) (lf 828755799856988180) (lf 3309873) (lf 3309873))) (node (node (lf 88520954912905) (lf 1117012563684425818) (lf 88520954912905) (lf 88520954912905)) (node (lf 855787295844221098) (lf 7379562419573154644020) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610379350171) (lf 1103486374122078256) (lf 122610379350171) (lf 122610379350171)) (node (lf 3482023) (lf 7305649328194964455450) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335435) (lf 125353654517788) (lf 7453367404769078444074) (lf 1335435)) (node (lf 125905692565667) (lf 8412616101106624823320) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289221) (lf 981884782781349942) (lf 117111747289221) (lf 117111747289221)) (node (lf 2007251) (lf 891813890416492552) (lf 2007251) (lf 2007251))) (node (node (lf 81000834017453136196747268) (lf 864791188308672523) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 846773498580123788) (lf 954868679756480540) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 981896882577490058) (lf 963875881829974080) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 3293453) (lf 7305676342096147333132) (lf 3293453) (lf 3293453))) (node (node (lf 46732801187861) (lf 963880280748900424) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957927) (lf 7822320301741961707564) (lf 101717107957927) (lf 101717107957927)) (node (lf 5704818709) (lf 1117009263874326612) (lf 5704818709) (lf 5704818709)) (node (lf 3211583) (lf 7674728321559367811092) (lf 3211583) (lf 3211583))) (node (node (lf 85231410240267290920763402) (lf 774702701744455704) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956079) (lf 8043699249423435006004) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825364451407) (lf 134703462809670) (lf 69825364451407) (lf 69825364451407)) (node (lf 3359103) (lf 101165405372442) (lf 3359103) (lf 3359103)))) (node (node (node (lf 9463472261) (lf 900814492534374444) (lf 891817192172601406) (lf 9463472261)) (node (lf 12282290339) (lf 8412697165899917639704) (lf 12282290339) (lf 12282290339)) (node (lf 56630687883331) (lf 7896107285733515526202) (lf 56630687883331) (lf 56630687883331)) (node (lf 8121147479) (lf 7674737322161552801800) (lf 8121147479) (lf 8121147479))) (node (node (lf 647199) (lf 1116992772475125814) (lf 647199) (lf 647199)) (node (lf 106114751766673) (lf 981901273039798300) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510062301325) (lf 918844283602698312) (lf 121510062301325) (lf 121510062301325)) (node (lf 3195163) (lf 909804097522712588) (lf 3195163) (lf 3195163))) (node (node (lf 1237015) (lf 1026932874555457612) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 8412670155297269645356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232641372183) (lf 1117012562812010586) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260743) (lf 6493992586751244533782) (lf 3260743) (lf 3260743))) (node (node (lf 1279039888305586188) (lf 7084324427007554584600) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691421881) (lf 981883683269722164) (lf 106115691421881) (lf 106115691421881)) (node (lf 1859683) (lf 7674512142180183867400) (lf 1859683) (lf 1859683)) (node (lf 837753102903230488) (lf 101165808025632) (lf 837753102903230488) (lf 837753102903230488)))) (node (node (node (lf 1122439) (lf 1116987274916986924) (lf 7674728344649111994430) (lf 1122439)) (node (lf 101166882275464) (lf 94566456066076) (lf 101166882275464) (lf 101166882275464)) (node (lf 40136939708425) (lf 963872581684478010) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905708437688) (lf 7231790286609372577804) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 9731940489) (lf 981886979388424203) (lf 9731940489) (lf 9731940489)) (node (lf 12550856883) (lf 136347898544156) (lf 12550856883) (lf 12550856883)) (node (lf 12396576851988690042896) (lf 1026930674659786824) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3227941) (lf 7453178241490100633620) (lf 3227941) (lf 3227941))) (node (node (lf 18143619768341) (lf 116557561708628) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953526425) (lf 7527091336166825705524) (lf 12953526425) (lf 12953526425)) (node (lf 8120885321) (lf 1103473178103300116) (lf 8120885321) (lf 8120885321)) (node (lf 3391835) (lf 855766399552307222) (lf 3391835) (lf 3391835))) (node (node (lf 10625612834976808796176) (lf 7896017195049270280216) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5570601027) (lf 837769594705231926) (lf 5570601027) (lf 5570601027)) (node (lf 125909316706469) (lf 7010456377123196321800) (lf 125909316706469) (lf 125909316706469)) (node (lf 1026904287253135384) (lf 7305703376888051138596) (lf 1026904287253135384) (lf 1026904287253135384))))) (node (node (node (node (lf 548883) (lf 105562444922908) (lf 7453376409769309945894) (lf 548883)) (node (lf 15235113123) (lf 9150422813661565763608) (lf 15235113123) (lf 15235113123)) (node (lf 97926681079912863791333380) (lf 918834387998048310) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 827437) (lf 747672311913824264) (lf 827437) (lf 827437))) (node (node (lf 221195) (lf 1026919677798285323) (lf 221195) (lf 221195)) (node (lf 3288703013) (lf 100064014286876) (lf 3288703013) (lf 3288703013)) (node (lf 114912455598217) (lf 8412634137495366893632) (lf 114912455598217) (lf 114912455598217)) (node (lf 3547567) (lf 7453205258689818394636) (lf 3547567) (lf 3547567))) (node (node (lf 10403111059) (lf 1026926274868150283) (lf 10403111059) (lf 10403111059)) (node (lf 9002857884217955877012) (lf 7527109346167288709164) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430150867) (lf 1117004866230616140) (lf 14430150867) (lf 14430150867)) (node (lf 3424565) (lf 7010555462912068419604) (lf 3424565) (lf 3424565))) (node (node (lf 6789122479188201341064) (lf 125353654534244) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 855786745484361882) (lf 8412580087702768582708) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999920078253867162) (lf 134703329247300) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3473779) (lf 7305658335394219212826) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1597603) (lf 136348770959388) (lf 909820590197129258) (lf 1597603)) (node (lf 12148056197) (lf 7822338305145354944536) (lf 12148056197) (lf 12148056197)) (node (lf 7822338331541218279556) (lf 1116992771199909942) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2023603) (lf 101164197412872) (lf 2023603) (lf 2023603))) (node (node (lf 112711552835717) (lf 918834388870463542) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719399) (lf 105561572507676) (lf 3288719399) (lf 3288719399)) (node (lf 5167996997) (lf 981890280339488832) (lf 5167996997) (lf 5167996997)) (node (lf 3260687) (lf 7453277316283856453644) (lf 3260687) (lf 3260687))) (node (node (lf 99516071190675) (lf 109960223309896) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802505339063) (lf 900814490319781932) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510330671253) (lf 981902374967394390) (lf 121510330671253) (lf 121510330671253)) (node (lf 3350935) (lf 891794097059708948) (lf 3350935) (lf 3350935))) (node (node (lf 102264984453258) (lf 900803493189877784) (lf 102264984453258) (lf 102264984453258)) (node (lf 96111964126363120197550110) (lf 918833288486420532) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913288357382309134366) (lf 7010393326728413020168) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3506559) (lf 7305793443383040573466) (lf 3506559) (lf 3506559)))) (node (node (node (lf 10000375941) (lf 918828891312324652) (lf 909834889216999492) (lf 10000375941)) (node (lf 11208532105) (lf 9150611964845915668504) (lf 11208532105) (lf 11208532105)) (node (lf 98531217821732469624815622) (lf 7822338323837052616762) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8523800631) (lf 909801898499457032) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187975) (lf 864793392365174842) (lf 1187975) (lf 1187975)) (node (lf 1581233) (lf 116556688949276) (lf 1581233) (lf 1581233)) (node (lf 990906280989769868) (lf 954873079011115080) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 3326235) (lf 828744804740546580) (lf 3326235) (lf 3326235))) (node (node (lf 84023517438318590189256710) (lf 1117004867103031372) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107974297) (lf 9150548925446248644652) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804653068487) (lf 136347898544230) (lf 135804653068487) (lf 135804653068487)) (node (lf 3342667) (lf 7453232285785140805654) (lf 3342667) (lf 3342667))) (node (node (lf 6375612447) (lf 7895981166252251250712) (lf 6375612447) (lf 6375612447)) (node (lf 106115691323553) (lf 1116991671688282164) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876195) (lf 6493929528659879837704) (lf 1876195) (lf 1876195)) (node (lf 900803497418096664) (lf 891800694129475616) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 1122313) (lf 819754097556504628) (lf 891817186803892286) (lf 1122313)) (node (lf 10994466657705893576714) (lf 900818886352863260) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7047028807) (lf 981886981804605498) (lf 7047028807) (lf 7047028807)) (node (lf 1810621) (lf 8191020978444014092300) (lf 1810621) (lf 1810621))) (node (node (lf 10805715081) (lf 102263910350906) (lf 10805715081) (lf 10805715081)) (node (lf 12550824083) (lf 7822230229749414133804) (lf 12550824083) (lf 12550824083)) (node (lf 14027432137) (lf 8043735291414593568844) (lf 14027432137) (lf 14027432137)) (node (lf 3260711) (lf 828750302298767380) (lf 3260711) (lf 3260711))) (node (node (lf 2214797335) (lf 117654589980683) (lf 2214797335) (lf 2214797335)) (node (lf 9150449853405433594008) (lf 8412535051706494795828) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 5704851481) (lf 1103489670777962516) (lf 5704851481) (lf 5704851481)) (node (lf 3162463) (lf 891795196571336726) (lf 3162463) (lf 3162463))) (node (node (lf 12953329817) (lf 9150395792063801491480) (lf 12953329817) (lf 12953329817)) (node (lf 97322144410151951708749891) (lf 7896071254737473241142) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 134155788124324) (lf 828750301493461000) (lf 134155788124324) (lf 134155788124324)) (node (lf 1116976279800709144) (lf 909828290805055524) (lf 1116976279800709144) (lf 1116976279800709144))))) (node (node (node (node (lf 1138821) (lf 116557292929052) (lf 909818391173873702) (lf 1138821)) (node (lf 55528894341157) (lf 8043645190834743672856) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289283) (lf 954863183406465078) (lf 117111747289283) (lf 117111747289283)) (node (lf 974947) (lf 7305676339897124077576) (lf 974947) (lf 974947))) (node (node (lf 1269899) (lf 1116991671687872523) (lf 1269899) (lf 1269899)) (node (lf 103915460059301) (lf 963872580610506780) (lf 103915460059301) (lf 103915460059301)) (node (lf 114362699792520) (lf 7896161332227578953792) (lf 114362699792520) (lf 114362699792520)) (node (lf 3227913) (lf 7231862344203410636812) (lf 3227913) (lf 3227913))) (node (node (lf 7748434236364146507923) (lf 1116998269764829248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 7379562415175108132908) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698602707) (lf 9150548947436481200212) (lf 14698602707) (lf 14698602707)) (node (lf 3408183) (lf 891813891221798932) (lf 3408183) (lf 3408183))) (node (node (lf 828750302635278472) (lf 125353654730852) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953559221) (lf 7822320306140008218676) (lf 12953559221) (lf 12953559221)) (node (lf 14832853205) (lf 1103492972131467326) (lf 14832853205) (lf 14832853205)) (node (lf 3408249) (lf 7010528444612839030810) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1409359877) (lf 810742500255236140) (lf 7305793455477668479024) (lf 1409359877)) (node (lf 125905692565637) (lf 7896161310237346398232) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172896167501956) (lf 7822284280641524072506) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1108019663920054450) (lf 7674701293364533772296) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 918828891648401546) (lf 981884783653765174) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4228243495) (lf 1026930672914726940) (lf 4228243495) (lf 4228243495)) (node (lf 5436448781) (lf 1116998268758048832) (lf 5436448781) (lf 5436448781)) (node (lf 3195157) (lf 101164465848332) (lf 3195157) (lf 3195157))) (node (node (lf 117108257235077) (lf 1117002668079775816) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015642841255) (lf 7896125292435443646508) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002017000365523092) (lf 1117010363385954390) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3506497) (lf 6272586621870053474326) (lf 3506497) (lf 3506497))) (node (node (lf 18143888236565) (lf 981868287690506264) (lf 18143888236565) (lf 18143888236565)) (node (lf 12886466746) (lf 954862083894837300) (lf 12886466746) (lf 12886466746)) (node (lf 14967087265) (lf 5534689829625983565832) (lf 14967087265) (lf 14967087265)) (node (lf 83571943637016) (lf 909811794104107034) (lf 83571943637016) (lf 83571943637016)))) (node (node (node (lf 13221666949) (lf 963864887586111532) (lf 999907981276201030) (lf 13221666949)) (node (lf 12416589989) (lf 810742494416699420) (lf 12416589989) (lf 12416589989)) (node (lf 963880284776317062) (lf 918836587021303866) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16712130775) (lf 5682263784414951669772) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214731789) (lf 918836583665713163) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 1026940568519524380) (lf 3691421747) (lf 3691421747)) (node (lf 5436465223) (lf 8412679177889687191624) (lf 5436465223) (lf 5436465223)) (node (lf 3490077) (lf 6051225691885624573972) (lf 3490077) (lf 3490077))) (node (node (lf 118209782161559) (lf 1026937269984591883) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639129) (lf 9150611975841031946284) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568553951430) (lf 1103492968507588616) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3342673) (lf 7305703369191469744150) (lf 3342673) (lf 3342673))) (node (node (lf 4228112407) (lf 9150359763266782461976) (lf 4228112407) (lf 4228112407)) (node (lf 869299194305118384) (lf 7379535399074901999670) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1859747) (lf 8191029983444245594120) (lf 1859747) (lf 1859747)) (node (lf 918817896196046872) (lf 828753601907441700) (lf 918817896196046872) (lf 918817896196046872)))) (node (node (node (lf 79791760533807327459983364) (lf 864790088797028363) (lf 936853183077679166) (lf 79791760533807327459983364)) (node (lf 11611234467) (lf 981883680853491740) (lf 11611234467) (lf 11611234467)) (node (lf 57729796874309) (lf 102263037935674) (lf 57729796874309) (lf 57729796874309)) (node (lf 1720444884563509310) (lf 7453160222693544607756) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14027071633) (lf 102263037575179) (lf 14027071633) (lf 14027071633)) (node (lf 169328347856916) (lf 9150395803058917769260) (lf 169328347856916) (lf 169328347856916)) (node (lf 1712329) (lf 954875279644983372) (lf 1712329) (lf 1712329)) (node (lf 3195179) (lf 6272631656766815633428) (lf 3195179) (lf 3195179))) (node (node (lf 1677893641) (lf 1117010364661170262) (lf 1677893641) (lf 1677893641)) (node (lf 1414164371814629418) (lf 7379535397975390371892) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1794139) (lf 1103489671180615706) (lf 1794139) (lf 1794139)) (node (lf 3375461) (lf 6272613645666841002010) (lf 3375461) (lf 3375461))) (node (node (lf 2617548835) (lf 7379517368183718068248) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 864791192469504054) (lf 15235326147) (lf 15235326147)) (node (lf 13208400238713586335782) (lf 720650714149552136) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 94567060045852) (lf 7453376408669798318116) (lf 94567060045852) (lf 94567060045852)))))) (node (node (node (node (node (lf 155653) (lf 98965375057948) (lf 7453277330577507614758) (lf 155653)) (node (lf 11476967587) (lf 7379535382582227583000) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 8412616117599299239990) (lf 15235375299) (lf 15235375299)) (node (lf 1621361843598311496) (lf 6272640657369000624136) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 13490004101) (lf 954862086109429812) (lf 7674755370644922777670) (lf 13490004101)) (node (lf 26941055131685) (lf 837769590141796380) (lf 26941055131685) (lf 26941055131685)) (node (lf 7047094345) (lf 8043681241621995257920) (lf 7047094345) (lf 7047094345)) (node (lf 3195139) (lf 7010456379322219577356) (lf 3195139) (lf 3195139))) (node (node (lf 1812111379) (lf 954868679756480519) (lf 1812111379) (lf 1812111379)) (node (lf 99517816152213) (lf 7527091331768779194412) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 9150566957436944203852) (lf 5839167571) (lf 5839167571)) (node (lf 3211569) (lf 6272640663966070390804) (lf 3211569) (lf 3211569))) (node (node (lf 88520954929289) (lf 119853613269003) (lf 88520954929289) (lf 88520954929289)) (node (lf 103916399583387) (lf 8412553066105004310580) (lf 103916399583387) (lf 103916399583387)) (node (lf 1558297154224209946) (lf 1103492970520854566) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309929) (lf 7453205266386399789082) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1335431) (lf 119852807454731) (lf 909828291207708714) (lf 1335431)) (node (lf 11611185315) (lf 7822320290746845429784) (lf 11611185315) (lf 11611185315)) (node (lf 125908377215173) (lf 963870384271835190) (lf 125908377215173) (lf 125908377215173)) (node (lf 1666396739890462770) (lf 792708308187611144) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 80999653353768227677749252) (lf 837769595309211702) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6936768500368374268044) (lf 102263037575196) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758980291) (lf 954868682575216704) (lf 13758980291) (lf 13758980291)) (node (lf 3195149) (lf 7453232280287582666764) (lf 3195149) (lf 3195149))) (node (node (lf 29139004497941) (lf 918844284206678088) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437512784544503578646) (lf 9150449846254446313516) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8043744303020015894674) (lf 1026937270118940756) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3440955) (lf 7453340371076686266388) (lf 3440955) (lf 3440955))) (node (node (lf 50031738724379) (lf 9329164390) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244535) (lf 9150485879449511854132) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826911) (lf 134703328591940) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 891813891624452122) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 837764098019508268) (lf 8191264192615101841456) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 954846692342661144) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 56630687899719) (lf 864793391492759610) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023543) (lf 8191237149027105013768) (lf 2023543) (lf 2023543))) (node (node (lf 647185) (lf 100064887095350) (lf 647185) (lf 647185)) (node (lf 1369129474381430800) (lf 1117004865827602460) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 112713566560397) (lf 8412634141893413404744) (lf 112713566560397) (lf 112713566560397)) (node (lf 3277079) (lf 7453376395475658784780) (lf 3277079) (lf 3277079))) (node (node (lf 954862087250813074) (lf 963882479772155980) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9076653869361651925158) (lf 918828890439909420) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6376054807) (lf 1026940570264436826) (lf 6376054807) (lf 6376054807)) (node (lf 3227973) (lf 693636812966674454) (lf 3227973) (lf 3227973))) (node (node (lf 1279039888305635348) (lf 6641602569237720039448) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 175926223028272) (lf 9150548929844295155764) (lf 175926223028272) (lf 175926223028272)) (node (lf 122060556337312) (lf 7231790284410349322248) (lf 122060556337312) (lf 122060556337312)) (node (lf 810731504870522904) (lf 855785095008075808) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 188423) (lf 94564845453323) (lf 122058139566174) (lf 188423)) (node (lf 101166882275492) (lf 981879282806915100) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535120453701) (lf 9150539925943575281722) (lf 44535120453701) (lf 44535120453701)) (node (lf 206716307161192) (lf 6493920523659648335884) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 3288604689) (lf 963872583899070522) (lf 3288604689) (lf 3288604689)) (node (lf 12550840499) (lf 1117018059967332380) (lf 12550840499) (lf 12550840499)) (node (lf 12322848423588720623686) (lf 9150566955237920948296) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 3277089) (lf 7010456383720266088468) (lf 3277089) (lf 3277089))) (node (node (lf 963870386017198214) (lf 1117009263874179083) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12416622745) (lf 6863008549512073887796) (lf 12416622745) (lf 12416622745)) (node (lf 5839167561) (lf 1103475376589717516) (lf 5839167561) (lf 5839167561)) (node (lf 3227993) (lf 101165136936982) (lf 3227993) (lf 3227993))) (node (node (lf 35736342700049) (lf 7379508360984463310872) (lf 35736342700049) (lf 35736342700049)) (node (lf 1597507) (lf 8412553067204515938358) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 6272586614173472079880) (lf 57731139018789) (lf 57731139018789)) (node (lf 981868287690473483) (lf 7453250307880231714852) (lf 981868287690473483) (lf 981868287690473483))))) (node (node (node (node (lf 286731) (lf 102258473926667) (lf 7453340380972290916390) (lf 286731)) (node (lf 12013854883) (lf 8043618169236979400728) (lf 12013854883) (lf 12013854883)) (node (lf 55530505183301) (lf 7822338321638029361206) (lf 55530505183301) (lf 55530505183301)) (node (lf 1663147) (lf 7305658325498614562824) (lf 1663147) (lf 1663147))) (node (node (lf 7379382255801213173892) (lf 963869282075574283) (lf 999907975907491910) (lf 7379382255801213173892)) (node (lf 3020251173) (lf 981884780365135900) (lf 3020251173) (lf 3020251173)) (node (lf 114912455614661) (lf 900825487046672448) (lf 114912455614661) (lf 114912455614661)) (node (lf 3293443) (lf 6272613637970259607564) (lf 3293443) (lf 3293443))) (node (node (lf 10403094675) (lf 963875879145439243) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759972) (lf 819749698637578284) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839151171) (lf 1026932873683042380) (lf 5839151171) (lf 5839151171)) (node (lf 3326257) (lf 7010528441314304147476) (lf 3326257) (lf 3326257))) (node (node (lf 101715631349909) (lf 119855223881739) (lf 101715631349909) (lf 101715631349909)) (node (lf 855787295844221082) (lf 7527136372163099492404) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245066907) (lf 1103489672657010736) (lf 122610245066907) (lf 122610245066907)) (node (lf 3359091) (lf 7453223280784909303834) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1597579) (lf 6845333515) (lf 7453376411968333201450) (lf 1597579)) (node (lf 12148121765) (lf 900803495203504152) (lf 12148121765) (lf 12148121765)) (node (lf 125907840311429) (lf 1026920777444524086) (lf 125907840311429) (lf 125907840311429)) (node (lf 2007219) (lf 909828288926007304) (lf 2007219) (lf 2007219))) (node (node (lf 95117487743109) (lf 864791193341919286) (lf 95117487743109) (lf 95117487743109)) (node (lf 846771849111306380) (lf 981890277923356700) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1679437) (lf 8412697187890150195264) (lf 1679437) (lf 1679437)) (node (lf 3162383) (lf 7453250294686092181516) (lf 3162383) (lf 3162383))) (node (node (lf 46732801122309) (lf 981894679258415176) (lf 46732801122309) (lf 46732801122309)) (node (lf 101717107957911) (lf 7896107278036934131756) (lf 101717107957911) (lf 101717107957911)) (node (lf 1531270608053633044) (lf 116556689096788) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3244351) (lf 882786897804951572) (lf 3244351) (lf 3244351))) (node (node (lf 85232590831888008332066826) (lf 810731499300290584) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576148511) (lf 8412634130898297126964) (lf 34638576148511) (lf 34638576148511)) (node (lf 69825364451359) (lf 5460866824533992112136) (lf 69825364451359) (lf 69825364451359)) (node (lf 3383707) (lf 7231979445490303877146) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000343173) (lf 900814492802809900) (lf 909831590682116158) (lf 10000343173)) (node (lf 100066766635142) (lf 9150566928849641881624) (lf 100066766635142) (lf 100066766635142)) (node (lf 56630687948871) (lf 8412616119798322495546) (lf 56630687948871) (lf 56630687948871)) (node (lf 8121147447) (lf 8191246156226359771144) (lf 8121147447) (lf 8121147447))) (node (node (lf 647215) (lf 100064618856502) (lf 647215) (lf 647215)) (node (lf 12953460909) (lf 1026937269984591900) (lf 12953460909) (lf 12953460909)) (node (lf 121509793800333) (lf 7896161336625625464904) (lf 121509793800333) (lf 121509793800333)) (node (lf 3244315) (lf 5682272796012252938260) (lf 3244315) (lf 3244315))) (node (node (lf 30238650343447) (lf 112157031759883) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653868811560468630) (lf 9150539918246993887276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976631495) (lf 1117018059967348836) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293511) (lf 828752501456273430) (lf 3293511) (lf 3293511))) (node (node (lf 2214846491) (lf 7379472332187444281368) (lf 2214846491) (lf 2214846491)) (node (lf 106115691421857) (lf 1026919677932896308) (lf 106115691421857) (lf 106115691421857)) (node (lf 6913040483) (lf 666607518621007880) (lf 6913040483) (lf 6913040483)) (node (lf 864774695634010123) (lf 7453340377673756033056) (lf 864774695634010123) (lf 864774695634010123)))) (node (node (node (lf 1237127) (lf 94567329153068) (lf 882809987549134910) (lf 1237127)) (node (lf 101166882259080) (lf 819754091852234780) (lf 101166882259080) (lf 101166882259080)) (node (lf 5436416071) (lf 963872583295090746) (lf 5436416071) (lf 5436416071)) (node (lf 16712106168) (lf 7305577262904345001996) (lf 16712106168) (lf 16712106168))) (node (node (lf 10805715085) (lf 1026922976333217803) (lf 10805715085) (lf 10805715085)) (node (lf 12282388643) (lf 6862999537914772619308) (lf 12282388643) (lf 12282388643)) (node (lf 1513254010252492816) (lf 1117002666804559944) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3162407) (lf 6051252713483388846100) (lf 3162407) (lf 3162407))) (node (node (lf 13745439023113) (lf 981902375571374166) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711688377) (lf 7822239241346715402292) (lf 16711688377) (lf 16711688377)) (node (lf 5839069209) (lf 1103475377126588436) (lf 5839069209) (lf 5839069209)) (node (lf 3440987) (lf 7305793441184017317910) (lf 3440987) (lf 3440987))) (node (node (lf 10625612834976808763408) (lf 8043591147639215128600) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 5033746499) (lf 7379562420672666271798) (lf 5033746499) (lf 5033746499)) (node (lf 134155788370116) (lf 7305604282303086018568) (lf 134155788370116) (lf 134155788370116)) (node (lf 83569729011723) (lf 7453277329477995986980) (lf 83569729011723) (lf 83569729011723))))) (node (node (node (node (lf 548899) (lf 109960223064092) (lf 891803992664358950) (lf 548899)) (node (lf 8338730055520019054755) (lf 837753102030815256) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681115943860034904068) (lf 7896161326730020814902) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 630829) (lf 6494019600652427411464) (lf 630829) (lf 630829))) (node (node (lf 352267) (lf 1026919680415924276) (lf 352267) (lf 352267)) (node (lf 3288702989) (lf 900822184887795740) (lf 3288702989) (lf 3288702989)) (node (lf 114362699792580) (lf 918839883945574464) (lf 114362699792580) (lf 114362699792580)) (node (lf 3383707) (lf 6272631652368769122316) (lf 3383707) (lf 3383707))) (node (node (lf 12013723795) (lf 1026926277485690944) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 8043618180232095678508) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698586323) (lf 8043744303011894837332) (lf 14698586323) (lf 14698586323)) (node (lf 3506485) (lf 7453277320681902964756) (lf 3506485) (lf 3506485))) (node (node (lf 720660063086346376) (lf 1117018059967332363) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953559227) (lf 9150449850652492824628) (lf 12953559227) (lf 12953559227)) (node (lf 990912328639266970) (lf 134703731900490) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3539315) (lf 7453232287984164061210) (lf 3539315) (lf 3539315)))) (node (node (node (lf 7158066364012550996100) (lf 8455946251) (lf 909828291610361904) (lf 7158066364012550996100)) (node (lf 15369412773) (lf 7896125281440327368728) (lf 15369412773) (lf 15369412773)) (node (lf 8412634141899923931268) (lf 100064014680118) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859795) (lf 7231979435594699227144) (lf 1859795) (lf 1859795))) (node (node (lf 774698310208405636) (lf 954863182198259723) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228259887) (lf 918844280247222300) (lf 4228259887) (lf 4228259887)) (node (lf 42336231399437) (lf 1026926275002662976) (lf 42336231399437) (lf 42336231399437)) (node (lf 3293455) (lf 792710507210866700) (lf 3293455) (lf 3293455))) (node (node (lf 117108257235091) (lf 109958008471563) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107859607) (lf 9150485875051465343020) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653364932) (lf 1026938369630568534) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3375425) (lf 7674755343157132083220) (lf 3375425) (lf 3375425))) (node (node (lf 119857170497674) (lf 918817891967795224) (lf 119857170497674) (lf 119857170497674)) (node (lf 106115691405495) (lf 7896161325630509187124) (lf 106115691405495) (lf 106115691405495)) (node (lf 14967070935) (lf 7305541231908302716936) (lf 14967070935) (lf 14967070935)) (node (lf 3539327) (lf 7453367395972985421850) (lf 3539327) (lf 3539327)))) (node (node (node (lf 11074117765) (lf 954857684640038923) (lf 936856486981271620) (lf 11074117765)) (node (lf 12416589991) (lf 1026904286380720152) (lf 12416589991) (lf 12416589991)) (node (lf 98531217821735768226848774) (lf 7896125300132025040954) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7986798679) (lf 8191291192222633558024) (lf 7986798679) (lf 7986798679))) (node (node (lf 9664807046) (lf 900822189115768890) (lf 9664807046) (lf 9664807046)) (node (lf 1450129) (lf 981902372551442460) (lf 1450129) (lf 1450129)) (node (lf 990904631520952460) (lf 9150539933640156676168) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3375389) (lf 7010438369321756573716) (lf 3375389) (lf 3375389))) (node (node (lf 84023517546408279848181766) (lf 963886877550231636) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12953526455) (lf 8412697176895033917484) (lf 12953526455) (lf 12953526455)) (node (lf 122609976533143) (lf 134702523547656) (lf 122609976533143) (lf 122609976533143)) (node (lf 3440975) (lf 828755799991205910) (lf 3440975) (lf 3440975))) (node (node (lf 2080595991) (lf 8043555118842196099096) (lf 2080595991) (lf 2080595991)) (node (lf 106115557171377) (lf 98964503052340) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789635) (lf 828744803935240200) (lf 15369789635) (lf 15369789635)) (node (lf 900803497686532120) (lf 7674755349754201849888) (lf 900803497686532120) (lf 900803497686532120)))) (node (node (node (lf 13745036271621) (lf 837768490630152203) (lf 7674755366246876266558) (lf 13745036271621)) (node (lf 10994520702001000833034) (lf 918833285130780700) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 4899528713) (lf 9150611983537613340730) (lf 4899528713) (lf 4899528713)) (node (lf 16376365244) (lf 666609717644263436) (lf 16376365244) (lf 16376365244))) (node (node (lf 11879456905) (lf 1116994970222805003) (lf 11879456905) (lf 11879456905)) (node (lf 1482805) (lf 7896017206044386557996) (lf 1482805) (lf 1482805)) (node (lf 1712333) (lf 8412670172889455689804) (lf 1712333) (lf 1712333)) (node (lf 3309863) (lf 7010483405318030360596) (lf 3309863) (lf 3309863))) (node (node (lf 1677910025) (lf 117657073139798) (lf 1677910025) (lf 1677910025)) (node (lf 1531963) (lf 9150404814656219037748) (lf 1531963) (lf 1531963)) (node (lf 8120868889) (lf 134700107366420) (lf 8120868889) (lf 8120868889)) (node (lf 3318163) (lf 7674755344256643710998) (lf 3318163) (lf 3318163))) (node (node (lf 12953329809) (lf 810731504266543128) (lf 12953329809) (lf 12953329809)) (node (lf 13356277955) (lf 8043645207327418089526) (lf 13356277955) (lf 13356277955)) (node (lf 57731273482279) (lf 7305631303900850290696) (lf 57731273482279) (lf 57731273482279)) (node (lf 83571944439832) (lf 936849888569327652) (lf 83571944439832) (lf 83571944439832))))) (node (node (node (node (lf 1204357) (lf 116553869918219) (lf 7010555475006696325162) (lf 1204357)) (node (lf 55528894275589) (lf 8412580072309605793816) (lf 55528894275589) (lf 55528894275589)) (node (lf 125907840311491) (lf 9150539923744552026166) (lf 125907840311491) (lf 125907840311491)) (node (lf 974931) (lf 7453250292487068925960) (lf 974931) (lf 974931))) (node (node (lf 1400971) (lf 1116991672963498036) (lf 1400971) (lf 1400971)) (node (lf 103915460059277) (lf 981886979388424220) (lf 103915460059277) (lf 103915460059277)) (node (lf 114362699776136) (lf 8043735284817523802176) (lf 114362699776136) (lf 114362699776136)) (node (lf 3260681) (lf 7453223273088327909388) (lf 3260681) (lf 3260681))) (node (node (lf 1220629) (lf 1116998270033264704) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 7527136367765052981292) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134467) (lf 963886876946251860) (lf 14430134467) (lf 14430134467)) (node (lf 3424567) (lf 909828289731313684) (lf 3424567) (lf 3424567))) (node (node (lf 828750302635262088) (lf 136347495743499) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12953559213) (lf 7896107282434980642868) (lf 12953559213) (lf 12953559213)) (node (lf 14832853197) (lf 1103496270666399806) (lf 14832853197) (lf 14832853197)) (node (lf 3424633) (lf 7305676349792728727578) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2483101701) (lf 819749699241558060) (lf 7453367408067613327408) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 8043735262827291246616) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 7896071256936496496698) (lf 1630279) (lf 1630279)) (node (lf 2040053) (lf 8191210127429340741640) (lf 2040053) (lf 2040053))) (node (node (lf 918828891447050372) (lf 1026920777309929483) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1450033) (lf 1117002666804314140) (lf 1450033) (lf 1450033)) (node (lf 5167947789) (lf 1116998269160849472) (lf 5167947789) (lf 5167947789)) (node (lf 3227925) (lf 7231979437793722482700) (lf 3227925) (lf 3227925))) (node (node (lf 117110136316053) (lf 109960223506504) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015642841239) (lf 8043699245025388494892) (lf 105015642841239) (lf 105015642841239)) (node (lf 1098999269653250196) (lf 117656200724566) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3522881) (lf 828747003898052630) (lf 3522881) (lf 3522881))) (node (node (lf 18143888236557) (lf 1026904284635299864) (lf 18143888236557) (lf 18143888236557)) (node (lf 12886466742) (lf 9150539922645040398388) (lf 12886466742) (lf 12886466742)) (node (lf 14966988961) (lf 5682263782215928414216) (lf 14966988961) (lf 14966988961)) (node (lf 83564762955787) (lf 7453223284083444187168) (lf 83564762955787) (lf 83564762955787)))) (node (node (node (lf 13221798021) (lf 981879282806915083) (lf 108864000032838) (lf 13221798021)) (node (lf 11879620745) (lf 819749693805658140) (lf 11879620745) (lf 11879620745)) (node (lf 109964519030918) (lf 7896161328929044070458) (lf 109964519030918) (lf 109964519030918)) (node (lf 16712130743) (lf 5903624713299868942348) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473613) (lf 918836587893719098) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 119853613269020) (lf 3959857203) (lf 3959857203)) (node (lf 6376005711) (lf 963880278265872456) (lf 6376005711) (lf 6376005711)) (node (lf 3522845) (lf 6125012668180596998164) (lf 3522845) (lf 3522845))) (node (node (lf 118209782145171) (lf 1026937272601968724) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622839) (lf 1026915281496997932) (lf 16711622839) (lf 16711622839)) (node (lf 999917328870719638) (lf 1103496267042521096) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3391829) (lf 7453277321781414592534) (lf 3391829) (lf 3391829))) (node (node (lf 6375596055) (lf 774702707247513624) (lf 6375596055) (lf 6375596055)) (node (lf 869299194305118368) (lf 7527109351664846848054) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1876069) (lf 675614717875765256) (lf 1876069) (lf 1876069)) (node (lf 954846692946640920) (lf 7010510435711887654948) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 9740205138888510980100) (lf 864790093830291508) (lf 7674737355146901635140) (lf 9740205138888510980100)) (node (lf 12550774955) (lf 1026919677798285340) (lf 12550774955) (lf 12550774955)) (node (lf 44535120437257) (lf 1116994970625966138) (lf 44535120437257) (lf 44535120437257)) (node (lf 210015244501054) (lf 5903651734897633214476) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 14027202705) (lf 102263910547514) (lf 14027202705) (lf 14027202705)) (node (lf 1387137825643986964) (lf 810742499382820908) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14027399313) (lf 8412679180088710447180) (lf 14027399313) (lf 14027399313)) (node (lf 3244331) (lf 6493992585651732906004) (lf 3244331) (lf 3244331))) (node (node (lf 2214797321) (lf 117656804900950) (lf 2214797321) (lf 2214797321)) (node (lf 1414164371814629402) (lf 7527109350565335220276) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232909905947) (lf 1103492969715548186) (lf 52232909905947) (lf 52232909905947)) (node (lf 3391845) (lf 6493974574551758274586) (lf 3391845) (lf 3391845))) (node (node (lf 2885984291) (lf 8412535036313332006936) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 7527172402059630149686) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755045) (lf 6272631650169745866760) (lf 66527500755045) (lf 66527500755045)) (node (lf 94560953008139) (lf 7674755351953225105444) (lf 94560953008139) (lf 94560953008139)))))) (node (node (node (node (node (lf 286725) (lf 100059182235655) (lf 855785095410728998) (lf 286725)) (node (lf 12013838499) (lf 7527109335172172431384) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 900819987877920822) (lf 1613893) (lf 1613893)) (node (lf 1621361843598295112) (lf 6494001586253917896712) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 10268844169) (lf 954862082686615563) (lf 909835983359918150) (lf 10268844169)) (node (lf 26941055131661) (lf 900819985864507420) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436416009) (lf 8412616123096857378880) (lf 5436416009) (lf 5436416009)) (node (lf 3227907) (lf 7305604284502109274124) (lf 3227907) (lf 3227907))) (node (node (lf 5570207763) (lf 954868679756480523) (lf 5570207763) (lf 5570207763)) (node (lf 103916265447573) (lf 7896026213243641315372) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107603027) (lf 981896877409255500) (lf 6107603027) (lf 6107603027)) (node (lf 3244337) (lf 7453232284685629177876) (lf 3244337) (lf 3244337))) (node (node (lf 101715631349911) (lf 119856096395354) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015911276715) (lf 9150422829054728552500) (lf 105015911276715) (lf 105015911276715)) (node (lf 1558295504352788506) (lf 1103492970789290026) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3342697) (lf 6272631660065350516762) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1597575) (lf 119856096296988) (lf 101166479114282) (lf 1597575)) (node (lf 12148056227) (lf 7896107267041817853976) (lf 12148056227) (lf 12148056227)) (node (lf 117111478853765) (lf 8412697182392592056374) (lf 117111478853765) (lf 117111478853765)) (node (lf 2023669) (lf 855785093397463048) (lf 2023669) (lf 2023669))) (node (node (lf 81000833945388945089052676) (lf 837769590141796363) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 846773498580123812) (lf 900825483422728220) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698520779) (lf 8043744292016778559552) (lf 14698520779) (lf 14698520779)) (node (lf 3244301) (lf 6494019602851450667020) (lf 3244301) (lf 3244301))) (node (node (lf 46731190542357) (lf 954873081225707592) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730988573316399126) (lf 864785694911365164) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1744981) (lf 9150611997831264501844) (lf 1744981) (lf 1744981)) (node (lf 3506491) (lf 7305793440084505690132) (lf 3506491) (lf 3506491))) (node (node (lf 32437673615379) (lf 136348502573176) (lf 32437673615379) (lf 32437673615379)) (node (lf 69823350956091) (lf 900818889976905780) (lf 69823350956091) (lf 69823350956091)) (node (lf 52232909938767) (lf 1103496271203270726) (lf 52232909938767) (lf 52232909938767)) (node (lf 3219847) (lf 909828290133966874) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 864785690750451723) (lf 909823888732012592) (lf 2483200005)) (node (lf 10847144912193109417990) (lf 8412679151501408124952) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 47834057990211) (lf 7527172404258653405242) (lf 47834057990211) (lf 47834057990211)) (node (lf 8523817079) (lf 882780300735184904) (lf 8523817079) (lf 8523817079))) (node (node (lf 253963) (lf 1116992772206690358) (lf 253963) (lf 253963)) (node (lf 12953460909) (lf 112158642372636) (lf 12953460909) (lf 12953460909)) (node (lf 121510062301381) (lf 918844281992085576) (lf 121510062301381) (lf 121510062301381)) (node (lf 3293463) (lf 8191246158425383026700) (lf 3293463) (lf 3293463))) (node (node (lf 954862087049461892) (lf 981896874993221643) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653869361651925142) (lf 7896161321232462676012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839052823) (lf 1117012562409209946) (lf 5839052823) (lf 5839052823)) (node (lf 3162439) (lf 828750302432985110) (lf 3162439) (lf 3162439))) (node (node (lf 1279039888305635340) (lf 6715389545532692463640) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 175926223028256) (lf 8412697181293080428596) (lf 175926223028256) (lf 175926223028256)) (node (lf 14899871904) (lf 7305577260705321746440) (lf 14899871904) (lf 14899871904)) (node (lf 810731505138958360) (lf 909828290536620064) (lf 810731505138958360) (lf 810731505138958360)))) (node (node (node (lf 319495) (lf 94567328956460) (lf 7305793463174249873470) (lf 319495)) (node (lf 96768164659336) (lf 1026915279751708700) (lf 96768164659336) (lf 96768164659336)) (node (lf 4899528773) (lf 954865384040333370) (lf 4899528773) (lf 4899528773)) (node (lf 16712122612) (lf 828743704692031500) (lf 16712122612) (lf 16712122612))) (node (node (lf 5436088337) (lf 963872580610506763) (lf 5436088337) (lf 5436088337)) (node (lf 12148170915) (lf 125352782102556) (lf 12148170915) (lf 12148170915)) (node (lf 1712209) (lf 981894678385999944) (lf 1712209) (lf 1712209)) (node (lf 3293473) (lf 7231817312605183361044) (lf 3293473) (lf 3293473))) (node (node (lf 963870385950048390) (lf 1117009265149542484) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16711622837) (lf 7084369478396991160372) (lf 16711622837) (lf 16711622837)) (node (lf 8120885333) (lf 1103490769752735756) (lf 8120885333) (lf 8120885333)) (node (lf 3277145) (lf 7305766419586253045782) (lf 3277145) (lf 3277145))) (node (node (lf 87045020344130017658339344) (lf 7527082313574408159256) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4765294659) (lf 837769593094619190) (lf 4765294659) (lf 4765294659)) (node (lf 6778560549) (lf 6493947543058389352456) (lf 6778560549) (lf 6778560549)) (node (lf 981868290979348504) (lf 765702103586127908) (lf 981868290979348504) (lf 981868290979348504))))) (node (node (node (node (lf 548875) (lf 102263909990428) (lf 7305793449980110340134) (lf 548875)) (node (lf 15235080355) (lf 8412553050711841521688) (lf 15235080355) (lf 15235080355)) (node (lf 55531042054213) (lf 8412634131997808754742) (lf 55531042054213) (lf 55531042054213)) (node (lf 15168258218) (lf 7453232278088559411208) (lf 15168258218) (lf 15168258218))) (node (node (lf 1138699) (lf 981883680853491723) (lf 936859780147445834) (lf 1138699)) (node (lf 3020251149) (lf 1026920777309929500) (lf 3020251149) (lf 3020251149)) (node (lf 110514274869385) (lf 7822338327135587500096) (lf 110514274869385) (lf 110514274869385)) (node (lf 3318163) (lf 7010483400919983849484) (lf 3318163) (lf 3318163))) (node (node (lf 12013707411) (lf 981890277923356683) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 7084387488397454164012) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107586627) (lf 1117004865827815500) (lf 6107586627) (lf 6107586627)) (node (lf 3375413) (lf 7453250299084138692628) (lf 3375413) (lf 3375413))) (node (node (lf 101715094446217) (lf 119856096591962) (lf 101715094446217) (lf 101715094446217)) (node (lf 855787295844155546) (lf 7822284277342989189172) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245001371) (lf 1103492971191943216) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391859) (lf 6272640667264605274138) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1335443) (lf 9328967708) (lf 7674755355251759988778) (lf 1335443)) (node (lf 11611185285) (lf 9150485864056349065240) (lf 11611185285) (lf 11611185285)) (node (lf 125908377182341) (lf 9150611981338590085174) (lf 125908377182341) (lf 125908377182341)) (node (lf 2023651) (lf 936849886690279432) (lf 2023651) (lf 2023651))) (node (node (lf 112709673787525) (lf 900819990092513334) (lf 112709673787525) (lf 112709673787525)) (node (lf 846773498580074636) (lf 1026926274868150300) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535388921925) (lf 981890278728876096) (lf 44535388921925) (lf 44535388921925)) (node (lf 3211535) (lf 765688909446594572) (lf 3211535) (lf 3211535))) (node (node (lf 83417800140907063963435012) (lf 1026930675263766600) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015777091751) (lf 8043681230626878980140) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510330785941) (lf 1117009264277127252) (lf 121510330785941) (lf 121510330785941)) (node (lf 3277119) (lf 7453376399873705295892) (lf 3277119) (lf 3277119))) (node (node (lf 85232590957989897410068490) (lf 837753097467166744) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705591) (lf 918833286875807796) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364418639) (lf 5682227753418909384712) (lf 69825364418639) (lf 69825364418639)) (node (lf 3408255) (lf 7305766421785276301338) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11074084997) (lf 918828891043889196) (lf 104465953521726) (lf 11074084997)) (node (lf 11879637157) (lf 981868290106933272) (lf 11879637157) (lf 11879637157)) (node (lf 98530627489893313900199942) (lf 9150485882748046737466) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523800679) (lf 891787499989942280) (lf 8523800679) (lf 8523800679))) (node (node (lf 81605370723245044590002182) (lf 100064887291958) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879686289) (lf 116555078336540) (lf 11879686289) (lf 11879686289)) (node (lf 990906280989769924) (lf 8043735289215570313288) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 3277083) (lf 5903633724897170210836) (lf 3277083) (lf 3277083))) (node (node (lf 47832447000599) (lf 112159515000908) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288719541) (lf 954857687458938924) (lf 106115288719541) (lf 106115288719541)) (node (lf 122609976631447) (lf 125352782119012) (lf 122609976631447) (lf 122609976631447)) (node (lf 3342663) (lf 7453223278585886048278) (lf 3342663) (lf 3342663))) (node (node (lf 2214846487) (lf 7527046284777389129752) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389105) (lf 9150611980239078457396) (lf 106115691389105) (lf 106115691389105)) (node (lf 6778806339) (lf 5682272789415183171592) (lf 6778806339) (lf 6778806339)) (node (lf 864774700667502616) (lf 7453367399271520305184) (lf 864774700667502616) (lf 864774700667502616)))) (node (node (node (lf 1368199) (lf 819754097288069172) (lf 7453376422963449479230) (lf 1368199)) (node (lf 1400875) (lf 837768490630152220) (lf 1400875) (lf 1400875)) (node (lf 57729796874311) (lf 8412697184591615311930) (lf 57729796874311) (lf 57729796874311)) (node (lf 2007261) (lf 7453151215494289850380) (lf 2007261) (lf 2007261))) (node (node (lf 11879456909) (lf 1026922978950807610) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 7379508371979579588652) (lf 12282388627) (lf 12282388627)) (node (lf 1513254010118275088) (lf 109959619330120) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 3211559) (lf 6125039689778361270292) (lf 3211559) (lf 3211559))) (node (node (lf 1677910037) (lf 1026938369496236043) (lf 1677910037) (lf 1677910037)) (node (lf 136902151184537) (lf 7896026217641687826484) (lf 136902151184537) (lf 136902151184537)) (node (lf 8120885273) (lf 1103478675661520916) (lf 8120885273) (lf 8120885273)) (node (lf 3490139) (lf 7453376400973216923670) (lf 3490139) (lf 3490139))) (node (node (lf 10625612834976674545680) (lf 8412526029114077249560) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 5570617411) (lf 7527136373262611120182) (lf 5570617411) (lf 5570617411)) (node (lf 134155788370084) (lf 7453178234893030866952) (lf 134155788370084) (lf 134155788370084)) (node (lf 83572212678680) (lf 792723701350400036) (lf 83572212678680) (lf 83572212678680))))) (node (node (node (node (lf 77978150488493595035746308) (lf 109960491499548) (lf 7674755353052736733222) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 7379562404179991855128) (lf 1351717) (lf 1351717)) (node (lf 117111478853827) (lf 8043735279319965663286) (lf 117111478853827) (lf 117111478853827)) (node (lf 1712305) (lf 828755799051681800) (lf 1712305) (lf 1712305))) (node (node (lf 614411) (lf 98962892029963) (lf 614411) (lf 614411)) (node (lf 3020201997) (lf 918836583665713180) (lf 3020201997) (lf 3020201997)) (node (lf 936859236700815496) (lf 9150503900445091135552) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 3178761) (lf 828752500785184780) (lf 3178761) (lf 3178761))) (node (node (lf 14161207443) (lf 105559961894923) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 9150422824656682041388) (lf 1499191) (lf 1499191)) (node (lf 14295916739) (lf 8412679184486756958292) (lf 14295916739) (lf 14295916739)) (node (lf 3522869) (lf 855785094202769428) (lf 3522869) (lf 3522869))) (node (node (lf 828750302635278484) (lf 1117018061242564708) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12685107381) (lf 864790092957876276) (lf 12685107381) (lf 12685107381)) (node (lf 999919527894007962) (lf 16443179112) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3252619) (lf 6494019610548032061466) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1089541) (lf 9329164316) (lf 101166881767472) (lf 1089541)) (node (lf 15369281669) (lf 8412634115505134338072) (lf 15369281669) (lf 15369281669)) (node (lf 8412670170696942895236) (lf 7379562422871689527354) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1859763) (lf 7305766411889671651336) (lf 1859763) (lf 1859763))) (node (node (lf 918813498284261508) (lf 954863185889493046) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3154468903) (lf 954873077803057180) (lf 3154468903) (lf 3154468903)) (node (lf 5167996941) (lf 9150611986836148224064) (lf 5167996941) (lf 5167996941)) (node (lf 3326223) (lf 855785093665898508) (lf 3326223) (lf 3326223))) (node (node (lf 117110136283283) (lf 109960491745352) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802102669479) (lf 900814491930394668) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653364884) (lf 9150611998930776129622) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3408193) (lf 909808495569223700) (lf 3408193) (lf 3408193))) (node (node (lf 119859250946186) (lf 954846689523630104) (lf 119859250946186) (lf 119859250946186)) (node (lf 105565935583414) (lf 8043735278220454035508) (lf 105565935583414) (lf 105565935583414)) (node (lf 14967062742) (lf 7453115184498247565320) (lf 14967062742) (lf 14967062742)) (node (lf 105562444922887) (lf 7453376403172240179226) (lf 105562444922887) (lf 105562444922887)))) (node (node (node (lf 13221601413) (lf 954857688331354156) (lf 909835988728627270) (lf 13221601413)) (node (lf 11879637129) (lf 1116976278525493272) (lf 11879637129) (lf 11879637129)) (node (lf 98531217821735768159698950) (lf 8412634134196832010298) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986798647) (lf 936823496263729160) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187857) (lf 900822184887795723) (lf 1187857) (lf 1187857)) (node (lf 12953460881) (lf 1117010363385823260) (lf 12953460881) (lf 12953460881)) (node (lf 990906280989720716) (lf 954873080621727816) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 3391773) (lf 7453160227091591118868) (lf 3391773) (lf 3391773))) (node (node (lf 84023517546408279781031942) (lf 981901276059746388) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115288719513) (lf 9150566939844758159404) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804653068439) (lf 1103489669972656136) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211601) (lf 7453250300183650320406) (lf 3211601) (lf 3211601))) (node (node (lf 4228112411) (lf 8412490000317058220056) (lf 4228112411) (lf 4228112411)) (node (lf 106115557171361) (lf 1116991672091082804) (lf 106115557171361) (lf 106115557171361)) (node (lf 15369789603) (lf 7305586267904576503816) (lf 15369789603) (lf 15369789603)) (node (lf 918817895927611416) (lf 909815092638990368) (lf 918817895927611416) (lf 918817895927611416)))) (node (node (node (lf 40133852209157) (lf 837768496066019380) (lf 8191264200311683235902) (lf 40133852209157)) (node (lf 10994520700901422022666) (lf 954862082686615580) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 57729259986953) (lf 1026922978078392378) (lf 57729259986953) (lf 57729259986953)) (node (lf 210015244697694) (lf 5682272791614206427148) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 14026940553) (lf 1116994971498381370) (lf 14026940553) (lf 14026940553)) (node (lf 29140480991253) (lf 8043591158634331406380) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432081) (lf 954875278034370636) (lf 14027432081) (lf 14027432081)) (node (lf 3326247) (lf 7305631310497920057364) (lf 3326247) (lf 3326247))) (node (node (lf 18143619751945) (lf 1117010364392734806) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638576050203) (lf 819754096684089396) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120770585) (lf 1103489670912180246) (lf 8120770585) (lf 8120770585)) (node (lf 3342687) (lf 909809595080851478) (lf 3342687) (lf 3342687))) (node (node (lf 105563922038928) (lf 6863008534118911098904) (lf 105563922038928) (lf 105563922038928)) (node (lf 13624713411) (lf 8412580088802280210486) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 7453205256490795139080) (lf 57731273252903) (lf 57731273252903)) (node (lf 83571339624459) (lf 101166076461092) (lf 83571339624459) (lf 83571339624459))))) (node (node (node (node (lf 1335429) (lf 116557561364508) (lf 7453277332776530870314) (lf 1335429)) (node (lf 10773132750418740527108) (lf 9150449835259330035736) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377182403) (lf 954863185017077814) (lf 125908377182403) (lf 125908377182403)) (node (lf 974899) (lf 765686710423339016) (lf 974899) (lf 974899))) (node (node (lf 1663115) (lf 98965107228724) (lf 1663115) (lf 1663115)) (node (lf 97318390243469) (lf 1026922976333217820) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 8412670166292385923136) (lf 1663051) (lf 1663051)) (node (lf 3293449) (lf 738667311682322444) (lf 3293449) (lf 3293449))) (node (node (lf 15944596496403) (lf 105561572507659) (lf 15944596496403) (lf 15944596496403)) (node (lf 65425170161703) (lf 7822284272944942678060) (lf 65425170161703) (lf 65425170161703)) (node (lf 14430134419) (lf 8412697198885266473044) (lf 14430134419) (lf 14430134419)) (node (lf 3522871) (lf 936849887495585812) (lf 3522871) (lf 3522871))) (node (node (lf 1269787) (lf 136348770959462) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 8043681235024925491252) (lf 12685058221) (lf 12685058221)) (node (lf 1810645) (lf 134702925938750) (lf 1810645) (lf 1810645)) (node (lf 3449251) (lf 7453250302382673575962) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630585349) (lf 819749693805658123) (lf 7453376415266868084784) (lf 4630585349)) (node (lf 1368103) (lf 8412670144302153367576) (lf 1368103) (lf 1368103)) (node (lf 56629748359235) (lf 8043645209526441345082) (lf 56629748359235) (lf 56629748359235)) (node (lf 2007269) (lf 7305793433487435923464) (lf 2007269) (lf 2007269))) (node (node (lf 139275) (lf 1026920779927552054) (lf 139275) (lf 139275)) (node (lf 11215908654132681342992) (lf 109959619084316) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 114912724082885) (lf 7822338331533634011208) (lf 114912724082885) (lf 114912724082885)) (node (lf 3162391) (lf 7305766414088694906892) (lf 3162391) (lf 3162391))) (node (node (lf 117110136283269) (lf 109960491941960) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505322663) (lf 8412634126500250615852) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761367) (lf 1117010363788755030) (lf 1761367) (lf 1761367)) (node (lf 3547567) (lf 7010456384819777716246) (lf 3547567) (lf 3547567))) (node (node (lf 15944730714125) (lf 83569729044504) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819316918) (lf 954862085505450036) (lf 12819316918) (lf 12819316918)) (node (lf 14832771233) (lf 5903624711100845686792) (lf 14832771233) (lf 14832771233)) (node (lf 83572212072472) (lf 7453232291282698944544) (lf 83572212072472) (lf 83572212072472)))) (node (node (node (lf 7231862348606289805445) (lf 981879286095626284) (lf 936859785516154954) (lf 7231862348606289805445)) (node (lf 12416491657) (lf 900814488306286620) (lf 12416491657) (lf 12416491657)) (node (lf 117661167575174) (lf 8043735281518988918842) (lf 117661167575174) (lf 117661167575174)) (node (lf 16577650871) (lf 6051198665889813790732) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214731785) (lf 954865384644313146) (lf 2214731785) (lf 2214731785)) (node (lf 3557187603) (lf 1117012562409111580) (lf 3557187603) (lf 3557187603)) (node (lf 5302214727) (lf 9150548940839411433544) (lf 5302214727) (lf 5302214727)) (node (lf 3178785) (lf 6272586620770541846548) (lf 3178785) (lf 3178785))) (node (node (lf 819738705199775878) (lf 116555078336523) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 136901614297241) (lf 1116987273641771052) (lf 136901614297241) (lf 136901614297241)) (node (lf 1108007568553951382) (lf 134699302060040) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3424597) (lf 891813891356016662) (lf 3424597) (lf 3424597))) (node (node (lf 1318945) (lf 6715425574329711493144) (lf 1318945) (lf 1318945)) (node (lf 869299194305052832) (lf 7822257256844736544822) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7047258211) (lf 5903651732698609958920) (lf 7047258211) (lf 7047258211)) (node (lf 954846693215076376) (lf 7453232293481722200100) (lf 954846693215076376) (lf 954846693215076376)))) (node (node (node (lf 9740205143286557491204) (lf 900818890580885556) (lf 8191246189211708604484) (lf 9740205143286557491204)) (node (lf 12550758563) (lf 98962892029980) (lf 12550758563) (lf 12550758563)) (node (lf 7047028805) (lf 7527172407557188288576) (lf 7047028805) (lf 7047028805)) (node (lf 1720444884563509310) (lf 6051225687487578062860) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 7674638256168252833928) (lf 900825487650652224) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 169328347742228) (lf 6863008545114027376684) (lf 169328347742228) (lf 169328347742228)) (node (lf 14027399313) (lf 9150548943038434689100) (lf 14027399313) (lf 14027399313)) (node (lf 3260715) (lf 828752501322055700) (lf 3260715) (lf 3260715))) (node (node (lf 88520954929301) (lf 117656200593419) (lf 88520954929301) (lf 88520954929301)) (node (lf 1414164371814563866) (lf 7822257255745224917044) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 52232909840411) (lf 134700510019610) (lf 52232909840411) (lf 52232909840411)) (node (lf 3359079) (lf 828750302701420570) (lf 3359079) (lf 3359079))) (node (node (lf 2886000675) (lf 9150404799263056248856) (lf 2886000675) (lf 2886000675)) (node (lf 14161600707) (lf 7822320307239519846454) (lf 14161600707) (lf 14161600707)) (node (lf 57731273498697) (lf 6493992579054663139336) (lf 57731273498697) (lf 57731273498697)) (node (lf 94567328481308) (lf 909817291662245924) (lf 94567328481308) (lf 94567328481308)))))) (node (node (node (node (node (lf 548869) (lf 100059182235659) (lf 909828290939273254) (lf 548869)) (node (lf 15235063971) (lf 7822257240352062128152) (lf 15235063971) (lf 15235063971)) (node (lf 46734412128323) (lf 9150485880549023481910) (lf 46734412128323) (lf 46734412128323)) (node (lf 1859787) (lf 828753600028393480) (lf 1859787) (lf 1859787))) (node (node (lf 13490069641) (lf 954862086377865268) (lf 8191291226307494019142) (lf 13490069641)) (node (lf 3288703019) (lf 918834384642424860) (lf 3288703019) (lf 3288703019)) (node (lf 57729796874249) (lf 900825485436059712) (lf 57729796874249) (lf 57729796874249)) (node (lf 3252619) (lf 7453178237092054122508) (lf 3252619) (lf 3252619))) (node (node (lf 1812127763) (lf 954868683447631936) (lf 1812127763) (lf 1812127763)) (node (lf 101716973625493) (lf 8412535047308448284716) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704933443) (lf 1026932872072429644) (lf 5704933443) (lf 5704933443)) (node (lf 3260721) (lf 6494019607249497178132) (lf 3260721) (lf 3260721))) (node (node (lf 101715094462601) (lf 1117012562409111563) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015911211163) (lf 837768495193604148) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765570287405265141786) (lf 134701583761450) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3285391) (lf 6493992588950267789338) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204363) (lf 125351036682251) (lf 7453340383171314171946) (lf 1204363)) (node (lf 15369281699) (lf 8043681219631762702360) (lf 15369281699) (lf 15369281699)) (node (lf 125908377247941) (lf 9150566945342316298294) (lf 125908377247941) (lf 125908377247941)) (node (lf 2007267) (lf 882806691161735176) (lf 2007267) (lf 2007267))) (node (node (lf 81000834017446539126980612) (lf 837769595577647158) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 792728653582860428) (lf 918839882200645660) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698504387) (lf 8412679173491640680512) (lf 14698504387) (lf 14698504387)) (node (lf 3260685) (lf 7010528436916257636364) (lf 3260685) (lf 3260685))) (node (node (lf 46732801155093) (lf 963880280480464968) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091763) (lf 7527172396562072010796) (lf 105015777091763) (lf 105015777091763)) (node (lf 5704933397) (lf 1026937271729553492) (lf 5704933397) (lf 5704933397)) (node (lf 3522875) (lf 7453367392674450538516) (lf 3522875) (lf 3522875))) (node (node (lf 50031738740763) (lf 136348771008632) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956087) (lf 7822338320538517733428) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364451415) (lf 1103503967784779846) (lf 69825364451415) (lf 69825364451415)) (node (lf 3416479) (lf 936849887898239002) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630814725) (lf 900814488306286599) (lf 882809992917844030) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 9150548914451132366872) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630151012419) (lf 7822320309438543102010) (lf 56630151012419) (lf 56630151012419)) (node (lf 8121147495) (lf 7453376393276635529224) (lf 8121147495) (lf 8121147495))) (node (node (lf 385055) (lf 1116992771199516683) (lf 385055) (lf 385055)) (node (lf 1450157) (lf 963886874261880860) (lf 1450157) (lf 1450157)) (node (lf 114912724033677) (lf 9150503904843137646664) (lf 114912724033677) (lf 114912724033677)) (node (lf 3162395) (lf 7674755338759085572108) (lf 3162395) (lf 3162395))) (node (node (lf 954862087250813060) (lf 1026932871938015243) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9076626847213796245654) (lf 8043735273822407524396) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 47834326425623) (lf 119855223980122) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227975) (lf 7453205264187376533526) (lf 3227975) (lf 3227975))) (node (node (lf 1279038238836817932) (lf 6862963498122637312024) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926222913568) (lf 9150566944242804670516) (lf 175926222913568) (lf 175926222913568)) (node (lf 14765654176) (lf 7453151213295266594824) (lf 14765654176) (lf 14765654176)) (node (lf 819738704393715736) (lf 936849888300892192) (lf 819738704393715736) (lf 819738704393715736)))) (node (node (node (lf 581639) (lf 1116987273641295883) (lf 7453367415764194721854) (lf 581639)) (node (lf 101166211170440) (lf 1116987273641295900) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729259987013) (lf 8412679170193105797178) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905708437688) (lf 7010429357724455305228) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5436219409) (lf 963872584167505978) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 136347495743516) (lf 12148170899) (lf 12148170899)) (node (lf 12396576851988690042896) (lf 9150611991234194735176) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3195173) (lf 7305604288900155785236) (lf 3195173) (lf 3195173))) (node (node (lf 1253401) (lf 116556688949259) (lf 1253401) (lf 1253401)) (node (lf 136901614280857) (lf 7379517383576880857140) (lf 136901614280857) (lf 136901614280857)) (node (lf 5839167513) (lf 1103472078591655956) (lf 5839167513) (lf 5839167513)) (node (lf 3359067) (lf 7453340372176197894166) (lf 3359067) (lf 3359067))) (node (node (lf 10625473221738958618640) (lf 7822230218754297856024) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 5033730115) (lf 9150422830154240180278) (lf 5033730115) (lf 5033730115)) (node (lf 13134550210374361710628) (lf 828747002958528520) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 1026904284635267083) (lf 7010555471708161441828) (lf 1026904284635267083) (lf 1026904284635267083))))) (node (node (node (node (lf 286739) (lf 105557411463179) (lf 7453367402570055188518) (lf 286739)) (node (lf 12013887651) (lf 837753100420202520) (lf 12013887651) (lf 12013887651)) (node (lf 55531042086981) (lf 918834386387435574) (lf 55531042086981) (lf 55531042086981)) (node (lf 827469) (lf 8191102041038283653128) (lf 827469) (lf 827469))) (node (node (lf 106507) (lf 981883684142137396) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 1116992771199516700) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614601) (lf 7896125303430559924288) (lf 114912455614601) (lf 114912455614601)) (node (lf 3449251) (lf 7305631306099873546252) (lf 3449251) (lf 3449251))) (node (node (lf 14161191059) (lf 981890281211904064) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 7379535393577343860780) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6107586579) (lf 112158642585676) (lf 6107586579) (lf 6107586579)) (node (lf 3391797) (lf 828759098391920660) (lf 3391797) (lf 3391797))) (node (node (lf 101715631349897) (lf 125351171489803) (lf 101715631349897) (lf 101715631349897)) (node (lf 846779546229620890) (lf 8043645206227906461748) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 999920078253867210) (lf 134702926594110) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3424627) (lf 7010510430214329516058) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1597587) (lf 136347495137291) (lf 8191264189316566958122) (lf 1597587)) (node (lf 15369347237) (lf 900803496814116888) (lf 15369347237) (lf 15369347237)) (node (lf 8412670172896167502018) (lf 1026920779055136822) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2023635) (lf 999900281473581064) (lf 2023635) (lf 2023635))) (node (node (lf 112711552868493) (lf 900819990360948790) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719403) (lf 1116998268757737500) (lf 3288719403) (lf 3288719403)) (node (lf 44535388921869) (lf 9150566950839874437184) (lf 44535388921869) (lf 44535388921869)) (node (lf 3244303) (lf 7010555458514021908492) (lf 3244303) (lf 3244303))) (node (node (lf 83418980732527781374738436) (lf 1026930675532202056) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015777091735) (lf 8412616112101741101100) (lf 105015777091735) (lf 105015777091735)) (node (lf 117112149942421) (lf 9150566962934502342742) (lf 117112149942421) (lf 117112149942421)) (node (lf 3309887) (lf 7674737328758622568468) (lf 3309887) (lf 3309887))) (node (node (lf 120409073868947) (lf 864774695634042904) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823216705583) (lf 9150503893848021368884) (lf 69823216705583) (lf 69823216705583)) (node (lf 12913148743045081579550) (lf 5903588682303826657288) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3441023) (lf 7453340374375221149722) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221568645) (lf 918828887084204043) (lf 891820490707484740) (lf 13221568645)) (node (lf 12416508069) (lf 1026904284770107416) (lf 12416508069) (lf 12416508069)) (node (lf 98531217785703672605851654) (lf 900822188511789114) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523800663) (lf 7674755336560062316552) (lf 8523800663) (lf 8523800663))) (node (node (lf 1187979) (lf 864793387331960843) (lf 1187979) (lf 1187979)) (node (lf 12953460881) (lf 1117009263874179100) (lf 12953460881) (lf 12953460881)) (node (lf 936861435992506508) (lf 8412670170690432434248) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3293467) (lf 6272568606372032331796) (lf 3293467) (lf 3293467))) (node (node (lf 84022336846697872777953286) (lf 1117004865827602443) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416639157) (lf 8412679162496524402732) (lf 12416639157) (lf 12416639157)) (node (lf 118211661586583) (lf 1117018060370149476) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195211) (lf 7010510428015306260502) (lf 3195211) (lf 3195211))) (node (node (lf 4228128799) (lf 7822194189957278826520) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389089) (lf 1026919679543509044) (lf 106115691389089) (lf 106115691389089)) (node (lf 6913024067) (lf 6051207670890045292552) (lf 6913024067) (lf 6913024067)) (node (lf 900803493189844999) (lf 7453376406470775062560) (lf 900803493189844999) (lf 900803493189844999)))) (node (node (node (lf 1630343) (lf 819754091852234763) (lf 7674737351848366751806) (lf 1630343)) (node (lf 90067113590792198824411146) (lf 864790088797028380) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120453641) (lf 9150566947541339553850) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007229) (lf 7674512144379207122956) (lf 2007229) (lf 2007229))) (node (node (lf 14026940557) (lf 102261426962443) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 7527082324569524437036) (lf 12550824099) (lf 12550824099)) (node (lf 14027432137) (lf 1117002667207360584) (lf 14027432137) (lf 14027432137)) (node (lf 3227943) (lf 6272613642368306118676) (lf 3227943) (lf 3227943))) (node (node (lf 18143619768329) (lf 1026938372113596502) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711622809) (lf 8043600170231632674868) (lf 16711622809) (lf 16711622809)) (node (lf 8120868937) (lf 1103486372243030036) (lf 8120868937) (lf 8120868937)) (node (lf 3539291) (lf 8191246163922941165590) (lf 3539291) (lf 3539291))) (node (node (lf 10805780625) (lf 810731502655930392) (lf 10805780625) (lf 10805780625)) (node (lf 6644392003) (lf 7822284278442500816950) (lf 6644392003) (lf 6644392003)) (node (lf 1099004218327990436) (lf 693629116385280008) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 1116976279532273688) (lf 891813892295540772) (lf 1116976279532273688) (lf 1116976279532273688))))) (node (node (node (node (lf 1106053) (lf 112155286536203) (lf 8191264187117543702566) (lf 1106053)) (node (lf 55528894275619) (lf 7822284261949826400280) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907571876035) (lf 8412670160794827784246) (lf 125907571876035) (lf 125907571876035)) (node (lf 1704112) (lf 7010528434717234380808) (lf 1704112) (lf 1704112))) (node (node (lf 1155211) (lf 98965375467572) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 954865381221548060) (lf 97318390292645) (lf 97318390292645)) (node (lf 110514207752328) (lf 918839885556187200) (lf 110514207752328) (lf 110514207752328)) (node (lf 3211529) (lf 7010501415318493364236) (lf 3211529) (lf 3211529))) (node (node (lf 14161240211) (lf 105562445234240) (lf 14161240211) (lf 14161240211)) (node (lf 34638307680295) (lf 837764097147093036) (lf 34638307680295) (lf 34638307680295)) (node (lf 14295916691) (lf 963886875335639124) (lf 14295916691) (lf 14295916691)) (node (lf 3359031) (lf 882806691967041556) (lf 3359031) (lf 3359031))) (node (node (lf 828746454143238280) (lf 125352782102539) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685107373) (lf 7527172400960118521908) (lf 12685107373) (lf 12685107373)) (node (lf 1810651) (lf 1103489673596534846) (lf 1810651) (lf 1810651)) (node (lf 3375481) (lf 828755800259641370) (lf 3375481) (lf 3375481)))) (node (node (node (lf 872488965) (lf 810742494416699403) (lf 7453340386469849055280) (lf 872488965)) (node (lf 125906229502117) (lf 9150503878454858579992) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 7527136375461634375738) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1728691) (lf 7453340364479616499720) (lf 1728691) (lf 1728691))) (node (node (lf 7527046280383705464964) (lf 963870384875814966) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 963880277192015900) (lf 4228243499) (lf 4228243499)) (node (lf 44535388872717) (lf 1026926276613275712) (lf 44535388872717) (lf 44535388872717)) (node (lf 3178773) (lf 909828289194442764) (lf 3178773) (lf 3178773))) (node (node (lf 99516071190661) (lf 1117002667811340360) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669463) (lf 7822338316140471222316) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098995421161226388) (lf 1026938371241181270) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3440961) (lf 5903651740395191353366) (lf 3440961) (lf 3440961))) (node (node (lf 981886983751221386) (lf 963853888912588824) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105565935583414) (lf 8412670159695316156468) (lf 105565935583414) (lf 105565935583414)) (node (lf 14967087313) (lf 630578721601978376) (lf 14967087313) (lf 14967087313)) (node (lf 9060532235) (lf 7674755346455666966554) (lf 9060532235) (lf 9060532235)))) (node (node (node (lf 11074183301) (lf 963864887317676076) (lf 936857586492899398) (lf 11074183301)) (node (lf 12416508041) (lf 1116976278928293912) (lf 12416508041) (lf 12416508041)) (node (lf 118210990497987) (lf 9150503897146556252218) (lf 118210990497987) (lf 118210990497987)) (node (lf 7986667575) (lf 5534689831825006821388) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140957193) (lf 900822189384204346) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 117656200593436) (lf 1466419) (lf 1466419)) (node (lf 5436465227) (lf 8043744296414825070664) (lf 5436465227) (lf 5436465227)) (node (lf 3440925) (lf 5903651739295679725588) (lf 3440925) (lf 3440925))) (node (node (lf 100615582834835) (lf 981901273039798283) (lf 100615582834835) (lf 100615582834835)) (node (lf 136902151184567) (lf 981879285223211052) (lf 136902151184567) (lf 136902151184567)) (node (lf 135804116066455) (lf 1103490769484300296) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244369) (lf 828759098526138390) (lf 3244369) (lf 3244369))) (node (node (lf 6375596059) (lf 774702705636900888) (lf 6375596059) (lf 6375596059)) (node (lf 106115288670369) (lf 7084387493895012302902) (lf 106115288670369) (lf 106115288670369)) (node (lf 1859779) (lf 7453160220494521352200) (lf 1859779) (lf 1859779)) (node (lf 918817891967762443) (lf 6494001601647080685604) (lf 918817891967762443) (lf 918817891967762443)))) (node (node (node (lf 9739988966106397196292) (lf 864790093561856052) (lf 909831585313407038) (lf 9739988966106397196292)) (node (lf 10994520702000933650442) (lf 963869282075574300) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436416069) (lf 1116994970223165498) (lf 5436416069) (lf 5436416069)) (node (lf 210015244697662) (lf 7305586270103599759372) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 11879587985) (lf 102263642112058) (lf 11879587985) (lf 11879587985)) (node (lf 169328347856932) (lf 8412526040109193527340) (lf 169328347856932) (lf 169328347856932)) (node (lf 14027432081) (lf 9150539935839179931724) (lf 14027432081) (lf 14027432081)) (node (lf 3162411) (lf 7453205263087864905748) (lf 3162411) (lf 3162411))) (node (node (lf 2214797333) (lf 1117010363385823243) (lf 2214797333) (lf 2214797333)) (node (lf 32439015923739) (lf 7084387492795500675124) (lf 32439015923739) (lf 32439015923739)) (node (lf 1549285556453179416) (lf 1103490770423824406) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3514795) (lf 6051252716781923729434) (lf 3514795) (lf 3514795))) (node (node (lf 1335331) (lf 7084369463003828371480) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 9150449851752004452406) (lf 14161584323) (lf 14161584323)) (node (lf 13208400238713586335814) (lf 8191075019440519381000) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 83572212875288) (lf 7453340379872779288612) (lf 83572212875288) (lf 83572212875288))))) (node (node (node (node (lf 1597573) (lf 117656804573212) (lf 792726999885283370) (lf 1597573)) (node (lf 10773348923200854310916) (lf 864774699795087384) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747322053) (lf 8043744286519220420662) (lf 117111747322053) (lf 117111747322053)) (node (lf 811059) (lf 7305703361494888349704) (lf 811059) (lf 811059))) (node (node (lf 1155085) (lf 98964502642699) (lf 1155085) (lf 1155085)) (node (lf 103915728511117) (lf 102261426962460) (lf 103915728511117) (lf 103915728511117)) (node (lf 12175202411205714526218) (lf 954868680964603968) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 3326217) (lf 7010510422517748121612) (lf 3326217) (lf 3326217))) (node (node (lf 29139004465171) (lf 105562445430848) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424633159703) (lf 7896071249239915102252) (lf 65424633159703) (lf 65424633159703)) (node (lf 14698569923) (lf 9150566961834990714964) (lf 14698569923) (lf 14698569923)) (node (lf 3359035) (lf 101165002719252) (lf 3359035) (lf 3359035))) (node (node (lf 32437673631771) (lf 9060728934) (lf 32437673631771) (lf 32437673631771)) (node (lf 864795044787683500) (lf 8412616116499787612212) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1810637) (lf 1103490773510832196) (lf 1810637) (lf 1810637)) (node (lf 3473785) (lf 7453277323980437848090) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1409392645) (lf 819749699509993516) (lf 891809490222497840) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 954846690732048408) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 47834058006599) (lf 8412580091001303466042) (lf 47834058006599) (lf 47834058006599)) (node (lf 2007253) (lf 7453367386077380771848) (lf 2007253) (lf 2007253))) (node (node (lf 253969) (lf 100064618659894) (lf 253969) (lf 253969)) (node (lf 1369121227842879504) (lf 981896874993221660) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 114912724082829) (lf 7896125307828606435400) (lf 114912724082829) (lf 114912724082829)) (node (lf 3211543) (lf 7453340366678639755276) (lf 3211543) (lf 3211543))) (node (node (lf 810731505810817156) (lf 954875276826345483) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135802505322647) (lf 918828888829296684) (lf 135802505322647) (lf 135802505322647)) (node (lf 5839151127) (lf 1026940568653824090) (lf 5839151127) (lf 5839151127)) (node (lf 3457347) (lf 7305604289999667413014) (lf 3457347) (lf 3457347))) (node (node (lf 18143888187405) (lf 1116976278524887064) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 8043744285419708792884) (lf 1581121) (lf 1581121)) (node (lf 14899970256) (lf 828743704423596040) (lf 14899970256) (lf 14899970256)) (node (lf 774702701744422923) (lf 7453250305681208459296) (lf 774702701744422923) (lf 774702701744422923)))) (node (node (node (lf 1105927) (lf 1026915279751708683) (lf 111063023288394) (lf 1105927)) (node (lf 12416589961) (lf 918828887084204060) (lf 12416589961) (lf 12416589961)) (node (lf 117661100425350) (lf 8412670162993851039802) (lf 117661100425350) (lf 117661100425350)) (node (lf 136356019486902) (lf 6124985642184786214924) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 3288473609) (lf 954865381221548043) (lf 3288473609) (lf 3288473609)) (node (lf 3959873587) (lf 119855223881756) (lf 3959873587) (lf 3959873587)) (node (lf 6375989323) (lf 963880279876485192) (lf 6375989323) (lf 6375989323)) (node (lf 3211553) (lf 6493947549655459119124) (lf 3211553) (lf 3211553))) (node (node (lf 963853893275631750) (lf 116557561512020) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12953526453) (lf 94566456541228) (lf 12953526453) (lf 12953526453)) (node (lf 1108003719927611542) (lf 1103463281961631756) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3490133) (lf 909828289865531414) (lf 3490133) (lf 3490133))) (node (node (lf 35736342732825) (lf 6862999526919656341528) (lf 35736342732825) (lf 35736342732825)) (node (lf 869299194036617376) (lf 7896044233139708969014) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6778806309) (lf 6051225685288554807304) (lf 6778806309) (lf 6778806309)) (node (lf 963853892201398296) (lf 7010528450110397169700) (lf 963853892201398296) (lf 963853892201398296)))) (node (node (node (lf 9740205143287027277830) (lf 900818886352863243) (lf 891820485338775620) (lf 9740205143287027277830)) (node (lf 837764100167843978) (lf 1116991671687872540) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 4899512329) (lf 7822320312737077985344) (lf 4899512329) (lf 4899512329)) (node (lf 3162371) (lf 6272586616372495335436) (lf 3162371) (lf 3162371))) (node (node (lf 1204243) (lf 900825487919087680) (lf 1204243) (lf 1204243)) (node (lf 103915996995749) (lf 7084369473998944649260) (lf 103915996995749) (lf 103915996995749)) (node (lf 1712273) (lf 963882478899740748) (lf 1712273) (lf 1712273)) (node (lf 3309867) (lf 7010501419716539875348) (lf 3309867) (lf 3309867))) (node (node (lf 84122774184073) (lf 1026940568519524363) (lf 84122774184073) (lf 84122774184073)) (node (lf 1414162721943142426) (lf 7896044232040197341236) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224275530) (lf 1103472079396962336) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3424615) (lf 7010483408616565243930) (lf 3424615) (lf 3424615))) (node (node (lf 6644129827) (lf 819738703521300504) (lf 6644129827) (lf 6644129827)) (node (lf 15235342531) (lf 7896107283534492270646) (lf 15235342531) (lf 15235342531)) (node (lf 66527500755017) (lf 7305649318299359805448) (lf 66527500755017) (lf 66527500755017)) (node (lf 98965106622492) (lf 7010528451209908797478) (lf 98965106622492) (lf 98965106622492)))))))
set_option maxRecDepth 524288 in
private def p33859 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13e430b52498636450a923c16b00ed49163a28694a48706140fa524183ea170291fc281057948f634a807ea477001403b516da2da033291cc2b522851d3e3d2874ea463026c06942cd859a034a8b7c0cd22de0542355c0cd0d561abc3d187950d2a1d1c918844ca46f01b4069523589e6185a919c07f236e07aa918c00700f548be18d9150a45b09dc00781a8a45700dc0535229a36a1bea343c0df09ba1a1a8f2c061007607ec8f282768d6b1ad40665227819a1aac3d1869500f54896030816f02a1488e1d181e4a44346d43ab468788ea0184343521f8d56033290ec281057d45168a28240a437062c0a0478d8f4e1e34311521380c2484a90cc3750761485e8da870488b30fcc22c521580c201fa909c03b00ed48460b780dd05624542907c061007a120403c520d81be482e1e082c2a2a301848bd87730de608fc007800522a145ee030869d0d8a45ea8b6d16d04891cb63c3872ca413041c0e9809306ea0c6c0d491f9240f45c436552058ee61bfa3a1c7950e85480e08491c48e9b1cc43a652018ee61b3a350c6a1019947fe35680cca3fb46dc0f251fba36a1a928fcc107029d09be049826ea3ef0e941e151f58f5a1c863d38720a3e745c437051f18f0e1bf28f7c27123db028c8f5c6ff0ee61aa28f4c09701da0a748ab51e78f361cda8f2c6ff002a1dcc34551e38c8a198a8f0c7ad0ed31e9c3b45119a2e21bea38fd1190e3d1e6e3ce879a8d671acc066475b8f4e1d6a8efc16905f1477616d82f8a1b71bdc86d82bca3b707f48cad1952285476607581f4a3af03540fa46938d261c7a8ead13105ed474e16d82f6a3a30b441ec51cf85be0eb41bd51cd81d6442a3d4c7ab0f5244d28e5c2db06f61c7c3d587970cc5472615d8268a38f03a434651c580d60cbc0ae51c3831e0f3c8e0c0f103e946c616d91b0a37f09c48acc0cd22b21be28dec7a30ded46ee0b78076a3731e5437751b78dc246d63ca8698a33f01948cf51b380c603348b78154a3630bdc334837aa35f1eac38f51ad850e09c28d5c2f7235344c433151a1a3421a8a8d3c283234b09c48d1c6f9234345d415f50d38096434a8cfc03900ed44ce8998662a33b1e94351519b8d561bdc06681a704ed466684d8778a32f024c03281fd2302465613891938dda46463d286f8a2db45b4377518f80ca46028c6c09701de02ca350c6ab0f461a828b4c0db051e0afa346c097009202ca340c6eb0de61a0434686950e9645a28c5c6af01991a1e06686ab0d5e1a0434386950e8e45a68b4807aa3131e543a3518787ca460422791858de61dcc3a551838e120afa8c0c1fd048145fe1e781f4a2fb033435586810e020afa8bdc0770006053a8bcc0a3057a45de35191758f4a1c0a8b9c09d01a545ae8b580cca2e31e54360516f8d8245b63ca86aea2d71ac4868814e8e131a343845169800e113a885c0972215459e3d186bca2cb01dc89fc0cd227e1a528b1c3bf058545863c386cca29b4534375515f83a6053a8aec7a30dd5456e3d286c88e8b1e8c3a251598f4a1ab28abc05301654556084815ca2a71b0c3c386f0a2a3053c03b914f8d7a45363d18694a2971b7c35cc7a50d71452616883e0a28f1a3437951458de6033434686b2836b02640da514383fa08fa8a0c2bd019a1c0489fc7a30d55442e02880b2836f02640db509d8c8a427238ec63f083e168429946918d221c72334d10b0e3d083631f86688417082c1068638a27b0b4430b513b86f618842c0513982b20d1a89bc1a3038544d63228678a1eb43d438f513385f244c63cc870f8f4e1c3a896c64122591a3e3cd868f0e6e0f0a897c2bb078544b6170830ca257196c879512982360be2893c65b0c760d5c33446678c76199a892c65d21e5448e31082f8a243432c01946938d261cca88fc63b06ce19a288ec7390789446e3288678a2331a4c39983c4a22f0f1419191158e661c5e3d58716a22718ec1b78668a22318ec17183670619443e28485808e231c441e2868f0e6d44363d4910b8f561c32884c2d905f1441e0448498a20b18fc171813b0619440e2cd8672a203053419150ff8c760dac334478f8f1e188a87ec6d70ebb1e743ae50fb8ece1eac36950f98eda1ddc39250f78f561d9a87ac7ab0f2d43ce31d8664a1e31a3c38d8322a1df1b5c876c79d0e210b5616a80d2a1d7168421384cc8bd718f42f550e98ca20e9c19050e784060a6413f50e58606043409f50e387f612a2870c17d021204fa86fd0d51caa11c472450dd857e1bac86dc7a30e0143661cb838ea1af0e6c33950d5890611ac72650d380d203c40c4808aa1a31e1c36150cf872a0b8c18550cd81360e3c47050cb840a081c31c455b8ab64326037845aa18f01bc22c50c583160c1c09f50c380de199432c845ea18303c40c181f48a47043c29150bf8b3e13423b8c7a30ee142f62cf84d4a1772c8c1cb8c408cd718ec33544a9813a12a22b0c5610c5e156a85cc5bd0ce542de2db8672a16b190411985f0a16716e433950b1a15e156a854c09d07ea42a2857c06f09160fcc22d50ad80d2123c22d50ab80d203d4248808aa15312f425450a7891e1162852c20904fd1dee3d3877aa14718a4850c59f0ce5427e27d80d2a13b198c33b879721371eac3d450998c5e18a41ae8668a12f045c0d950958a2a145c01950938c3a0bda848c2df07460de2847c2090495) (ReplayFast.packedGroup 6 0xc6c13b86fb0df21bfc3ca87a50ee61b0439486cf0b4a48640d48167077e077c8e08fc08de30acc35e86f10de63d54755831b20ea42ce8598fe2a1bb07542d291f303c942ce12e9022a0eb036c03281f9051e437411f46f38566024c0fe86f31e8239e41ba82770df21e943818285202f036c15f46f3863607f4049806505661bcc743828523291bce18d81fd01260194159837524f91bc615990011f263d44751809303aa0dd408380db050a09cc37c86ff0f4a1dcc38186cf035206ec0de8fbd1e0a03c40c486eb857a1b0e1df81f48d7b0acc21f87471f3a3d540ea831b0d8601a4074804902ce022c083806520463dd435e86f301ce1dcc81686c5091e05542a2902a8d7b3dd437587a30e021af2361c31b0b4a1b0c3c386f10566408c7bac06504ba49347f1474785661d1c7a0831b03fa024c03291430dde1e5437d8271050636667c5825d1f491d1e0fe809300ca0acc1ba82770df61be43ca87a50dde1c0c3a380e701c649240fe8065009203a415980691ebe3dcc7a3818f01163dd424782410bea3db23a3c2b30d7b03a490e868c8b4b0754032831b23f110fe02480e900d240047c98f5103aa018c21f80c301ce038c80a8fbd0d7a1bec2d2879502ce1d1c04590ab08c2123c80790110a8a0f9422646bd86ea03a4159923a8b4b041c03186fb0f2a1b040a885430b76405a21fd00106ea10fa22fc25d200d10fe07482b30d1a48ec14091a285830f041604247848e169480590371f5e409c71b8f67209605cc21f810703a6037c0fe80910562019435e8f231b32117c7e54d999b3203ac0c5910b050209c48dd907521660e6c0fa46f78d2a1e8c37b91ac8d7b041c0e980df03fa024415880650072467c34a87a30cfe1af4375919b002a054412083e3088e431629e86afa50241b221fc10703a6037c0fe8091056210fc7e590c503723c8c22fd1a502de037c1588065012e0a041418ff700a602cc05d80d101de0c1c83991570f2a1abc06684d920da116422f853d02a21af424287a324791166018802f047643ac0a2407f80ee01fc01e846108b2419a8abc16f00ca1a64360807f244a1184237853d08ba41b2862c16f020e074c04881ab0d921e9436f81e6887f05cc08381d301be07f404882b100ca455c13886fb0df21e543d286990d821ab48cf921300ee01fc0a880cd1e463fdc01a8461087e43148368021005e116a8abc0eb012e0a0414191571fed1b3604892788b4b091c8c99003200238347c98f5101260dd406f81d5020e1b340d681a90b4a3ef40b783c1248e1be43d286df03d5491e06f806101260acc13b800500ee1d9e34c87950e0a482a2d2c0df00c2024c159809f03ba03ac91d86fb0f2a1a6436085a5202e05cc0a885090afe16ec3b390150f5612143698079007207222d2c6f90f4a1ab437d87950d82169291dc093012e09dc13981fb0502455c7ee51bb8df61be43ca87a50d821ab493881508d9b037c030837501260acc36586cd0f2a1e1c34c86fd04ee09cc0028281247646ec7de523b80c247349238f04a3b705cc0ea80df00c20dd415991f90d7a1e8c34a8061012645ec3b986ff247609da8c9c2470572464c934831b1e823d6c6eb8f550122037c1ba81fd04ee1bec37c87950f4a1a6438191db24163d1a8edc0df01d6476c1df81f502ce062c8cf8ed4a3b7037c15c82bd0502473476a8179233d464e15c8065232637b47cf8f9d1e82037c04981fd03b248448a191511f061bbc0b587951dd21bec8e6828104e1464e15c8065012249fc0ea82b924ee4072123d26f2326091c8ed9003200238347c98f511d460acc049837500c2037c0ea8107006e0a1413986fb0df21bfc3ca87a50ee61a6436086ad0d52028c0dd8fbd0b4a405c2dd901502e6121403c45a581be018415980cd0b4a05cc0a851db863649b47a04247a4de476c937809103aa091c80190011c1a3d4475182b306ea018414282730df61e54360817323f1091e0ea809100ca0ae493d8e21203a3d6c758837503fa041c06b803704ee1bec37c87950f4a1a1436086ef0d5a00540aa8247019a4a161f18447250714f481e928180de117a93dc2b900ca024493d927f86ea07f493ec2770df61e543779142a4f70ae40ea9277a4ee3d52938c5a5019949be80590371f5e409c71b8ebf056202440fe80df050a46928c9d2712326476e7c98f9f1d0e3e7403282b9011e0a148ed5193a4e202440ea926f03aa024415c9193203a3d6c1ba81fd020e49e60d69201a3e209da8c9c2b903aa464c083920124ef386c06f927582e64542939c5190b25480615c806503aa02441ba9200a3270ae403280911eaa39e41ba9143050a464c1395271a4e23e4c18d8f40a4e302440ea926d24df400c8008f511d460acc1ba8107050a06b413991f1a3e21b32936c09105720c6c7ad8dd71eaa39e406f837503fa0a148d182768e5f1dcc397472b857201940ea92190e56450a900d143035a4804379526b8ce20f62395c6ef0f2a1caa934d00724cf0c6c7af47518e621d42932c4f109991b1e3d186c6a4c7023c06d828f0082028a930c10102d2053a92fc02f086d497604c924ea4b701b4199815ca4b300c421b525782ae04628acd15904ed42ae02790aaa4ab0194120525384ba0a92358c6b101994946140868ca4130194904524f81f6034a350c6a1014d49360fc823ea497)) (q (ReplayFast.packedGroup 6 0x484c03b8035006e04fc1838e9a8d473bdc73682850581116e1598df5248e36d208ec091056640047068fbd1d460dd406f81bb006e0a148ca40cd819a3e7475590011c3645547868179037a037c0488039233e1a5c3d286a3014a184c05140cda2aa0acc0358093019a3ba47c98ded1d0e00e40fe80df050a09c437d86ff0f2a1dcc34c86a924da028c0b3811d02ba00bc92840cd81264554159806b03aa0dd493f81fd04ee1bec3ca80cd02ba059c0c2926e819b0acc049837503fa09dc37c87a50d5a1bec3ca86ef0d321a1403281d5005e03fc8d3928f01be03348c09291037a00e400a807b088e118422d8ec2a52339b401b801500f6111c230845b1e594a3e6e381bd1b6949fe0498ea31e0a0a1408181bd04e647c40d4515580d605f48aa42a3848e0a8c7cf9003203a02440ea8375057207f413b86ff0ee61b3c819920d1f8248fc7898181247e4a24789523f8122040c0dc81a8a41b01ac0c2923e8547090412382a31f3a400470d81d5241a3efc1e0927f1e1a4a24946c181204548ce2429232a517175c019528982124a1e035815ca4ff037c0ba81b923fa467a906d20d24ef0614811520d9b0a01ac0ae801b24991c1634c87950e0a0b0a151c241048e0a8c906927724f637b47c187671dd249f60c08fa4a4f707f404982b300d60dd493c82770df21e94381927d030249ec7e2527d9dee49ee14382c0a4ef0acc7068f931f7a037c0ea8375078249c47828181200d48360359277241a37b47c1876722aa3ba23b3c0df056605d43b3919ea41b01ac93c9155241949e6159809303fa0dd413b86fb0f2a1bbc34c868500ca040c8d381b91bea037c01c9181002a01ec1f1843d08c2116c7e7520d8566024c0fe837504ee1be43d287031b8e483477b5277856601ac7068f931f7a037c0ea8375078249c48aa8f04a4e305d40dc86c903c90a8e04982b30482091c15181fd24a6059c0c2817d24de1e5437d827706ea3e92937c6991c563c6c936c0df233d494e035923f82ba006c91f525183fa019404986fb0f2a1a1434c86ef002a01ec8c0843d08c2116c7da524d81d6025c05981f523f20e6c152523f81d6025c05a80b303ea167c1cd86730c4e1832151c241048e38347c982a30d87061480342a381d601ac0ae86c30036037c6c180eb054607ec7ee91f981d6450604b80b501660a8485042a380360dd404982b3012e09dc37c87a501661c0c91f4241848e09047cf9003203a02440ea8375057207f413b86ff0ee61b3c1518eb10d82410c7e080d9037648041448feb04ba40ca821c06b03060572360c09101fe04240d481bd1e250a8e80e82b9012207f41ba82770df21e9435686fb0f2a1bbc0ea91a51f8240cc02480e900ca01ac0c3808b230241142fa903d091e410407280cd09b6410c2a981628483091c15986c105463e748a08fbf07820904811818700d645547558f0d007e3efc7ce81bb01c602448bc828f0d1b09747f142419f7e0f047ce81d50566408c0c3825d0482042434651ed89b61384816848f20551a3602480e90d1a04fc1ce82a484830124035818704ba3f8c0fc903101d2022c7df80e31f3a02447868103008a4944120514183aa0244159806b01e2060c0ae801b01fe042404591a51d56408c786803f01b603c412e8fe3206207e414786c30483019415e91410e0a1e5434286e90dde005410f8241088e178c815848d2051199632c866485470acc04981fd054647b48fc8e871f060a14924c2710df21e9438182c0a3f307f415991f91d6e3f14923c0db050a06ec90051bba3760a1475b523d81fe04248d3922da45a06ec0dc8e6ca45b3a440de8ef6a3f307f48fc82850506486612e8e9aa3f3061c159809306ea09dc37c87a50e061bec3ca86e905823a4406d9201037a47e40258ef6a403024c1ba82770dfe1dcc35491a70006028a160c2b3058147e674881bd1dee042409f82f3060e3eec020821ca3db47b4375cfa503fa024c159825d1f160a0c3758270a3db07f404982b306ea09dc07481fd0d1a0a0437591baa3833f140dc8f1aa3771be43d2870305663f14160c0e305811bae37c87a50e061bec3ca86ef009203a403282b300d6061c04582410dd6039c0718fd315d73f5424785f51f9d1bae15982be854707f404982b300d603c40c1815d01fe044c0848391234a0a8c74380db050a09c437c87a50e061baa151c18303fa024c1598375234e09dc37c90c10f4a1c0c1518eb7037a3c6a151c3bf04ba0f541af82a315d646b614282831d352bae15e89c715d6036c0918e6ca34f024c0ea8375240206a28d2c0f121821a341cd925307b11b0615990011f260dd43608fbd23370f0407183750566466c80346c981261b8c36f87870f4a1bf4364922ca337024c12e8fdd03f60a0c86d8276a2eb45d437c46c1812601ac0c1815d004e006c0848f050d823a8c06d8285007e06f48cad1ed04e51b060788d8321821a3405a839b2141091e12386c1201640dc813904b1f5e1bcc8abcfcb0122464c0719156a3270a0c12e8ff6a2af07f480bc2b123491bce04886f3202e3afa8a1cff704ba412a80bc2b1012207f414282710df21e9438190168de703c415880690092412c12e818f0de23fdc045907701ce0a0c8399197091e17d483646f183fa0ac412e91a71fed1b063788f9f200640747ad809103aa0dd408382b903fa) (ReplayFast.packedGroup 6 0x1e248678f551e1a4a340bd83150f123d541588747047e07e43754747862a1e247aa80df228e1a7490986eb8dd63f8a22dc0df0562116c93b8d85062a1d1c0fc8fe300a647e23a3cd850ece3c34158823f228e1a740bc87468ecf0144926474781be361403b80352499116e81381d5062a49d47aa407f887e0ac40ae8065019a0c540fe845b0e8e38dc7d78fcb01be1e2415190a71ece3c8c376914700d6464434e827105063fdc375816702b2485403f847320d91ca613b91910e511d1e0fe82b1062a429c376919104ee09c41ba82831bda3e0c7c587670f123ba47a0927d0dd7042402986f9027e057c18386bd8cba0d0a22dc1fd05620c5435e8e37214e1bb48a391910d3a09c414091cd08b63c8a35ec31503fa0ac485386ed228e464434e827704e20dd41408ded239a3ba422dc17924d9057621f80cd062a1b0c0ae843f019a0c5435e845b1f7e409c81180e3056209747f181f9047e4574380879c88b7116c3758fae8de7040c3d2445b83fa0ac485386ed232209dc138837508b51af621f815d019a1af4122902722ae3eba0aec43f019a0c540ae86c3a06e3e7c80e82b706ea07f41a4c27706831bec8dc823e848b0d04318834882bb0124074843f00ca033418a82b102ba3e74813809103aa1af40c1808b08c209148118f750dea451c8ae87590d661c048f6902f0b7640b415f84ed050212ac05b424588c20ac406180e7205a42ac2479029206240ac1f285f5048a11668c2844e82bb10fc15880cd062a07f422c8183214e1bb48c8827704e20a0c0ae83751b31057602480e90116024c0ae4459887e1d1c3798fae887f3e4c805900120060dd415b843f1d460a1406d91a304e510fe7c9900b03aa400415b83752006033418a8097087e383406f91db1ea201ac3618fbd07820ec487387291e0a4644028810904ee09cc0fb81fb050200cc7ee923b017603bc22c8307200d1b0e7c991db1ea21b0c7c981d506ea03ac15b81f524760efc37e872d076144160bc8076887f3e4c8059001200610fc8cd91a51f79439e0e59270a1cb018491946ad855e1ab286ac2b72401116600f8458a19b023c8bc46a1811e1a82861c06522891eae032916c8f4f192c8e5468781264792340c0950d0d019e03386808f4b0adc8d347a389b613aa3cec2b324151e5631d90c28f2702648664791839a49823c7c06f249d1e2e0e692248f1307349084787811e48aa3c2c2b5232d1e0e24290d480f7018403d407780c201da03ec06100f901e60308078835302440d4423f80ca08fa053c08f014d02a604780a884eb024c13a4271812609c20d5c091035506b604881ac88a3019c228444f80ce113a051c08f0145127e04a849e889b019c226445580ce1152229c06708a5090e0328242848b0194122415580c605520a8c06302a1054e0318152829f018c0a740a5811e029213bc09304ed128604a84a084e7024c13946658c7619923c0c18524b51dfe3ce878e8eef1e743bf471b8f3a1c6a36ac7a70da91a163ca86848ec71e543b146e98f2a1ba235dc7950d751cf63d1921e8cff1e8c33f473b8e7a1cea393c73d0e4d1c5639e87148db71cf436d476d8eee1db23afc7770ebd1b663bb86d887e31e241f8477d8f121e02345c7ab0d151dd63d5877c8e631cc43c247738e621dd23acc7310eb11d963b987828ea71e1c3b246e38f0e1b8a341c7a50d051d063d287408dcf1e9437346238f26188a39fc7910c451a2e3c5862289c71d4c27143f18e7e0fc200ac68b00291a2634480148d0b1a1400a46838d06005233fc67f00291a6606e80610d31436e1ba81d5056e0ec2867c0610396037c0ba803903721a62853c06524714296083806322bd425e1838057031604fa847c1cb247d083632c820ca02f0e5488846ff872a441237cc05721c91bde04d90e68de301bc85340bb812e02ea05bc097016d17b631e85ec861f190418743118c820c42125c06d049509fe04d827e8ddf026c85245358c7e14d20b1c06b02c505960358164811701a404540b5812e02d2059c097016502e604b80b882c301ac0b0415f80d6057a2f8c63d0be117be31e85ee8a7718fc29d45378c7e14da299c63f0a6514e631f8538861b190418643138c820c4a185c64106151b3e04c9096836702640d941b1813206c222ec06f08b91b060c092028d471904867424780da423a120c04903124932066c247019a402c81b82411f963ebc81386a31c6e0a8c79192890302412a356d0db04e10a8e07181fd01220ac40ba82a28d4709047e59027206e116c7d780e303fa024480b445ba326412a120d02703fa3ebc04890370562455479182411d7e036c142803f037a47ba120d1551e463ebc1208e37206e409c0bc80df03fa024415882a38dee467a120c0eb0122409c81b806b03060124045815d82ba118415880650186039c83990ab091e419c83b906d0bea461a0aec6f120950336123806b04820a8c0668f9f20064074758809103aa0ae41ba81fd04ee1bfc3b986cf0d8240cc08e8fc1247e3c4c0c0815c823b01ac0c2815c819b0acc066811d1f263a1c7ce8f83011e0a140fe9248823b075408e806508b6386c7558fbf01be00dc1e081bb02f61a668fe807688b70244159806b06ea07f493c927b247a09dc37d86f90f2a1e9434c870308b646ec35180df0d5a1bbc14282be8ddf05ec74846ad80ca))) (q (q (ReplayFast.packedGroup 6 0x54066807f0d5a4844074922902ce47941b483baa45301443608dd7244a05c48f25225877a0eec1c9838f05c60bc409f521f812e024c90086b3240a47ba908c07f019a005435681fd00a2480e071919aa403136472391fd80de034a8fcc1cb0dfa47c637181e6a3df1aa413851e5862a0cbc8528dd6a2c71c248b191ba8d5b1ab48f281771b8d479612e91e502ee3c02356c1fd055e1ab48f6c28704e147ae30685d10bb208ea8f2c0e321d51ab60fe82af0df646e411f831501c6072c37e86e322c21ab46e381b9211e07fc0f246ad83fa0abc37d91b9047e0c5437e916101c61ab412e845f05063c048d2908ea3b70fcc94051d7831607d28e5c077006e3ada8ddc1fd22ba46f48d6c23f04ee469e18a91a586e60ed28d1c0df0d4946060fe82af04e21bec8da9180802b033400a919f81be0a1c352519b855e02cc1408240a32f06a48f88276a32b0c1c02990cf016a051c15091938b4219ca8c3d1b500f546161f990c89b27364c85c848520b9457e096915f025d460606f926d242a460424284731e6642bc796518181be49b403b803d1e4d45ee06f82af050642ca8bcc6410c760dc222cc1fd00ca0abc049845905063c04081926d00721a5434b915d237a19fc35c823f231e09dc2e7812d025e19541bb915fa3a6141c8a0c68b0e19116606f81fd055e42cc1388f010df646d49364015819a005422c9140a28b0a1406d845ea283059c8a080e701b636d476390ab1d823adc0fe82af04ba46b474d8271008e1bec374821f0bc63b228a0c1fd22f245ec6da51118de21e1222cc01502ce033415791111bea03a4024808b08c2451406180e71fa642ac2478fcd1faa3f3c1f285f508b2463a888c01500fe444471580eb02ce45fa888c0eb212f025c575c06901a51bc682f85f520a9010e78d816d1ebd005603f801501b6010c7488db501b6470c75b4043802a039c05f80d5019a010c6fa8fd3222207f4157809305061e1413886fb1f8a45c40328aeb031a061c77b8f47020601140a886850a7a15141f186f11f9d2bae0248aeb01151aa614080b2808701fc06680430d52039c7278d59228242e2354cd5903fa019470082830f0a1aa46e387671c551aa61578e01050609c437d9171017e024c08180451c561a141f186a9030a375c0a8853d08924a0472346a9879e475a021c07f01ce0354021825d2282417402480b509924412021d1c304c5005606681fd212e00548bd8e90802b07f403282af012645e46da82850f0a09c437d920522e246e4354823f062a457c8aa8dd703a6041c0a886b30a7a112c723928107c60fcc00a80431c7d457e6da928f22be371a8bcd17904ba07f475b917b850a117a8bcc1fd22db46b422f515f807e028a84bc0cd212e45146fa515789e2185a8a2d0eb22233eec12e8fc4a1d707f4157828304811ab604983bf21d61ab284bc0cd212e44428a0c05301d60a84059511181d61a9414082831c02014c0595097a1d6425a882cd930ce542968539153214943ae14091c6a12f0334352c1fd08bf0abc12041ff86e60efc1da40cd819a3ef4071807f08be38340ff8ea3050a06ec01b80a30d4a401c8da909700ee3c140b786c11ea107fe0ff9006a01f46d403b4699839606e401c869883ff038c15783a1212e3c1402886c11ea205bc0ff90eb0502038c34f8759016602ec07784ab202a121427641ff82de072c80781ff0d2a43ae866921483ff041c8b391bd0f1609cc13886570a7e0ddc0ff83210d22188a873c3f30869433e0288147027e02cc05d802d01de43ac11d50cd89124062859c1fb007609c49148076a12f038c1578175007201dc34e8709050e0afa22fc0cd08bd41d602081fb0e03028c8f5827088bf3ef40719007055e09743808fdc819b01fc0668ea301b60a1483a8fdd212e3c140de803f01461a948da845f220a383284bd0071d4641d47ee80db050a0abc1e786c1031609747a88e0d006e07d407c9015212e0c540b98d82a12f40641da8373090e09cc914807aa0eb036c14286c3855e1b0a81bc73b07890fde1fc83f70c71403e8bd90a5240a4344138869b000a01da6c1c077229e4292066c0cd1c1a403c6c1476783161d9a6c1cfdd00a603ac6c19140a05f1c5c386500f81be3666157870185061b0e0fd8241a34609c2066cd8304823c140669006887f1ba437d40cd855e063c12e8fdd20320a0c0fd804504e21bec8c886e90e06087c15f85e301ce403c855901480ff033421f807f1f3e407481b81fd056e1a361ba8349862a0d221a0c1bd0de501fe03f843f0d860d0481390231d563efc1e08f9d037607543468e1b006e05ec34c468d9d563efc1e08f9d03761a3415886eb81b6010414790cc8d87033421f83411f3a01fc75586eb062a1c0470d86c320451af635e815e8d8700dc06d86c3228e1a7403d848920611b0e1588315047e07e47f18d990d8600dc06d91051eeb1a5c8ce8293014536660de86c38d863c32380d0b301b60ac40fc828f047e457438082bd077e4302375d027048a3d5418a81d50dd6386c06d82b124e91d1e8d080a28dd70ac412e90751fc51b0e0849096868310fc0fe82b100fe033418a83411d0e0a14138845b8df646e4853434183fa0ac41a0827704e20dd41428ebe80ff10fc066831500fe1b0a0aec16f214901fe0ae843f019a0c5403f8f9d204e386c22d8fbf0782) (ReplayFast.packedGroup 6 0x3a8c24384ed01ae00dc03b8697233a0a340514767806e01da276c1bb037a3ef478280f707a207d40c59006890f01fc70682751d46035c8008f93201636347c9900100fe383413a8ea301ae00dc00a807720160dd415b80d70d2a1a7c8de875904e6028480c84870c2a4052243c48709d91ab61df83d721b60c548aa926884eb005403f8e0d1f2640043b38fbd04ea1ab401d91e91fb91ab606e81cb0d5a01da758d1a703510a2e14590b29b1b363434a8077000600143d24d8d86ea0adc36391bd1b1a003c13b427581ba03b40dc91e91e0a3f7402881fb007602cc03b82810d2a42cc8de82b704ea402c1b982c5077136361ba81d503511d9e80380151f26400403f876720160f4470691e91fba00ec04b853f1ea2074c08386a501c24054866878f00fa404434a854522ce05423b3ce0d23d23f7401d80ed056e0dd491d86fb236a433403e407f80fe401a21fc1fb04e210fc10f468983ce1b8c3444747858e471a380c141028e043418546998a221c7203fc25f002b01fc00a903289c704240b24449862a429a00ac07f002a408a151c3f70869090692a8013089d058e1f8873e819b1744306401580fe3e9406684e3002901fe03f82a302c6400c7cf901d1d6202442248fc1039603643808e210d3200dc1208f130d821d9c7ad42418d320902380ceb120060ad47cf8fc103760364302825d1fd518161449074889340747cf8eb12386388406b803708923c4c3608f5b03a605cc81d444982f209060de8103006e035c0fe8091056a019403b86950d2e45748de867f0d72429c8c7827104ee19542e7828906ee457a0b1c2a300fe03340b1844901c63e740fe82b11d0e0a1412044498892467c755860502ea05bc78686c11ea9181601b81bb01c63dd403b444b85b60de2224c0e308923aac70d81bb04ba112c0208fe288970ac412e8fe3051e1d1a224c605089205c422587008ecb168429a47019b6a375c01f86c11b8d18160fe82b10896038c6da8285037647e4138444b83fa038c12e916c889307f407182b1089236d487592188893038c0dd82850e01058e06682a302c63e7474381fd2289058e151807f002a3aac7df91c31c36058c0b98f550d8205e47864163a386386c01b83cf01b6361403b86970d3a467435c876508923d5419781850d8204740b18f0d005a006c07f8115022606f409680a305e60a0414783711fc6198432c823b206218e42ed85e9205212043024449806e0f3c35240cd9f26033480042a380fe48ac15190031f3e4074710844b1f821a64224904101de1a6406e81cb0122025c6c6903b1eb640f603580d2a07702443b3c1070ecd363607782b503fa019401a803d2076131c05b828104e21e1437d9191236a47fc8579215088240f23b3c2b503fa019403b869522ce457439e867f02a24a148c7469982ea05bc78986c11eb5112606e81cb0ece3d6c3608f1300721a641df84488ecf041c0488767007a40ec6c68695242a121c8224d8d856a01948b3873d02a2136429e91db20791d9e15a81fd00ca01dc34a91670e7a19fc0a884d907c64a0a225d01d1b1a14fc3b38f5b1e2605ac01c844a8d53054486886888897112c1e782b50d523cd6867807c8d533cd402a86a89e6b03ac05a84c70d5311fc81d444b879e4104224c0e1056a433c03b42a3a45601fc15190011b0a3e7470d82b10122037c3548f0d0d823d540e981070ece3efc0b78789062a3cd481684491fc640c418380510d823d5406f82b100ca460434a86970d3a459c39e87410e12054422581f70026001490e80ef016e08ec25584c70bb640a42408410889714f48ae806524aa112c8159281215e0f8c814803d0cfd11260b7806503f2484c01d86950d2e1a0c8b3915d07c6054492a853d08924a048154f358d823d540b78f9d03a60eec1df90e48f17121490a46a981be3e743548fbf039606e40ba926d0d5b47c434d46a980723e7406f83cf0a7e3d540b586a59b060c541dd45f386e60ee229fc3cf01d6490a22cc0ef099202d2151c2a301de1162271c2870d490a8e22c80eb246648ac03f86a9054637b47db84e31dd21b047a0816f22c63ee2271c1fd055e05d49368695237a47b2151c45901d61aa406a9233055e01fc35681cb1e6a059c15186c109c603548bd44e383960abc7b981070f120c7c18c908d00ca024c24492150d2a459c8ae873d0f16463c2a185450a7e17cc3bf84e28547059c0e580d5055e0a8c8bdd0e5090a0efc90a90cfa3761a5279ac17b1e6a45ec35282810d8201448678f4d0f120c5491250cf860e433a8bfc03108653cd6151817b1e6a458e06a82af090e485434a91630d391aa600a8f8288b345fc91981fd24561aa407184591bda47bc7748051233511668bf86a902ce48cc356920300a2014c22c518189124852151c2a31e651aa60b39233245600546f68f8322f6062c7c5918100a61aa28bfd233245601fc8bf91a31af637b48f78ee90d823d040b7917b232a3e2a8f7c1fd055e05d4936917b0d2a3e2c8de805323dd468e8bf923300fe1ab48d1801b00a2014c8e2845902ea05bc76a520383fa480a22cd17b08b206e47804f3585463cd28d1c6a9234545fe03f801522fe3e0a8f9d1f302a11ade0a891670d6d48e62fa8784a46703347c9522b81d2425a914c09701a54846016823a8d4b038c3525111a2220a0427880b68d5b)) (q (ReplayFast.packedGroup 6 0x40c0e98eb11b050c5e01c83cd088e1a947aa4163833e408c0cf8275075600547ce902708823aac01b80770d2e1ae48ce81d500ca024415c86950e7a45749178f5504b23f8c0fc844924aa0c5418b831d02c63c340c092888883409c2208f9c889307e4909914d047d111e07691e9034a3f8c7df81f90076484c0dc86971e1a1b9c0288181021202cc09f828105e60872220c0ed012e0ae40ea922f207a3d52209c2e106150eae0cf80151c360a2e12f9022833f09d400a8449033e0a2c7d283cd04b23e2c15a90cf24250a2e14581cb056a07f420983ab1d2200dc03b869522ba46f48538277062a0dcc1de43ab88260eac15a83d1088d104e1d5828b0882104a283d1e91ff511060e582b524261a548dd83d11f890eae15a83cd23761a54909850724290a2e14581fd056a110413883ab051a3ada223d1bb0d2a472a1d5c3cd04b20ad4867921300ee00dc74d428b888e0ad41d5869503fa46f413882810e7e3f143a0828b1e351d06076910a8e7f0eac34a915d214e0c5415a81fd237a09dc1b990008a0f09642448ffc888f0ad41e890cf0757484c1d58413a3d23fc21d5d21301da025c90a80d300de0964110cff908ea3ff20cfc44904ea00540cf8faf0442104c22383ab0d29111e3b38e86882711240cf801504ea088474382b503fa110413882891f1609647d242219f5e08841d58695242647a47c543ab856a07f48ae91bd214e0eac13b42219f5e111c7c18fa5056a07f411084130d2a1a6c8ae91bd0dc6429c91182768827484c12c8f8a844303b415a81fd23d23e2c859921305021a5c05c80b30dce1d04255805100aa3ba47d982211f710f4e1e98672844300ec2f18481044204a420944479f4a03b47d782b5245e06947a0419f889209d400a819f01da03dc2238ebf1f9606ec15a86051fee096482544479b1a0ad40fe8375088209da222c05702120c1c203c181027d0fc67518eb6868339e41a08ed4834b0f5c921419f889209d415a81fd0126019400a84450292111c0ea8d8d0e8e3afc01b80770d2a1a5c8ae91bd233a1ae4853918f04ee0c5432a8377033e06948aa80a50cfe3c8c2e7812f0a0e101c39f83f10bea41da3a3c1d51b1a0ad40fe809300ca1d1c8e68f23020600e403b86950d2e45748de867f0d72429c8c782770b9e19541bb819f025e141c31186910645111e00a82750892111415a81fd01260194223844104ee0dd41bb8ebf006e01dc34a86970d36457439e919d0d721b8c853918f062a19540b18f2322aa3f2c0dd81e682c71b1c0b14441856a024c03286fb232246d48dc91ff00ee48548c7803d006e11842208ec1230a3b0a223c01504ea1124223844485170ad40fe809300ca040c01c81b900ee465c34a869706ee457433f86b9214e463c2e786550516457a223c0972079058e08181bd0cfe06ac052812f0b9e111c286840702c53d360fe872b062a3adc8aa8ea386823c6a222c2b503fa11147b3837504ee1bec8da921300ee3d3401b9044888b0ad475191510636412c08384450d5f09647fb4445856a454418d81fd0126019401d92130d2a459c39e867f02a20f8c29e84450d5d41168f48e788e8f0a0414e90b31fed112613a80150892404415a81fd0e8e03cc07680f71b6a37d40dd81cb208a41466eb8e2b0d8240646e383730206465a822c1cb056a07f4083919706e60ee41e68e2aa087429418a8e2b20030f341da4747856a07f43a390012083375c7159033879a1b0480c8dc706e609dc37e9161211e490c6fa50019c560ad48008db5202a37d4814c1bb0c0a09647005015879a1b248eb928ea0030f3408381d3056a07f4800919706e647941da5001879a40046fa809703a60ad40fe809300ca121c0dc91e90502371c700827100a2464405a91ff2402393c2638e3f008e10fc2f08e50a003074c80a80971ab248040698e4f002e42e414f80b28e8f1d1c80082b504be40cc814503b8ba217aa819c1bb1f8940061e8825f21824002814c60504b63fc2800c3d1056a407430286c9200140760de81f503123c6a80cc3cd065e0ed23a3c7471f25405615a81fd012601948c586b3237248148d646c987a20ad40fe81d3020e465c1b983b5062a4292224c275056a005422480f301da03dc6f68e371bea36d46c6837503761b240f34449802a1124808cf051bd91e4603287910d8a451c853500387ae3e92782c25f1f49112613a81fd002a3c142248fdd200638dc14690d4a0070ad4302825b04be3fc2800c25b1e993f7604f82b503fa06ec9168df51f96012c1ba82770df645c437485a51e8e48f40bf825b027e3eec179804105120872224c2b503fa05f42248e3706ea0d0490482771b8e375c37d8fdd22a9112615a860522860ad40fe83750f4a09dc07f86fb23724004224904282fb027c15a81fd037a3dd471b928f06ea09dc37d86fd22e21cb42d286ad1bae05f40fa4f759eea0ad40fe837504ee1bec37e91b90e5a400486083d70d5a3c6a800c25f1fd749a48534fdda37211227e0d04b03fa1e940818f1a9e0b005413a82b503fa3c1484b8f9384be3ada7bac25f20953d6e15a825f1fe2417c82885e3008e10fa789c2c5238d3c1671b8db506ea025c13b86fb22e2169481e8dd69d4707540e98f669b1b07540e58fca89db45c42d24487a38e02cc6fa80510372371a13ac0151f26400403f8e0d04ea) (q (ReplayFast.packedGroup 6 0x41b21f4cf4d24d21caa1a4c25f0096096c28687010c7e0582021c01500fa0c7c715801500fa0c7c7d2801500fa01fc18f816701ee010c285834187a207d2021cf132182010a18fc3d701ee09d60b381f480ff01f403f8e0d04ea05ec7de431d87fe0ff431c427584ea401a18cc74d089909d600a807d00fe383407b81a502e63d4210ec093056e0dd48ac4163a32209da0b0c0f30096022c12f825b0a1a1c0405a90b9083e02f62cf84cc80fb005413a8163018202f46c281611c36037407080d71f7e40b4755821d00fa3f8c12c902280fb3c3401c809703f21e3c815903108ea17d403e819fa29a49520b0c015051602f60b180bf0182035413a801502c2037407080d7017a35ec7c18fb71d0e067c774821da39a0a7c85c419f812e00e40cf83d10f1e46ec7da869500fa11d47dc419f9f5e05f47a081a51f4905f618d8101214e454c0a740bd82c6058406b80dd0182035413a8015017a3a440be819f1d7e3adc1e891d6833f07f41ba82770df645c48dc85a508b639e20bece6d02fa3afc1e8803923761a5403e84891d9105f60fe837504ee1bec8b885a5068206941f840bd82c6058407080dd0182035413a8015017a05f410e8fd31f8a09647dd803b033d08761e891cd23ae46ec14f829d1fe21a5401d8d9300f905f605e816302c2038406e827503fa030406a801502fa3f2c1ba82770df645c437485a51e8e04247e2818100a247a4059813f1f760a04179803b043905f60fe91cd05020a7c13886fb22e246e4853831522aa05f41109269209508861eb818b22f242e20bed0730b4a3dca05ec16302c209d400a80bd01c20374060817d1dee3f4c7e28039033f0f347ea8f35012e11d43c78fce82fb038405f80c101aa05f403883d1012e03540fa903d032d05f61e891bb0d2a025c12c817d020600e403e819f0f1e08843c783d103ea0f440fe8359076a0dcc13b86870df646e48c7843d091242120cfc4610a7e0f440fe85071ee6429418a83b506e609dc34386fb07c611cc8b8908302a214f4863417d9e663c043c7803b1e5a11cc03e40bd82c6058406e827503fa02f4060806502fa3f2c77b8375020600e413b86fb236a46e434283e300fa463c230843d21923f3a0bec16302c202f40608275002a05f478d81030072412c0fe806506ea09dc37d91b523721a1403e918f07c6118421e90c920a905f606a81a502f906260fe8375069248320bec0d5018203840be80bd0312040c01c819f1ece1abc0fe80bd017e019483b8319003e0154833848100fa1a548b3867f02a20f9486243198182035405980b50502131c21f85e320cd067e0fe806506ea09dc37d91b522e246e4342807d0b4a463c1f18461087a43247b641899e46067c76a417d83fa41cc1ba82770df645c42d28f73034a41720b0c0152022058c06a8275002a058418e817d031236d406c8df51c561b0480a8dd68313097c2e680d507a206240fa421f8a2214ca0bec31d02fa38ac028811b01aa0f343608dd723ae37d40728e4f020e0f3412c8e0103fa02f405f80c101aa01948f290a5063e0c6410f91a5232d087e24380b50502131c1388e3f0df6011c374868507d2087a286c29f238d0c760fe80c101aa0c74286928f1b6a03646fa86c92081143612f850d0b99173e06c8eb68b9b3adc06c8fc48a1b097c1e890c107a2035475b901d0d923d7a18ec0bd017e03040be8dc7063a0eac71580d5018202fc05e831d1bea040c0fe919706e60f348198dd70f220c541da431d9c5647a47008045020614fc18e8dd689db150c0a8431d83fa01948529043063e0c641b982770d9a1bec8b891b90d0a05448c785cf0a1a150c3bf876b0afd0c5e7e280e520b905f606a825f0092471c05a859f053e44120b0c16304ea00540be8317063a173427681611b6a03646fa41618096097c0b045cd863a0c5c0be827502c600542e68df501ca185472745cd80a2097c825816183fa03041ba87a504ee03fc37d91b901820354853918f062a499c0bf8fc50116058407286f108ae42b482e431d82fa005413a81630182035418e445ba14e0c548aa4459862a116a18ec11b06390c5e0be811b04ea058c06080d5002a0c747ee83171f2636d218bc01504ea058c06a80c102fa046c18e84591c56030406a811b063a121c1408051016a47a408d831d1fba0c5c084817f02823d6c20f808a88b30354243829f00a2097c6ac8df501ca393c22c8672863b3dd418e8e2a89db3afc06c8fca82fb09d400a816301aa03040be84ed1f81142e82581fd07e113b613a81fd002a058c06a80c102fa097c223ce370de6371a18ec1a504be07f471b8dd706ea169488c827682fb0c748e0831d1c5605f418b90c1077e3c4c7a68ebe862f07f418b8eb7238e0a0413886fb209613b47af431d863a097c1d5cdc7037237d218ec1a504be0c5e71b8dd7033f0c6c852416384ea00540cf83ab02c6408c7ce83171e1a0c74755803700ee1a5c8ce8447014b028c30980a4888f0f340dd8fbf01ee475a18ecf0d0d823d5408381d301220194076825900a23f8c0fc803b2426360c34a8697063e0c648b3867f0dce0544285821f81660a0410e821f05f217348a04317879a3e7418b8eab037a111c18e8f54888f0f34220c32f07750c5e01c80770d2a1b1c7ce83cd062e0c747aa853f20323efc1b9908e863b00e403b86950d8e) (ReplayFast.packedGroup 6 0x36322e7c7250d5e1674499898f0c22183c431894b0b9e428c38e49338d5e108c29989158c6617aa379c3fb21911b1e2e3924f07c11abe49986c70d5e3a8a363c59d122a2572357c6af126619c4363862f0a6625c2363c6a521e6266a357c6c702361a944cd863b1d56218c357895d0a6219cc2e78397073a1c8c47786f311291abe75588630d5e24ca755c9331d5625c42138eb09d57252c309860f10c6263c21cc22f0d0910be217801f08711abe3578eaa9d6318444c746c792661b1c4b8c97112b93aae48a8ea38d4a266c74dc63b0ce502de07780b69d2301542618e7987ea10c24c1c2150d0925c6352899b21e619642b189708d5f024404785cf073a1aba48ac6a513361a342cf85970ed6252c4c1882b0eba102428285630a5625c409481250cb2225488f87ea8d8f16747278983134214d428886c712e21db42d387b11342193c31786a5133615ac3f590990cce23041b68915074e19e2727c5990a2614d271fc4a500fd38de171838e8b0f169c2c34e1b8a2614e2706c3a506f9380611b83109beb19741a24dd785a20f7a6e3c5110a6d1b9e211853a8d4b1b9c3528d8d0dce1edc0468db5a496364e07b80d29b1b13e42e346a58dce1a34415876f0eda1b6c3d886a51342191427c85c50b4619d26c2c2d9074e0c8a352c091011e1a92373c9330dce15bc2b4895d12e2360e2ce8d7b8a2214d26acc3990ce51e96170830e8f23109c2f746e98bb200ca373c11b0122023c37386e88e7f1c8c379d0ed23b91b9e37989830236024404a86d70da643b487b85850c421cfc37347478cba05641a2473f8da646bc04880930de6260c04a90f70b0a18841bf88ef0a16257431f868d072a19ca396c27b21b11bce37985130a3225742b289708de7165c08d86f30b22163c396898f0c7a19cc03e83970e7d1cb6307872c8de726842d186450de61eb433a473f90c6184c396c4a512951bce36a86f28e5719740ac855c8e53174421185ea8de7024404786e88d8f024404a85010a261b1a378c08909351ba60e3882a8dcf0be444a46cd8baa174c01945cf8122024c1cb839d0b9d1b261cb86728d8f16144c146c1a3ce0f12359c4f30b7d1abe392889510561b64356c129038d1a960ee81c48d1b024404a85970b3a260c285895c8d0f46bc36946858ba217b2302c27b0711173e47788950b9b0b6c1bf453f858a0f62286c4ff01a5142e28285848a0f01943a59189228e462c00592548903025c07580d288b319c426644478b36164a1fec05501690fc622783e9a48a01ea1d8c0f901a50eae15983c107610d0615983c10d661cbc1d8431788e611fc81c429d9f5e3c8c0de8ebe8517012405a4275804206ca110c1110361078e2c586ce834b0604943418986b205920b0c1d90636053a03fc5190b2e16cc2c7407d821606c2039c3f30aa6431a021d1830d89005600a807d00860a2c70d807302f63efa039d02301ee01cc0d28f5480e70a2c0b98e1a808701f400a807f02c2035402180dd01c201cc06b81891fa63a447e281e300a20ad412c8fd51f7602cc05a8281098e10fc2f18fcc83c705e477b418983c606240b382211d6e4734028829f053a1c0431f90b8844306240bc8f1a83130624743822102f23ba20c4c2b503fa062411081731cf21b048aa868d1d7d088615a81fd239a0a0414f827108b208820c4c507031205e47364189856a14fc0c483e883c73b1c82e81e302e63dca0f1cfb7056a14fc0c4907280870054808804302c201fc03e801504ea0c5c0f18e2b02c2035403f807d02ce005412d804b0116123c1a085cf09010d0603e816702c20354025808b091e444403f41e3856a07f40b3825f1bea078c0b88dd70d82042471b837504ee1bf439690db063f0c549434317856a07f41d5825f07f909d60218161002a0c5c13a825f01ca393a13ac25f1be9058603e816104ea0c7c0bd8f82863f09d40b0807d063e0d0400a807d00fe058413a817b056a07f47e5837504ee3f1437d91b51faa09642448fbb007601ea1a4c5d925150d061a086c102f63f121a0c17b02e63d1a18fc17902f63bda13ac07d02ce005413a9003090d09d600a807d00fe0c7c07b8167068203dc13a82b503fa0f5c1a4904a863f03dc0b38341063e03dc0b3904b03ea07f422383f08a0f05e40b98ed4890f03dc0fa444783fa0ad41ba82770dfa1cb40ea83bf07620c54929926687d305e4791416180fe0ad40fe807d002a010c1f48ded1bea0eac7158ded02c238dc36081711bad05860b082b5088e375c283806b01f648a20b0ce2b1c9e0ad40b080ed0a0d058615a81610396121c283d0291b69121e15a81fd00ca487a0b0c05100ae36d40b08e00888f07f415a837504ee1bf4396810706361e940ef90da875737d40e58dc7075605a4828844687d301fc00a8f0504b60ad412f845b012e0fa2240ce911f763f547e782892471116e0798aea87fb3c6c0bb8fc487d33adc7e28ff102c306ec3024043802a03dc03f82b503fa01f40b3804302c237b40fa83d11c6e0d261ba87290d59058603f82b500fa059c00a825b21a60d246bd8f8b1f7205847438041051210fc3c285e30bea3ecc2468fb48693005403e816700fe434c12f825b01ee0d241f4834107f90fa615a81fd06ea0fa413b83bf0df643048dc8fea87fb0ad475f8ff720ee0104144843f0f0a178c2fa9067091a))))) (q (q (q (ReplayFast.packedGroup 6 0xc9474581bb037a3bba745c325012e026c73081b91d153a3604e809b0c223a323dac09d013216643da48879e6a3d541e78ed2903b207444387c502521f72443c1250246221a40ec7bd1006049c40e4f559d96395c0dd8ecc9e6b3b3c1ba8eca92f3195c880428791ea0a1c41881a31312165c47a82871062068c4c488c9013a025c04c8f730b2625e428989651e6a159c3f881f1077a269c1d688b49e6b009c00c814506c20502455c7150ec10a1e1438830901b025c04d82a88f6b144c2c94595812e026c1554287850e165404b80270032026c04c836906be1fc409f889b0246396476c82891db9165604b80270032026c04c836904b20d7c3f8813f1136048c72c8edf050a3b72143c869012e026c40688690736025c04d8259055104762ca811d050e0ef43da480d858a0a9a3dac027250e05944068f4d1062025c04c87b51f42455479a480d86da22ac4184595850e04744068027250e05941da8f550b2a22ac1b788308b2b3d3441882df013a1654393837b034601fc4c4459581321ecc2ca89891ecf068c7d04825873a20922cac09d013214642ca89a70b46446a7aac027250e059440488c91e9a22ae0c28181121d0a1e08e880d004e4a1c0b2828711563cb61b78f4c915723241d1891a850f20340138165250e047414388c9075a269a14ec39b1e590a1e1b68f4c823b009c14e811d07424a1c14382d10ce249ac0c283dc864b025c04d80991cfe3de40df8edc850f203408e8325119a0e94455411d853a0a1c08e8f548d230c8c34886629eab027404d8f550ffa3d7e066861110513d563388f2d812e026c7414f239ece20fa746c0cd1291047614e8287077a0472741c2c5055104760139287023a19c40c0915507b50476013890f023a1ed604b80991e590a1e14e880d050e1ed4455482584560aaa3dac671012e026c7b3883f05520aac15d821507861cd438791d3045621c2143c29d0ce220340a4809701360b7c32587b510220c8c38c871b0e421cdc84883c305760a1c15487fc8f6b0ed4406802702ca0274412807f0f69243e04b8099115f22d47af47b59e461ed2412c64b05be05247ba429d804e05947b9880d1eda0a7441287b5077a009c0b28f7311724a1c7c58097115e07c445acf551de606f474648af812e02647718e83037e07c47bf47b5901a209445c864b05be052404b83b5121e0e8c43a83231eaa0dec3908718853b009c0b28f6d1af6203404b8099115e0ed414e88091156068c46683a51dc63a0c0df8f7f023a3e8214ec027250e059c14e832587460eb448f429d829222d40d1864b05be027404b808d0136026414e837b1dc63e6474187230e4a00fc0df871b0eda21d47bf8325120e1ed486082b50a0a15bc6f48581123e035c03c84df0b5644fa45ac64b05be027404d881d102214141d183230e321e342e4860c915f009c0b28f6d1af62034943814903e217042d183bd115e22d432582df106a0eb489a8969a1e21eba45ac0970132068c45a8969075a3d7e7af8f7e916b068c282856f0b021dbc39391cf1b1a24f2457c8b50ade363445746918d221e827bac1a306f643c43914d598c8235627b6c3bd004e046c0b28f73101a05247ba8f6d11723c8c1cc888f1eb63e2e1d6898c9edb20347c58f6d10113d9e04e809b0c223d9a7c5cf75004e4a1c0c0880d02923e2c7b6c1a3004e4a1c0c0915502fe059c04c8f6d1bce12247d44f8b82363e2c408839910063d6c1d688349f17025c04d83a31eb6408475a8803073a0a343fe4f759eea19ca791d155004e4a1c0c088b91e4620927bac0270032190431f81449e473c8c4874f73813a02649394f6d813a025c04d80991efa3e947408f971bce12d406c828d0f0f00dc03c91fb0f0d3d9e06688bc9eb7192c16f82f9205e0c8a43ac64b05be0e8c88b480d901a0ef443a4f51873620aa7a3c67107c121d643a8f471bae009c943887503e23d1a43ac8751ea223d243acf6710ea229c16c8027250e052404b80990c960da41da88d11e260c8c38c871b0e1e1cdc17c83c503723d6a7b3c02706c64a1a7afcee31eb706fc7414f55837206ec7334f1391a23c4c4534f51804e0dbc9434f4d8cb2199a7a3c8d1114e0ed479188d1114e0ed404b809922aa23ec1d38f2d9f423ad40de8f149e47025c7968f231e6b3ad40dd8fc29e5b02647d08f2387463c4e1d388fa9e0b453c0a742118e1e0a5417e420f841e084431c467f80ca07e433f4f01820e263a77bc09509be1cf276ac13706253b1e1c381b09d87193433b4ec1852e080c13f437786ee1e3275fceb9007e3c7a026c04d01151ea63d487969b6b01ac6da4eb7a462034c04c838e9d6312bc2568e689d5705cc72b4ea3a3c216026dac06f0ac1268607c80eb1cdd06a60e981070351266e3418696931f018c8b74971820206f40e981a9240e05424aec05b0065252e164839b015e0aa2499c2af057a45d413748ef870e0ed2460d0ed0e6d22561b3830c8d8f07c42ce86c68ef31dd43bc482b858a0f823f5c36b0cd51ede115830a8d5f167433946a58b3a14ca346c65b0ccd051e28c85908287051c00d81428b9f173c36c808f105602440e281dd0eda1abc3468d8c8b9f173c4ae872510561a944cd89a10122023c3db876f0db6071c08d8129024a22543f58367202e199c477865b239e23023dbc6af0f6e023434688639b6a) (ReplayFast.packedGroup 6 0x1ac6ea81cd00da382c0dd81e70dc21b7c8b8915b0b4a06a42f98e3490af01b47fc4023804601a48148db6804701bc034902d1c9a118470790b70c2a01a42dd8df901b201ac6ed81710a8a00847118def0046387414288570b6606cc8548e108047008c13f83830c1638426f7c0690b7637e406c806b1bb605c42a2839700fa37bc70881bb215216cc40f5031851e45f2816c06f00d240ae72684651c8940a606880170169408e03780691aae11946aa4e5180de01a48114e1180da01ac03484711bb638446fc8e511bde151415881cd012a13747805027860e008400b902586d204fa811ce2308e2387a80ec171039a07aa729c64b235244226fdc285051e37ea721c2891c25383e01280170c7e18f421a435788c201bc0348e2f1c9611ac2328e531c860d5c1b6c025002e1314298843086af01a41b68db500da383c06885c103161f7c2ba897506ae07d280cc3050ce540563879108a023121424490889e5f12147975007898e02d27eed00700d201bc7ee8dc4a00f11cc0348dcb88e2372a801c68b0f2d40060b885450fbd37262358dc89ffb119c7204ffb8c6618b42af4ff980d209927fbc2b9245d3fae2398fea9fe31c3c17e4feb80de3f762448f309fab16846bd4fd380de3e06244847320b53a3e23490529d0b3a147c081bd1d1d3a160df81b91d093f3e32286749f9b0e9489a4fcb87920eea6d7c70f05ed36b66d68daf037a37726d6c1bf037236b27e2cfbf1c513f0e38891dc87e3004c00283f09f83166c6ac4fb980d601a47dc4fbf88de11ec8274e3b86de19aa6fbc06f00d63766288855e86db01bc03580691bb21514725435780d601a46ec836d06ae1f7c45b81711c760f3c6fb4fb79f6e01ac0348fbd82e2374a7dccfb31f7236fc03580691f7705a46e94fb980d63ecc7dbc0691be13ece7d9816f02ea3b427d9cef102d63d1271dc06b00d2376418d8e3a9f5f0e9c88d8fa987861ffe39d87b28f871ffc3e143ab839e0eaa7d3c2b12185019e03392549f4b074c0ea91169f330f94232844c9f27461c3ab4049809203a40454f8b89863e161fa84a88b17162c0db41ad8afa06b20aac1d3020e05527bfc0eb01653df628d8403880618e27bdc059093210ca7b9c1d902a93db678887249ebf3d7c7b689bb024e2b2a7b6c123025228f27afc9ed14f604945db4f2389e610ca441c06b00d207c40c947c38f721f6c09487c28fff220c3ff81271031220e092812311053c463b685809e1743ec0e24e8b81423a2a781c3930ce53b7e2888edd8cba18e275dc65d0ab93ae637b80cc9cf317b42f5805b1cf13a3632e85589d17072487e852a9d03006c92f4871874e0f12421c287012e026c162822b054d067e0cf807a8923409475c828520690a1e143887110850a1e143849111c3199c435c09d013618b430644919e46124414388691062200c04e8097013602644a880a1019a2384435898891c326544a88097005600643da8965086e0ef44d3840f075a3aea435c1a31d012176434809d0136033442cc6111329215644d812910611f063e087fc9007167c74544918922200c2ce86131d163a32425c1f107c120fe27785c690071244401871d1073027404d80cd012e00ac00c8edc900712442cf871c8f83027404d8f5e8e3b184c746450f813a026c0664491850e124442a87fd012e009c00c809907ae143c1cc88391e06051409481f11de23b840dd8e648a1f167c76f4491907e0a1c08e850f0f6a217404e809701321f043fe81a31d023e9479d814d10b21444352857502e6212c6f3871d092221442578fa68a1f1ff43da885d0346200c435876f02ce1ed442e83bf012e02640f881990b8202242d1884b0b0215a42878e811efa3cec06c81cd23e607aa435c7b510ba068c39391cf10d5200e2d083d79cea2142143c11d06d60a1c1eb88e1053a200c41f4f039e061f02401c3690f82200c781c57310a9200e3da885d06be20e41b487c101321ff4401812303463b2c0a68d8310b13b7e04e80970056006473a867310a218fc31e8edd89a61344752c4ef086939d604e809b0c1e033443048e787362032470c3d7053a210a45cc22f054d221e16c812305f1200e013801906d20d7c09f43d786d60a1c1eb880290e3027404d8611019a23b2401c02700320da41af87c9027e15cc4708d830ada239a1ebc35f06d204740138019027e39d41eb83cf07aa200c43888871dbe2074357c63f0d5d221e0138019027e025c0d183751e06399c1428f1090e30f541e783d7004e006409f809b0132221c43887c7024635ac76e81a3117239ee2cb8672910f009c00c813f012e026c04c8e7b03463a947818e61051e221a781c81d0f6a1f94091888e910f221c7858ef90636093c7814e7b9cfe3ce47ca8f9906360a3c7c6824f1f09200e404809d013620d41d680cd10060a0404b8019013600a411d882904323a5c7ef4e75813a026c7af802706d200641af813f0502047404e8097013600a404c83251ee63b7c7b68e751cf605a43e280cd04761fa410c8e7c9ee70da41af8027003204fc19280971ee53dd677581bb1cb93dce1ba83bd11693db61428289037e3dec12c8f769dbf025c04c8e59050a0a2476f82591db13c1e1d6909c9d4b025c04d8ea5037a3c1a757c28905063aba79ac7990e1e474a74bce97050a3f9a745c09d012e13cc26843258136)) (q (ReplayFast.packedGroup 6 0x1ac3ef85bb0ac105860b68545023601bc035806903261f7c2b085b302c20f5413a80691b5a1ee20b0c471205902a606881f480bf008c02f816d007201ac03484731ba5017e1ab8069007217cc011806900d63f4c6e9810100da381c6a9803900be12ac25e84c51c5613741f581910d7e05840548e2503a6379c797867283231d3c24f40a99fa601a4011806b1ba600e4080854502a1017e7e980390046046c230806b00d2009400b84311b06017c2dd81971c5e15043ef405f80d201ac7e98dd30072008c08d8191200237c201cc0a9004601ac037805f1eba05ac01c8069023636dc0cb85bb1b6a132c82c405f807202a4011806f06da37bc18b8039004602a4276816b01be046c230806f00da017c80886b90912404c84282b124da1a542dd869721151ae60128017097a42a435bce4f08611a5e0ed8ef689db01bc0358df887ab034400b9006862f00e4054802300de0f541b6806f062e1e0c037806d00d605e423f8f6b201a0404936869522ce01bc0358f6b00da40340b09065217216ec797907d1f62075c276436d80de046c2308025002e0db48088da7086210cc2de85350c6609642f643d5890a11fc83d436d80de13cc8084039815201bc01c84891fa100e601c836c82fb166c268403980de01ac0108039039a072c0e78f3f1eca1fbc01c81cd00d601bc0e88f6f1aee42da01cc0a9004605d406e803902fa0a7e80786e082fb02a4011817501ba01bc036806b0042079c0df829f1d423a1473b81b107aa0e041c18ebd02fa3aa21eac02301520a7c0df8175023601ac0378e771aca01a485b8ec5032636d4265429f837205d40378069023603440358021002e02d426384bf053e0f540d9807f08fe367c7b590b720fa064c265c5430fbd0f56037847f1f610a7e0688017016606e40ba80dd007201bc036806b00be008414d82a1072e06c47da8f891f363ec47c88f3f07ce484c080829f0d2d02a60378069004638a43ed80a8853f024c0fe8682825b19741a540a980d201bc0358dd508c2009400b816d099614942948e3d086204b42cf80a8825b01a4037806b1baa05b408d8021032637cc3ef8deb0ac216cc0d940a980d201bc6ab867300d201bc0358dd5020201b4705802107aa392c0a886bf232202a46f581b11e5e0dcc1c18e351c320ae40fe8276815301a4037806b1baa04040a886bf0d7246740128017086212ac0368e0b01a202440548db31d22131c0598e471c920a6c14f84d71c3e38440738f008153040401f8971037a02a4096837305020bcc1cf44cb80d201bc08d80211f02132c0d98dea899701a4037806b1baa05b408d8f810d6e36cc6ab80d1002e02d40598819099623744b581a30d92238a46ecfd512aa068c36488dc899701bc03484c90996388a40cc81f1faa20626f9c06900de01ac6ea816d023637cc0c981b90f711ade034806f00d6375408082751bd6074c35b8f709f0301bc0358e4f12a616cc2b047db80d201bc3ed90de9ee300fc0de812e9e5f00843f74e4b80d201bc0358dd5004207640e98e351bd61fbe1c081b08fb701a4037806b1baa008c08d8f2f1be605a4797806900de01ac6ea81930a8615a42b18e4b0fde1f6c2db90f30c5e14d2797c06900de01ac6ea85bb0a86392a792c5eb1ca318cc29c4e4d8bea0ac4071850708aa00340098fa69c4738f470ece4908f23932709ce131c8a118c72a4e1185623842709c46d1ff9384615a8e129b870c6c3c440a7851e029a41dc761060b1c5417e402388c2009400b83051076008c6e184c50b3a10c26e1c06f00d217cc714847f209d17ce23984651c4d008e18280230b4636d42308025002e167c2ce84310042005c6e1814502820d9c2f989530ade25d26e1c06f00d2370c6e2847f1e49370e23984651b8520ee18280230b460d5c41d8021002e17142ce921a9bf312247b84def891240fa6e5c0df05621cf44c78695000601da6e4c47108fa38f2182c06f00d20c146e48dcb1b8937261828fea907701bc41d84731e5d20ee03780691b923712182c023107601bc6f78f810b460c126f7c5a31bde0c1618285c09bdf01bc0348e2908e238c21abc06f06ae36de239848520ad36a6037806908e6437a6d3c47f091241fa41dc46100de19cc707902308e61e0e23f8d9e86db01bc034878306da20ec724436d88e211cc72a4023804611cc1b647f38042005c1ce813e8b4b07f4861436d9fba008c230806f06da11fc242907b20ae36942d287f292c30ad48c7436d804601bc7c0802309123f741b685bb0b6e01bc7e88da912c219cc6d38fcb20e1369e035806f1ee207340b780dd00da3fdc809496180d601bc7b8806d20260c543c48615207d17ce2b4856312c10db6230806f20b2369c23f848520fa421c1b685f30b8120ee03790108047008c037806921bd1ea63d491e28fe7171c2f9c673060b062c0108017060a04fa2d2c025002e14c42cf843086af01bc0348e2908d638b2011cfdd06ae01bc03580690b76008c7148dd31be206647db847120023d343f987ef035319148f18797213619d2011cfdd06ae16ec230806f00d601a4012801709e6008c238847d1baa37cc71e902902e210cc6d9861500d201bc6ab90b7060a16ec6f9806d1c1601ac6ea8021002e394442b9027045e06a46f581b1070604fc1c08e1906b238d4142831b107506a606c806900de) (ReplayFast.packedGroup 6 0x34163098d04a40b0b8c1865203833205641de520187ea00ca8fdc10102a11c4638882f68af71c843c6857b06f547e63288d84a3e70e941e2519f8ba2183410191e49dbb0b8476e46bd8d7a0912620d19f188147c61d28bd8a3df0d1c08a86389d23197474851ed8bda18d418551e584fe18328f0c2e505ce00ca8ebc2eb23ad463e036918ea3af0bb401951cb8cea19ec3268c77074a32e26e5c0651b95310662083ad17ed470e1dc8342a383197428e82ed0c7146ee0ac872b0ac2146c86451398cba44e28d6cc6523a62ef25efc3a5074e2f7a8cdcf5d233619da8d3c3a506f146961d18a12a347197c31c51a198720eb45f7519f874e466e1d28be6a32f30746329091194546561d2837923ea19ea086c10d021e18e279acf3523c508760fe821ca31f01ac8c3c3b90489460e526857119c9457e521856b19a945668af91590ae2159c66e518193ce15d45cc517da2fa15bc2b989caa2fb2ca42ba89cea2f715bc2ba8a38a2f345e4595857513a145e62b4856d139545d68ba85650ae627428bacb450ada273a8b7cc7f0ad232628b6c2f50a55458e52b857119dd457e68c8a410ad6334a8acca2d0ac6291a8aac45709314526943855ea28b32045f5814d1429450e01188489d6f13fc75b514189f2126289fc35f229144c62d18d76a24743f4185440f881e448a897cba708162e62894c7ff0ced3f4e1d38fd31eb93a8e32785a70a123a8c33a50078b46401a891c40d198d447e3088b5489eb13d4069511d8c1e2cea88cc60f1751445e3078b42a223107c932510b883214e2882c35323a14406278913ca1fb08941188032a1f70da48a450b38cba42ca455c8ab0a554316862870ca05f40bc17c50f18c9e14242d38ea30cf143ae2e5878ca1cb05dc17e50df9aee436e8868402a1ab0d7433348c191820be2867c31d2501433628d8638a18b43dc2c0438b87760e2a860c64d19b542de3cf877d0bf142ce1ac9138a163049c516412d82b204b2856c01d006210c2852c2350be1428e16c864b064142668aa90b0a12f008c3e8508f8c8a192c3238c32a11b0bbc1788032a11704bc8a581e6a10f448c2c050838a0218848414fa99f5219da4b8c5a712e142162d38fcea10744a429c507d85b219dc6d787aca0ef1cd41e35075a38e12524bac0a112e941ce09181df1d5d41b631f85a11e05419e241847d08e241ea82fc635071125d616c812312ea071a82ec5990a2614cc72783f500b210ca82cc5d5044e17b282ac5130b3214ca829c6450c8e343a828c05109a9412e36c911ca08b046c72750438b32144c02d80570a711a3e3478662a0830eec1c44d2f8a0a140c697503f858e492a81cc12513e540d63cc81231fe140ce27c85c48eeb1dd43cb502d8caa3b7a814c3a1225d409e64e86111639408e15d8616a027049c4d845c389e6170a808c2d301a53fe63238ff8a01f014c05d500d83e21702201c2d905ed10062008402a00f07742e1500380a602d2800c2bb05493abe1d38eae9ffb0a941548617045a3592145c28b05593fe62fd86629fd704a47eed1230a553f4e81b87b29fa319143268d4a9f9706cc86c4fb78596185a73bce770a1525ae4b585609f6b477417c82d917c539261cd8e489f63068c55c4f818b423e027d3c13324ad3e6e30d86789f230fd42994f8986a609127c0c4270a653df6011893691fb008c47e4f718c4216127b7c1dd07893dae16382ac9ebb19441d386769e5f04a477b46698cd2112a359c59f0d653c061d291e321ea112a77bd1dd2262478a76fc2d9228244222acc6330c5a1562762d10d0ced3af620285ea9d5f1c448844ea982520bf2750c129024e270274bc03305e23a4628e8638907720ec2954e8d8252049c4d74e85a21223041e34e77a1f61ab273ac5cd0cd2474a725c3a518e5392616282ac9c5f43b48844e2b858e455a711c3a5236121f6011887c9c3308bc2f84e11845e17b2409c0231025382e01189249c0f17fc3d34df9858e185a6f9d1f50ced08760ea821c9bdf03848724ddb9d5e3a5a2d8c4db0b61040e0818f70814f01040534da788e6369a0d6c1d7035936de31f8ede8b0f14242c34da981ca1e8a3cec0e30f3920e62cf88389aef0e9c88d4d6581de02d26abc6131ce9354e475897b8122024c2e64975a1de0be24b8c64f0ce925ae746915492ab18bc87943f187e2090a484c637068d238e14182c080cf0fc403348dd80ae051245bc89b132a20c44a88129081e35c2441c12913c615bc4f84819936a26c42b789be8fc3167429a47dd8fe21f742b287e08fdf03ec07b85c48f731ee486f47db973e333c0948ab88f7311cc808458b8a9616d208bc1170b151e0e0fc82b9047d0a2e074828a8d7f012c084817f02811ae628985908d2f0fcc86345f3877a0eec1c9838e8823011c23c85e3082116f600f8f7d05c204fa0d2c10906560692276c2010495132e13d82a4898b184c27440b380aa02ca24fd0d703e900e62e585fb2006198a011c039004611cc035806908e2376a1b6c5a10a710d5e376823e862f468405342758b1a06ca0c8c1cd01c6263a0b0c31511dd008e01184730071017e1b981b0804700e46d4802302da00e4238854500be046c036806b02c207740c885bd0b76220c6da890906de25d42b789530a6a18bc31b8275078a0e841a588b7074e25ea13ac7370f36478c4bd419180de))) (q (q (ReplayFast.packedGroup 6 0x57a3a9c1cb03d21b7c8ce80a5806e0292160c4610d2e1d4a039c1dd037606fc160846100e6360c34b876707ba11cc773476780e6077406c8149037606fc1ee8dba8ec715e40d943dd8b3a1d8a039c59d0c7e3c0c2ce92bd058203640a481bb07ba07742e083bf00fa1abc1e4876700e61f4c6f3420f841e09fa3e9c1bb08e63e8a3b3c07d03761d9c6f342bda42e0af23b3d2c709123d0c01b80d9053e40723b1c5c103c614d21eec1dd1bae16740ee85c1058211840df81bb01b205242ce83dd1b0614d434b81e30ea73b9c2398dba87bb077431f859d07a60f741c9807d00b2077431f859d257a0b0406c814903760f4c1ee8399077e409407f8109215e1b940b880d90dca07340f586e1236a45c40a885450ece37aa372cdcd08e63cfa2bbd05d0b251116245869685834af42ce81dd2586170402c81bb01b205241df863f0a4a3c0c03e86731ab21b9416084fb09161d4c222901d0dc246d43b192c90aee15146f5475380fa1b940dd80d9021204fc0c087530d364b2a3a9c5250ea615dc29e92b7207911161df86e5037603646e692c90d361b8c0f581cf088a3cea372c1bb02ce04fc08492c68583167406c814903760774961863f1e0601f46ac90d70ce64af402c83bf0a4a0b04964869b0dc61d4c0f581cf039a11142bb853d1f4216742e0852f00b218fc3728133033201ac271833b067e4adc1fb86e90c711b963e992c50fa213d2222c3c91e7a101e08484068583167406c814903760774961863f1e0601f486b8673077e4b341d081cf03d61b9438482c1259e0f7c6f28285051e378c6ef86ef088a37846e68f8906d20c6c4fc52cf8c7e4b3a160c2c1259f0f4c6f342c185823792966cde90792379a965cde7259300dc03c52c782f605c46e652c3a5861f82962ca210142272a961c1dd01b205249608d83037e06ec04f83bf0b3a145c2e081e31b7600dc0bd80790d361b8c80e815f1ea94b066c1859d0336064c29a8355257f04540b252bd83ba497a7abc01b1ead4aee16f837aa5733b2c0b78dbaa56f1ed42da414983ba16740a480f50b8d4ad604980911cfd17a62f48d84926707ec1418932825f04040974f57805e10ca7a9c0f30c2d04be0e68169037e00fc09781ea82ff05a4732414980d207742ce92b706d2052404c86c70726088403e92b4829316740ee92b702ce0efc95d81cb03d61b9438492b91af605fc0a4836900d20efc16892311eae3d4c15782c2a57707742ce92b7257235ec0bf816702920da479d52b98b3a07742e080692576144c2da41498b3a077495b8149256a07342e08069077e07ac37091712572054c29e852f2576026406952bba2e6164c2da52b98b3a4adc1b48069062a0b441f0839b07260a1c06952b7a156171a95ac36903294ace1fd9280a187141c227800d801a004c86152b187360b1415252af894a111a92cc15903312d0e02d925904752cfe8e98b1090a32d0c5a08851164e17fc59f4851909a2144956d01124954a9e26b84e8a05f034c27e80870931361602d823a96872d0c3328b38968719ac5a18b3706de159c4e64b438cd64a9c57790f30c5e190c32d8b430fc22c0c08d82d906de0dac4e68b1b029a40bc6c252a7a54e2d04955c3650cd54aa631a85eca54f21344288b3f0bf617fc59e8b27046642d42f684230c6a2cdc2b989cd25330d8c94c52a5a3c200cc098830c86230e5418852a38b3a4a8627c85bea53f08cc342529d81124a6e27c849aa53308cc82c90b50bda0c3c1fc8059026200ca73cc5eb23ca12f473c52978ce214d2946c39925194a561cd82d106be08ac1ec84130d460ef2949c51d0abd4a461c983b107b94a3e1a6912ca51b0d34209528b87360b2c1ee528580b648024b4c65112d2446a913c061244d3e6626c85451f314a0e07a8aeaa4ff13741f5844c80e7122c0394275822209d21e5c3cb0ce549f607784bf016a007c2545273a4e61cd235cc5990d7149ee06f807aa4f31a6c03c443f8bbe10fa93bc21504cd405680a87aca4eb44348ee52738e4246da938c129221146de16d837a83cb03740f291b700f149be2d08532a4db0da40cc526b80da01ac31a862d068d49a616d868aa4cf1664339499b933601ea932c2df07460c82302c3970c0947ee0b491faa27f0e6489f51118b424442265c3970995029e06d80a6a037165c80d5205872a481286ac65b21a922de31e88b6a2d7018c8b54fa583963e921a0c1cf0681220e0928882a3f707348fd50778526084483b5261858e08ac135525f8b3a171a92bc4b5038d494e025808a8f6f0e743db525183461602926c12923b949261ce8672a48f44dc877d0ef23b9491608d87e0a4871b0433148c1918247ca91fc08902b2065a91ec097013a134a91dc099013a164a91cc15b2192157a748d1d71d2148ce0ab8346a14b18bc3188118883b174c20e85ea885b10b4852522d8c6a18b41a2522b8492084a914c56d0aea24a2912c3b90689488e2b7856519bd487e282852aa43b168c2e0521b874a27d27efc65d02b2157a73cc5d11cf23f7a90cc3f323ad48360428268a2df144c28b81b6a19b19748664ec5874a3b148e9514ba2de15942b78c80a03716cc0a34fbb9f6637c47dd8dbe825f452c0974fdfa33e1a12753c09901360e3a6edcddb20363a9c1478fdea40302749004afd874e0e9457e520987462dd2903c3a12139) (ReplayFast.packedGroup 6 0x1d9e04d809d0c1910ee6d08767103e10ec2388483091211f43ff8d5a887736843b3881f10aa18f431f843b0a52334221dc8b70cda18ac337843b0ffe16fc2e38db90b66120404c802b1d4e24ac40a88711af2068c46b47ff8c7a189431f862909e610bc6cf8d910ffe16ec0c2855c8fff0d641b4811b0cda17046c08553032635d412f91fb1b161b141dd87090f3a365a21dc8b70c4a18a421d855f02b21ffc2868db89ba3288c5cc8123156936e645b866d1112171a6d0c767103e21546d0863d0c7e36e42b98cd1999e17ec6684db98ece207c42a863f1b4218ec32089e3144604a440c4da18c7a18fc2b78db890ab18f431f8dd108e2120c244847d1ab6215427f84f3085e367c6aa808b003e43226adc63d0c7e36846ad8da5009e439a42ac855010a13fc6ad485590aa22dc0694dd18c7618fc3208cd31746373e0948aba9b9b183c6634db98aea180451e481f8ece207c45b8ad50ff934664f8821914a1345e31d863f0c822eec5208123159d2dfe567812714fd2b5631f864110392a663078d0c936f183c56149b18c1e2eba416c359247d207e3b3863d0c7e190440f89b1105a17ec4ad8893025220a2416c63f0c82257c4168129112d26c645b92ac90ab18ec31f864110aa25923ffc62b0cde1ffa40fc767103e22de312862900d601bc2af481f82361894315866f0c52207c4d8855d0e5622dc30b82d30ffe034a45bc63b0c7e190424584fd09e2034c45b89649363207c22b80890236154c0c984810b76126c43888899b26185a438c66d0c7a18fc00c809d09a210da40fc6250c5619bc314855f02b240bc3ffcea702391d9e31d863f0c821d9c5e187dd9a3204a456a47678c821ffc2b78767173604a455b47678ffe15cc31d863f103e1d9c3ee87df0ff91d9e31e863f011213e40f7929b09321d9c06983f30032200c21b481f8cda36323ffc63d0c7e34542fd8d168ffb19b443147f989fa185a27dc4fb0fa707bc2e347c18c7e19044f489b7025228e23b3c63f0c82254c40f812911111d4e31f864116fe2a640948c5a8def0e8c84883c30ddf09b480046eb8c7e0d1c8f78db702bd111e03e84468dcb00748bf40bb80a202ea36fc1a323611b7674880328d77098c132808906e10af615e92128d4f144c17481af1f4d19fe2888fde820318fc93340b782020734845405380a602da203c5111af614cc02c840687bb144439543d39b061674183c0590a650a7e1d682df06f10a4e1a78412817b13cc05e41eda09217d480241e98bea430a0f2c5a10a7505263ff8870825f16fc07c85c08207040c73540a5814a397a081cef503763b9a052cedb03763bb2051c99510d2086444d403f8b3a18fc86b80d9029202940518073007e0794081407382f63ef201fc12f014616740ee803f0b8e01cc06c81490c7e07a4144816700b219cc1e98399072604fc016827f02f638520f4c7f90ffa493a097c0a3014a01cc06c8149077e07a409781dd01b2052401f80a302ce016431f81e507c20f7c1cc8393027e00b42f48269021a0cf41de41e5807e028c0b380590b3a18fc183813f005a36140f28f031d7219ca0f4c17b02e237420f2c1dd01b2052401f80a50146059c2ce85c10b8e016403983bf215215e42c692c7039635640f4813f0dbe03fc8ad81aa825f04bc081c17b020504be06c92630dd61a9c06386e303d1040e0b88dce8147077406c814900e600fc05283bf03da1b8436f919d053e0f7435d863f0b3a1b748da8f0300fa028c16880591ab2435c081926d135247ac0978dfd08e63fa2097c2851bf611cc7f041038b3a18fc86b8d590ce6077406c814900e600fc05283bf03da1b8436f919d053e0f7435d86dd236a3c0c03e80a305a2016408183c906d21bbc06c89a90dee0a4c0f24103833204fc016827e81473c0c168804101460a04931808f0dca04bc0818de51c42387c377810707d619fc70246e59ba211cc7ac46c7805610ca35dc59d03ba42bc2e3452f820e05421eec0d900e60f7405281dd029249b44d8429f8b3a077401f85c10b8e42a42d980730b1a0a7c4db89c10c9e15e41df80d903da1b7c8ad86e122e202942d180590236052431f83dd13621a5c7818d59135a04fc4d580ff23ba1c3484d8679039e0eb40d5814f0dc90f762ce83db83ba363214fc1dd01b202940a4926c83cb3d247f38f8721ba3f5a097c04100ed02962ce81dd007e17042e3852f00b201cc06c81490c7e01ac084812f014a027485483f5240216cc2ec84e323ae18e419f924f07bd04be084805903024a1c1a6813e814b1674084806b0a5e029403f923b0b26057c363839300f902962ce85c700d602941ed83df07361f0492740a58b3a042402c86af07320e4c052813e820701049318e43014502962e092030b6900fe052817701b2052403980a50a4a0efc097803f03ba4b040f686e10d76040c1ee87671b9900fe1df80d9014a00fc0398175053e07b2052c1dd0b3a171c0ee80d902924b0403980a50ea600dc1df87d303ba1d9c1ee8ecb02f6072c0f247d3839a05bc0f247539b061d9c3e98db902e2371424589b0858316742e040a583ba0f746c184610d2e03640a48073077e0b040e581e90dbe46743a980a51b891d4e06c80730292360c0ee92c10ea61d9c3e94753877e036403981491b061d4c16047d39b7205c42a289b68ecf360c2ce85350a2e)) (q (ReplayFast.packedGroup 6 0xefc14e823b027e0b44143837302061f6431b83cf04d6022c27c87f10fc220723f8cf1d1dfa3c3c78480e712650a1e14e828705a20064038850f00520a7411d80cf2496022c1a9826a8f9b42e430b47b58e3a355c4284071819e07d41cc8071251e1ed46ac47c7802a18042fd89348f6b009c00c859d028105260a48d768f2b1ed401380190281180e163823a8b4b027404b84d082d718cc3b340a585120a1477d4015802a00ac3ca80a482070e4c75340d9a1f21612052c0150056432440184f912a237e46ab4015814a00541a782e10f6e44ac42e4015814a1be4014824b00e20ed400a88f511a223c41b288fb101207b200ac0a500e200540b5891a80e31be442140158052092c05286f9023a00541df83b50b4a05ac46483a30caa180c1b187f100e2036408189a680e3029400a807104663342301c0a50052092c00a807104ce08cc11583248b4b02944ce816b86ca2382052c01502d6169416380a5132a185c4ce85fd127213c430789508b4b143c00a816b064b2164434417587360e4c143416b8c061694895886b06de1f3406781f507760064013813f250e026419288b10f8e05ac0ba8f368f8f1fdc1d387c69163026479e890f02d61ef2192c09d012e023404c83251cb23ba47718ee71dae035c01b82b7039e11d426e92268f9b009c895886b06de4a1c2d2860300e21f3443d80cf004e006404c813f03ea204409192b91dad229e1d68fa090d744ac03880190052092c1348267058e20d6287823a90130e941d388a68b4b16941b788e08e630b6c46045a58c06033c0fa85a48c07026c04c912721fe22c431885f28b4b0064013813f0b4a05e439845a58032009c09f87310b4a21ac41a881122564a1c40483bb074e180a435c097004e02640b9817b1eaa3bc41ad92868e63025c04c87bd0fee44ac3f587c707761f341d388ae8b4b009c893836b250e3eca192c09b064a3bbc2d28ece8c07025c45a8ef31da616960b787bc895f3dd476c41bd9d123ddc0de8eea820717d416e816f1ec90366030809d012e023404d80991ffe3e3c74f900b1e9e40247ed81fb01ae00dc083847507d6266a00ac50f0029029604b809b1171005606780190052036400a8103119212bc045899d04961cc405288b1123616941d188f50df2205430145a5812e026c0f6825d0b4902961de80970032026c01486f9014a08ec1cb82a8814b1be444d84610fe2009c00c82630d760f3c418813f02460292398c103133a00a41258027095e4a1c464825b05a20b1c12f891b0e6207b41da86f901463fbc2fa8fd88e630e8c47a86f901463d2c18d8fd88c0708ec35d44af82062654257899c8b4b0a9c6ed8868895f17f40448938820721ac87940a5812e026419280a5020617d44b086030e621bd20e5c5970b25005689580d9132a027404d860d133a18d42fe89390396027404b809b0132200c92584f912a2096c12a82c704be00540518e95095e3fca267c2d12495072e1a787b70c2221a206cc0d90396133c8958994899f03642fe912b1739072e895899c81b3133c4a185f51346230c32880290496027404b808d013602643b380150c6a13742f988b10722245c47883a705ba36c46f48e170396036415a85a4928700a4125809b0132380c6f087670c6a17cc70488b107220dd4789492b81361832458c09701361f64143839b1d051f6604d80990fb114fe1cd853e902b026c04c839707191f661c9838c8df3026c04c83951c6d133e015801912e6334447084cf1006450421944cf813a025c6d98e471c7a12cc3ec84cf09e248f4338859b08fa02646f580971b6624bc49588150bc6068c0de8dff11ae37141b786f91d4d1f66013836f06b6199494387d91162250c0a68dd499a326542fe8b9da28224e24b9c99d004e44ac4618e2906de1fb49438dd5029a19944b94b998b42109c728879095ab00bc13d82f1019a43640d784a8816b09ec1cb84cb055603b405a49e78baa08a43c849ab873a08ac15242dd874a44a48f9411f85ba047c17c48b7874a49cc8f948838b6616fa3e0c77b1b5e187c2f34243879e0eea0fcc1f904851d4e32591a90805149e3078a368877183c65e40398ea62b5431f86410f8600e445b8d170aea10ec09187fd156910ee31f86410f862b543fe8b9880731d4c31f86410f862b5421d863b0072149c44189e68a4f1d4c31f843b0f8200e409486410c7a3d7c56a863f0fa613cc6dc40398c7e190431e8f5f0c7626d44df89ab0a52149c4de85cb0c8e198c01c879905ea1dec2f348838ffa220a45bc63b0c8215cc093812514fd1f4e3078a308f8318fc32087c10fa615cc56381231765131e0d18b9c87fb131c1fe48718aa64aca3eec63d0c7619045e6812915c51f4e31d86410fb91d4e336866f0f261d4c044924b09f2363494d849907e601bc6c9848110e11e4e0f890fa8ea710ec3e98d750ea622dc069863d0c5619bc31f80990136006401584351b4635f46c38d9d0a520dd43c947538ea618ac3378d5b1d4e33423a9c63b0c821f7469e863f229635d46bc83591b1e0e943a94d798c7e452c21d8bdf1b3934f631d863f1a7a488c68d4d75887635d41ac8d949aeb35d46ad8cd09aeb18ac3378ea70769356e01188b7124d33463e980d290ab18f431f8641225e2eda3eecbc30c7618fc3ee481f8c96490a3e9c66d09fe1f4a3ffcdcf19a5) (q (ReplayFast.packedGroup 6 0xfac0328d5f094215e42be86390c1208722bec5550b69155e36581111cb2024406e81d509ce397c032802f02260454013802101a6137c35a87510d62458407f8d5f1ce21d0c736857d035a0dd473086090c7212841f58e6b0aae4a023a1ce590e0f0194305821d843a398226fcd5f0e0e39c427084df1cd639b4940860711911c1e3688e6b09b213fc73746d18aa64a02358c6cb022239640ea84e71cbe019404880dd005e0084013869b0d62034c3688e710e0e136426b8e6b10e239b2383c0dd0d96009c01080d30e0e39bc4d0924f1b8a396a368c4db09c239ac6c590c88d97008401385af81aa034a273ccd1005a092a06ec02d01ba092c06e82531cc60acc5ce42c9835a39b206ece5f056a398415c8e6705920e1c01780270042006c846802d1abe182406e8e710396147474b85550231072e0e585210b69037672f82b51cc2182c73682b91cce0b241c38e5906e60ac4731802708b636ac0108d931cb6032c06380ff005e15f40d686cb0da246d43a88773094216bc00383eb0a7a39ac863846101b90b2672f82b11cc6009c15c8e670042034c15a8e61005a09fc16483b888234884073419f80de39cc00a819f1ce60054037808701a5067e0ee84e50576067a06ec0dd02f601e21f1ce7321920fec73683f31cd20f8c6f38e6f095a135c737847901ca139c3ab87430822397412d86169bcf4324034802b1bcb03d40694dcf9ab605c472d40e581c203946e74ddb812602546ed8e609bc3151472b4ddfa29e48526edc60b1cd9375e7558daa9bab038c06f8dcf9cb6356c6d54b9d973a399a129c2531cc937169058e6287e311d42fa83f09b7309541ef4db384ae39926adcd5b1ce536c613781ea9a2f0abc68b4daf81f639bc26b84d909b639b473588711ce136b68a6807a87970f2c34f4da19abe135c26c84db1cda39ac738854b2565367e7328d9d9cce0af61e683ba84df059c0b792871cad07fe1578283057a07fc1374d99805a2e741254d97973a091a6c5c46101aa39bc4d080f51cb613a46d541cb8c16072c2da4d879cca093c72e40118022004c0a8915324a91d263a4874b21a2451c0a8800f24a9287e2378d7907e106260c18a1f030b061473241838306361c0c48e6e9b0f056426c84d71cd64acc7364a1f82b2357c0cd83370656062473784d9195106260ac8157143e03d40c44a1f82b201ac6af8a1f03360cdc1958ca91b0313748b98e6c9afb39941998e5e92bb0fdc4ae4d798bea39ca6bac0e100f5356e00a80f115d534f673184eb84be3992073c0e709d5345e14182be99a30ccc7324ca9a19e39aa5cec32d1cc923be73088ef1cb12c960698b17802a39ca3aac4dd09b239b4737809d250513a60bd921487971d64275419f81fa034a005c0010016067a13ace571d5648ba0b1c4ab02c6399c0ea81d91cb209d472b4163817e031c6af83cb0772182c1b984e91cc2058c3aa4b0d849e399257fc4711ce52bf6732818714b311cc6d54a1f830e39924fbc73f236d26f603e853493570b4c30b80f504d5020e041849a932326444d3c9d50c2628d24ccc611222d264630889858c1e27324b9c2c71355257e7258cb4928732741d28c5e8aa315444a18611129b30bc65b83a318e9250e308893592662fd41d68c3e92670e9c1d28be28aa3154457f8b0d075a2c922a8cafd16160e8c58b454b8a961544105491790ca469450f486590ca27fa487cdf102e63d1247dc17302f205ec76648f199422abc0948b9291c3183c5a048d790c2290a464c5570c7112de25b88c914c2049c52c48c98246049457844b7939e26a409489c289673ac479444ad895a3ccc2598e6e895b12dc2568e6c916b03847c988b49187039c6cc48c181c636623c3c05b086d035e06b8786917301440a248b5895a4a9a458c1030555225e1fa843490d726f4566812714f916262c481b490cb486c4fb48619d4240e4540485d8c6a18242f94859938a18444fd484381ea494a414c1791b5920961d391f09013307463283a319451fde6358c23074632a23f8c2590d091fa633885c68f8f183c66447b58c9e43023c9c6110c1e2c9a1c0c38107711b9e87e830e802b143c00a4603927a0e9446b40718a0a3a2a00ac01500e217ec301861110c9180e3e3801500e217ec6fc84f10dcd01c604b809b0f26224c03887b5058e20341538397042a23b48e9870d2136180a3dac86110061c72038c79300e20064014829d06d20b4411d826b01121f1a3c9c0710f6a0e643c947b58df223b43f4886100e20d8c3da80970136244c3f888bd076a0e8c810828d1d691fc637c88ed06c60b8441481a3122623b41dc89990e8e0e94878896e8313066c0c481928c07143c30147c7802a1f1c49785ff13211fb6050812903911ed63da80150a1e26042fd89848f6b1d9c319859724751b9e307894c8c07005437386450c0619da038c8030f6a01c23f4c097013620923dac097013620943da4603802a180c2fd88ed074a244a301c8f1074a245a038c50f00e2005444985fb112d01c63018019004e0bcc09f8071002a1fa42ce8d831b1a48a23f4c0150a1e1fa2301c50f002a180c2fd87ed0ae6257a3f4c7e90bf61fb2373c015134617ec4cc46038fd215cc4ad43cf8b42109c91e421f8846087a143c59d0dcd01c6067807103e9040e00c80290c0501c62878071019e009c00c809b0052) (ReplayFast.packedGroup 6 0x58c035806d1cae397c00888bf0636367a008c16301ce36ac0378e6b08ea01b472f806b00220c540c88e5d04b239920c8c1f9007636b20c1c3cb1ae9039e0738d3c822b06440d840e781ce39bc07a8e73002a2baa073c2bf1ce6356c72d8063022a395c0cf8e6b03961c2c3ac848301ce36a4738855302ca060c0af41cb9ab6396c031879d1cce39940c391c4833f0ac426c846d0bea039c3ab91892372090208ac2b11baa39cc6ad8e5b039a045473584d908da07a208acd5b1cb6067c1f140e584a612140368d5f1cc6072c94085530a96395c75582c30d2a459c08a8e590132039406941cb87e639a401e83fb1cda121445a419186e60eaa0bfc35907bd039607280631cc639940a5816724b63aaa0a5c24f1cba1a743848695237a018c0bf8e670322395c19987810296073c72d41918d2a46f40bf8e67049e397434e870922ce357c0ec814b062a0cd419481530a7a1514654414b81aa052c12582471b4239844d088e31cb505fe1278e5d01aa0cb4125824703ee07fc73040e59b0e030e01d80d500f503061588dd500c646d48dc9215047e059c18f8eaa817f395c0ec8274802300546ea8e6301ca39bc3c78e6b1cae15147558e57002a375473180e51cde1e3c7358475018602fc060924f00da397c2fa80110e92113a0b1c01501a5052e030824709da398472e8093056e00ec8b241199d8e396206ece73002a01bc84f40659cb636ac0b780c30192032c06e806d00ca397c7318e650232399c15e831522a1046606180c900da03fe7fb8e5e81bb2c5c286406582de030c064806300da397c3c48dc300460c54733921507761a6c1df86e31b61018e0138021005e09dc73581191cb2018c27084dd09b239c47368e6f0b1a13d42544063823239640328e5701ba03fc01080270396376c06980631cde268492e80f51cb6398c6d5816f0321018e36581cb0592397c13b8e6b00ca395c06e80631cb60734006cd790019018e6ed86cb03960b2472f82771cd6019472b806301ba00840138d5b1b2611ac6d58e630d56058c3a5874d228e1a7c11f814b2429058e13b8e6b08d605fc7388d5b1b56019472b80dd00c6072c3658ddb0d56046472c802f24fe1134736801307ca16342548e690982058a164c0651cae037407f802d0d96072c6ed824b062a46cc0ec8d991ccd072e13b8e6b00ca37820bfc021004e16bc13b8e6b01fe019472b817f03b6152406e8ddb236505fe0bf8e5f00ca395c0ed82771cd60c541298e631cca375412b824f039636ac72e803b067d072e12b8a5882ff072c73180651cae076c13b8e6b0a92037407f86cb1bb6263c8d9817f02ce0c6c72d8e6707a2121a0bfc1cb1cc61b2c0328e5703b609dc735854901ba03fc4c7816f02fe097c6d541cb80ca395c0ed82771cd615240e58dab1ab6396c7268e72839737546ed80651cae03740ed82771cd6152407f8eab131d0036283800d08a904660e581191cbe019472b81d3012209dc73580dd01fe008401386cb01a6116c07b80fb1b56396c737816f09b239948b58315063636720e5c0651cae046472f848f0636399c18a819d005e006c01080270942019472b8d5f033a4294731848f062a046472f831b1cce39940e58e711baa074c06e809100c613148ff915b01fe0ef430583730591072e0138021005e006c01683bb10ba0ef41e4908d1d2e072c1c744c580ca395c08c8e5f091e0c6c7338315033a09dc735802f0036008401384dd1cda182c250c3bd211a17ca247ce630232397c13b8e6b00ca395c0108027091e13643aa80d3134236ac3c48e5a891f398c6ea84a08233009c08c80d5246d046604880651cae074c06e819d023209dc73580ff005a092c18a848e823309dc7358065005a1384738824b05da0464290851d0b69128613b8e6b00ca395c04881d301fe0374247c54523650afe6d98e5e84ef019472b80ff005e4a04864853d057e39bc2478dab1d56128406480c302a2453c13b44a1857e39bc01080270942493c73144a1805e432415f8e6f091e36ac0328e570042009c6ea84a1039a396c4d080d2857f00bc86480651cae0374010802709be36ac75584e70192073472d8d931cc636ac0728461242a1a7434f87090eb2131415f44e7805e4a0403284df1b563aac07290c908c214f472b80ff1bbe054226fc02f2192356c72d84eb033e398a250c02f21921184940853d00ca395c06e80ff094205444c790d1000249e2250c0651d550fae1c38e60867f03741238e610126489a10ec21d1cad0b0e6ea921484ef122c7558e73241e39a211fd27b000a08fa10ecdcf1bad002e00587aa835b094c72f41559d56485208ac24b25020c5429e815482270c6c11f4111891239ca032c0270042034c06a821d1cce139c72f8065022239640488115022603740178d5f094239b40d684df0c72182442e8e61062a056c0fe90a70dda46e48c8874f231609dc0d383ea835b357c0888113022a087473384a11cda009c01080d301aa396406e80ff067e155c1de83bb06e60efc16a8e6305861c0c8ad81ad1ce215540e544a18c0e182c2ab863887d7128494083eb1cd515f61978e648aaf0cfc2f9421d804e008406986cb022239642738e5f022a044c01784df043a1c1c736421d805e155c3688e6b0d96044472c809101ba07542738e5f00ca044c08a80270042034c26f86b50ea2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3400880fd000e395c0738064801b001400080c9000e395c00880d501ce36ac07d80f71cde396c005816f1cbe399415e8ff71ccd00160008315000a397c06480071cae004406a80e71b563aac8a84005862a001473580c9000e395c00880d501ce36ac5868e5d001639bc4d08e5b02de484c34a916702a614f406e845c8017001473580e71b56136c0728e70800b001c72b801101ce136473789a100c9000e17183108003002c0038e57000607a4001805f0d3a1c2434a8745000e395c0e98e59001e000472f8005001a398c031801306720cf401d8e6b007a39740338ec71cc1019e00880d51a2d00f600889a1000e395c06880cf00c6357c0338f991cd100ee00889a1000e395c0ed8e7101ce03946d540138022000c02f8695237a001c72b81d31cb2003c0008e5f000a003473180d501ce36ac0318ec71cc2361c0fd81fe8007003c0008e5f000a001c72b801101aa039c6d5806122ca000c01d916b1cba0c54276400580c6024c04881191cc1000600380e71b563aac00880d50026398c01e83bf0e0a004406a80e71b5601dc02f8001000900f600780071cae00f400281d31cb2017c34a915d07760c541dc90a707d5017e00880071cae073472d89a101aa039c3c58daa800b004c73180071cae004406a80e71b56018439e918b22ca372c34a91b9000a14f490a925508c2110c22e8e6a807b001c72b801101aa039c6d58093012203147308e5902c24542009c00f000e395c00880d501ce36ac07b8e5b039a45447328315079a0034049809111dd00360038e57002203dc72d81cd01f639bc06a80e71b56018439e86950019003e0038e57002203540738dab1cce07640078e6301ee396c0b7807b01fd003e00880d501ce36ac03080071cae399c0ec80c1231646e48b8873d0d2a004c01e8e6900f6397c18d8ff7047e044c02f8075001e072c7b98e6b0a7a476a03dc01301ce36ac03d803b09da397203dc013000e395c73381d901ce36ac030801101aa030439e869500c645941378e5b00f6268201ec0e71b5600f400880d501ce36ac03181f700ee26840cf40c1800e399c00880d501ce36ac06080bf1cbd03060098093048e3982009ce670026397c06080c31cd2018c0498e6104120254736801101a24a1472e8009062a001c72b81d901aa039c6d58eab022101ee0738dab00220354242807a8223053c8a79212818703040048001062a001c72b81d9002203540738dab0186398c07d80f71cde396c23d816f1e0a01e2061c0c1012239640048315000e395c0ec801101ce36ac03180c31342396c0b7814f0d8a1cbc08a40c381ce36ac23d841101ce07dc6d540c1862a001c72b81d9002203540738dab00c21cf48c5869522e2017c06081f71cd1017e0038e57002203540738dab00c2018c73789a101f6396c731815d0682017c72c40c1800e395c0ec80e71b56004406a80d1019e018c6af8e6506520cd40338e5d00761214913406784022572009c0071cae399c0ec801101aa039c6d58ff700170874003c01101ce36ac00380f71cb605ec088801322ba004400380fb1cde002c06a80e71b56357c03383150cba030472f82cf214e030c73082e90c1218e450f854f1cd504460088daf000d030e0608e5f002645740338315214e39840038ec11cba1e0c1dc8e6681833344033c007035a018c94380130ee2004400380f71cb603ec737800b0a7a03540738dab00ce39ac2a9819b1ce207442d8836904b20eec6f78e5d1cce0ea41d3844880cf004c3a28011000e03ec737800b0a7a039c6d5846f09b235e422940138d2a004400380f71cb603ec73780d501ce36ac006c48509d1001e0738dab0222002c0038e6b0aa639c40738dab1cc6019c72f801101aa03043708757001a1e8c737400d8016001c73585531ce2398c0738dab0022035407c8e5b02f607440f58e65077e0f042208e66800f398c0338e5f0562002c29e80070d2a1d148ae8aff1af249540098450800f039c6d5801101aa018c003928702ce2bf490a400781ce36ac73180671cbe002c29e801101aa034406780631abe0c5432e80071ce2153423980c300f6485472e803d02aa432c4ae8e68800f0ac40738dab0022138400681d11cb6268423581cb047e001c18c86f4801b004406a800c80cf018c0338cd1250d019e0b38e63002203540738dab1cca093c72e814b2425002e03181651afa06147358d790016398c15880e71b560614735806302ca057c0c4801101aa2bf4033400b80c60594005857d1ccd002e0c28e6b00c605940af8189062a07e472f8d79002203540738dab057203dc72d81cf01f639bc237800a83f3018c6688164830b018c0b2815f0022039c6af8185134207e20c2c06302ca057c00880e71abe061473180f703f3066c19b832b219d061607384e500c6057c00882bb030a03f20fbc03d08f635d20f4c1cd1cb505560318167250e0cac7324011802239ac0378b248023018c00880c902aa07dc29e815f03120592008c1e91cbe35e400882b101ce36ac6ea847300cd07de0aa806b1b0200440f48e5f056237540064155802207a472f82b101ce36ac6ea8e730bea11d43408e6d0c1639844b0915d0d2a05520f4c06d164900460088e62839711bc6ba4011802239ca0cfc26f1cb5060e2428182832301bc069802b219100460d68011002a17d48fe8e6a8023) (ReplayFast.packedGroup 6 0x323492b858285570aac33284a085570aac50085730cca42ea155c505034616043b590ed0cca11442b9924d13c108060d1843e80830e6c15c804104020aac6518cbb0ade13e464542ab8736010410082b907ca0aac6578c9b0a0f15bc27c8c8285570aac282839b00820e5c09682b9120e1432155c2ab008208042d1839b0a0e328455481a30b021db43d88fce8a0f0aac1ce804104020e6c15c85a309f213cc15b81a30b021dac3b7875d0db6141c2b788f1192a10242954507971231f409486ad097614aa15bcaaf0ade2a92155c04104020e6c1cb82b70571010615c83e5072e168c1ce839b05563cb402044fd8346141421fd0c523b90bee0d185050a9101061cb839d07360a0417d8041155e2aa42b784f91549010621f8bf300822fba21fc3ad087e32842a18c9a887f19441d68041171e19e4094901485f70e5c1cd82b7850242ec61c856f09f230d2020c505034616043b5876f21da1b6c39391cf08aa17348db8bf705b604a435682b70c8a0bec3bf8041087d0aae5fc8ab118862e546588ca3055614140d185811c5e1daa15cc5a307ca0e741cb839b0ce2171c0ee852f073613f433885c703de07741f2839d0502141c79682b88a933db495d42b9a1762abc5c98caf19422fdc0d182b90d0e473a283c39b072e0e742838aeb07360e5c1ce850701a61516037849911f913f61ac84fc8a87068c0ed452f9562310c5ca8cb1055614b60d184dc8a0f005443d881111a23cbc48344fd87360e5c09681590ce2171c0f783b901a645cc916892a825b056432e806d00de157c1dc8637025913ae0948c6289d32d8c541812917b9139e5c38aa302523192271cb75152204a460e44e1828a065a03bc077147604a44f5412789c2049c4ef44e1824604945be44d78a221a9225cc4b909ae1a8226fc69918ea183c62c44dd83861b5c36990ed21ee421a262c12f248113060ee921c834f038c0d3437983be1b020d3c37b06f2069c0fd868889432aa45578573135d123e2478b7f024a048c5dd448f948226fc09489f088eb0f8c6c1445ba4122e1a22acb77239e2d92229cfcd23ea0f72228c8f123ba2e4a227c3a3257511368f988090789112631a922487cb16cc1f244479f2a3de47c68f390f12378a220d0ef0571049e2208a97024e26b2220c1290246281a208c2d9074e47e47d783c521d20be41fed1fb01c60ac402141478a32051c110855a87e349d47e643eb837247ca1f4c93512990f9628c867124760e5c0a3858f044215841fd90c91b6a034c27e8df887c701f480d43dd874a46da0e9d2bb06f2074c8a98960836306c42c943d3826604e401943118b3a0c421e6c5a12215081e10385e8879701b491843c9811e4ad21d5c51107a50db607783fc86c319742de435d9f9e472a1a8c6411db90a261449158868b167c41f434180ae44820e9c1d30a5d0cfe0c68842867b01541fa84c308650ce606d9030866f18bc4844335866a11cc7094335866a11fc70e4335a0f6121471e43339f8a415a198c59d0b7d083609d8d7a830306041064329876e4132193c49b23b6126218fc2df12f10c7695f84e30a690c6e0ef91f28633167c364431187ba360c28882c985061a92161c0551efd0afe2ce900c857b167c2e142b98252070a157cd4903462ba2155cca302522ac2144c2890ad245ea144c2890ada15cc6654289944615945124285812646fa141c5bf2132170213bc55f0212452213ac27d042509be31d862f0a5a4064333425383464aea0d2c5a724a106062888d7b0a660164219802f07f20fcc2af8181250e06946db4243a22a0c82064c3a1019109063ad916d0f1908fe30c8676843b004431992ae84131a6461b420186ba3d320ffc3490c1907e616783e083ef048c0938aa883d7144c25284470a7107a62fd86472355076e89a87ad0e421da489d41d9863a431a0e8c01d005a05020e7c0590545072e7a9808a835b21ac0d68125025227ba0d6ca3f02462ee205cc0eb0171067e1d183ad1915062623483e924fd0616124913882db36e47c44165873a0d840f8882a82c30d8c2ce813b0a6a18dc28a85170dcd057613d8ad51f9504061cd810082ab2f7c5f841538c26183c5a9414f8c1a3e2c155414b806209fa08cc5d90021045613d83970555044e1168f6a81ff0e8c07dc1df103d039e201910d1eb90396214836c81bb0e649468057251d03561708351026e0c3a065c2e106a21d1a064c26d06f1031e32386451a8d030e1708351227103061ce8e00817f0e74115829280f700bc00f813e80ef01dc5648123176901de092812714f1001e0038eb31d3a0a0c756407580ea3b440bc8dd280eb05cc0b68dbe80e718bc31b834480cf01cc48740658a223e02031c6412491017e20f81e4807b0d8c930403b8646150c88d401384f61832008c4a50c19003e31a862d0685003608581b28017219448b83a7075a2802003c007203e0a247f64007851e0a147f2400587324a3a000c0011cbe094c00240019cca000415c8e670562398c15e80011ce6001c72b80e71b56002c72d816f002203540068e5d24261a548ae91670572399c06580c71abe0c54198832702a60fc429e8ca8801b000415882591cc5002e00880f7000b398c00082b31cce0abc73082b11b2e397a000c007002203540738dab0002001400689a10016397c05f8e650486399a006c00101ce)) (q (ReplayFast.packedGroup 6 0x46c0a280d71bee23dc465899f134a227432182df074607b4899403780f20e6c1cb8035076a03440358069073a19c43378d83032e1f0c24f803681af01ac034839d072e046c3f980d7033204b60ee814880f336d42d1839b072e00d4035806900820e743388371004601e40c9811b1b1a3df449d887d07e2234a06bc8a310da0fc44624079889236d203bc023115a052449d403786e23ee40058f14806b00d427f867103f6171c03582b6806b0e740fd815902b601e46c18671073613142a985a3072e088401b804107ca14f4337849f0b8e3634279824f025a035c93e80491aca00d43328189091e05dc15c80770ae615d455a4177874a114c0d0817702f237720d0c1db13d5062619d82b910323b9476b8ee71b763ba40f08188825b19c41ce815902b601e46c1839b098a00dc02083e5025a19940d0412d873a05640ad80791b0604b206bc1fb06560e740ac815b00f2360c338839b098a168c01b8041074a035c0d68f5f0c9a19e43d7879b1ff2199424740d7806e01040ac866f0ce2127c1278d8d073613142d1839d072e088403583e50502035c045801901a5035e0ac815b00f200046c1866506760ae47728dbb08fe12ec06b433b874a0cec6e0832f1b7d0cee0bd81d4865705643378671093e3864127c6710b8e13cc6c6839d02b2056c03c8d83073613142a685a3072e088401b865d00820f94855836d0cca093c195833b06960e947d08f151c4a05e415c434b87ce0682127c42f0cde174431c41fb8cba07ec26b8dd9215e37e20fdc6710736093c0fd84c508a207d42dd806f056f033c444424f8cba0e5c1cd86710b8e13fc15b83b90abe101c31b834b07960b1c12742b9903201dc0d189eb07e2292a0fdc2b909f246ec1cd8397073a16ec0fd42b98ce2171c15c84518ac211262dd8df8880f19742af8073877201ca127c06d0a1a093c04b82a687cf235c430882915a10ae61638617056f13fc27c81908557068c68f8129178d0a861e291e723c509ce690812917910826568856f157907ee1ac82b905da0aaa0eac3a50e620f1439a87330daa426c89a81bb978e44dc53f41a18b4606844e08ad10ae62ba20d0c1a1149a290c27e89f28343077c0d085731a9210fc5ea41a1977a14b4690412d873a049e43088d715a2048c5de4077834601da01bd125006d01e60a183ab027d011e0ef88fb1b7900de1cb80370a1e23b4307880311b500de01b8359008d01d65be856f16f10186017801f0289011e33880470b8e00dc32e839d00c2135c20390af1bb101861cb8671008e01846318a110ae236346264061872e19c40308a070aea36346234061872e19c42b785731b1a280a023c3970736011c068812d03e9011e02385bb1111011e01b839b0ce20d642624037841219741ce83970736463c01b83ab1b0601ec09f91d70212489201bc67107360824262839707ca06d4020839d0cde0a040a18449024e3b8404882b71b7e018402385c71e3a127c0708485077203ac07b8f1500023c3c0ea82b3006e12e478d81a105323c2413986fb232246d48ff807909b201d42a98f188343182c153404780c202441cb839d0892049c0a185bb1de207840ef81bb140e284450580010ade068493e829b05420db478d8f091dfa3c5c1f381fb008e266a15bc397073619c48c782b71bca171a224c9ad152e15cc55042b78ce219bc078849e84130e741cb839b0cde056415b820901a6110600b802100d2138215cc159032a49640258144856f19c40f785c701ea4962155c3b90e8d08260ac865d0756360c26b8df708920aaa020c39b072e010415c82b7088219bc338839d07ca19946c1811b09ae0eac140820905f21c3438a91af0f4211442508aaf195e246c28344a185f21c543d087130db21c3487b91e3156232c489b81a303ba17042d185810c3644ca228cc4323c642ea220c2d705b20b6c6db8bd684130e6c1cb80410cca0a0422090bb08a230fc300860f041230d2220c01507360e5c1f280411b06046c337839d0cca0ae415b84d70756477438691af088212846578507997624640d191b718820aae8e08db7027e0aac8eb44a18082360c08d839b0572477438a87a108a240fc25043db87b644da250c4a10c0213762ff8cb2894332147fc8c8688a30adc708444187362abc2208e1115591106300860f154a1a6455342b785720e6c1cb80410cca360c15b811b002a234448d8ef7123d0ade020862d1bee0ada1fcc0c722650c468648ffa85730e741cd8a6f07ca2e3c1cb8b77034619bc0208665172621ec43b8b9509ae360c1d582b7057204fc08591c106e20edc4538b64857321ec43b8b9507560c442d181db075a2d9433f92191b6d0ade26b8d8307560e7433883f9056e438408485c71b1a1b3479142b789ae3fec85782cd0c2d0aae1f9867e808319941cd82ab19420e5c02086710b7e0f9464d839d171a2aa427c8c7f0aea285c61c81a3194646ec64f91a11c0e2fba155c0410ce20e6c2628f2d07360e5c1ce83e500820aac33885c103ba0a0415c82b7088242ec5c988f1226e1b5c876924c888315bc61a8b89087f068c09484408573010433892a0855719c42df86650a0e32ba020c3e5073a0e5c1cd82810b4601041558a19193615cc3328cae85570aac61c8b8d1552285c0d182db02461994650857509ba0be463f81dd0e1a1c4c1a290f70db2) (ReplayFast.packedGroup 6 0x464a157c5690ade2d12155c5190ab905ae0b5923a814b029400042838b3e13cc30b84d101da02ca08bc11700fa162429a40b389a202cc266427984f234243098b5884f3184447042738c22183c42842718ce2218a127c2790bb248aa121c2c7246909067c086330f21087e3078d02841331cc3078c5683f7090c1e241ed8346113a0f3cb8f14de068c5bb41db87461c7c22741d58a2214cc8c2867e83772fd43078bec836b022492c41a782b20d646fa41a183920acc053c0a722ee45a20c9c5111af619fc1e983f30a6506264128c4e82ef412c89b4121a3ae00cc2ec8db681af183c5cb40cd80321b1a03cc49d04da033203ac3a50541010e5498123140501061d182df0c961c6439a832106460f141fe83c2806f0ad40fe8270806b0f941ce83970736010401a866500f201d401b811b1b06010c09080d70746062438784030e424244338816303ba17042d188c11f5d058e32582dc825b19c42df85c70b4604b206bc6710236360c02181210c960e8c16f80d715be082456885050a5213e42e381dd103e0f143888735042a09042f085c90bda2b9206bc6710236360c090864b07460edc06b812904e61c6439a8799089a068c85183c30cc606d40ee91b1047a0aec2e388af042a1aec1b68cd508fa3eaa090c3a30ce2058c0908a8117922ef40d182fb2576168c39085c10e6a3dba090c64b074606243909091257609b40908a7514f215bc2828a7106ee17242ee8a7b0bd6033420b84210951048632581b905b9010e08d8d830ce214f40218bd5178e29fc32881a3239e1c9c3d9919a8087010c696812915d1010e247816707460b7c328804323e622dc0a487350e660aac84d8add047e15ea021c3a305be07742e085a31aee3ebc4b487ad01c607348fd872122e24aec37082ab03cd00de03c804100ea0e8c16f8671072e00d433283e5073a00dc02182f90e1a426c8d792bb055e19448cd404397aa2f1c53f81a3239e1c9439386d90f6606ec2608d76806f01e4020807507ca19c433280370a7a0e74140804302c604840bb819303ba07542d192a08327005484f85c6831319c439a87ad078a13047e6417787462a045e481a325761c9436c83da82c7192c1d1881f0cc607743cc87970b821c8484d85a325763f3454081a317910486140853d008201e403a80430242192c1d182df0ce20e740b1857502ee2f4c7e685a30b8207748f988750e6a1cdc390871b03a60c820bbc2df0f5a1ebc390871b0642074c1914163850214f4020807900ea010c090839d174104861ce85fb0bfe10e45cf40438c960e8c16f8f5b05f21c343878717235e1cd485192bb078a0f0c1588fa5020e05c4071804302a101d603c83970ce200d4332803700820e7409081890c9601d40b18b8705b244cc0bb8c4f0bfe31e20bbc21f09bd058e6c1851109ae0a0c2d1814903ba171c1d385a30f5200542864075808201e43388397073a19941cd8035024206241f2803702ee01d42d1812f0b8207740b1881e80eb0e5c1ce83e5008219c403c86650242062403a864b18e22e1c63282d922121414899870d0e261a2c2ee875f0b9231d475e852a80eb0e7433883970082199403c812103120a0403a418998f62e14757910903ba1c342e0909b226105de32583a708b6202463882d90a0a4424899870d0e261a2c3af85c90bba14ac75e83e8825740547ae40758a7a3d740a487ad0f5e1ecc0ee870f0e361cec2088d8d00e904861cb80410ce2199403c853d073a0a0408d8d8309ce0e9c32881210cee1eb43d787b30e1e1c6c39d83c503ba17046c685a3082201d2090cb8509d62a8203cc665006e00d402083e5073a0e5c1cd80790242046c6c184e8824301041ce8035072e0e6c1f280370cca01e45b18be70ce22fa432281210b820774095867707ca0e5c01a839b073a010401b866500f22f843388be916c62f9c09081770b5616a42e081dd0b7e06241e387350e6e1c3c3cd82fd23c608542f089330be217b4857855883130e5c5f38be903121e848f184f9104a17fc5f24189872e2fa41ce8b6315061b6c38a81c905fa0e5c45083a9114a0ce20bbc5c103ba3f3c095c7b3025640da090c041073a00d41cb839b07ca00dc332807916c62f9c3388be90b4604847e7812b8f5a1ebc387875b0f360be417e91e30c4208542f089330be210145f2852b0bfe2f7410f8bd882430e741cb8b630f5244d43d6870f05fa08542f0868517c501e63388177074a06242d1812b02420fc45478c27034601e41ee4121874a04ac08d8d83024104ae5b78a6b0a862dca090c1210252068460d81b908a5048616d83a51516201c4028a8f151219147e685730a0a048409587ad0f5e1ecc3bf870f0e421da439d82f70afe47cc8fb83ef034d062633885bf0b8207740c4811b1b06064c0d08a8f151215bc27c8a84834304a460a81a3116d064e08d8d830ce216fc5b98b6b0ade13e45b34189874a1cc45b78a6b16e644dc32286d3213619da0bbcc2915222dd4466817703460b6c8ee870d0e2643dc8d786d906f617340e181c704da07740ef85c10016168c2c085830a0a127425a880918220eac6c184d70266183420c86e882ef046c6c184e281af0b7c387872105f24aec08d81a31b0609ca03cc7250e4e1db43d98f9b0b0100de3328db50b460e6c1cb8035076a01bc0368021002e01041ce8079006e))) (q (q (ReplayFast.packedGroup 6 0x19e42fd87ad0f5e1c8438d829f064218443c241178b3a2ae42c681dd0b8216ac2d181170a86338428985768b1b076c2c6857a8b63313c6748c8b157a16c41e281db0e6a068c2de870f19ca337c727856d145e046c09d9109174916c60ee85af8b561f1a0e9cc0918062f645f581d323e6077421dc5ab0b5d074e399909b0b623f3203fc07f0b86067c2e481d30bea10ec8a5860f18fa1acc71f85a30a86320a21dc16303ba16ac21d816303ba16ac2b2860f197e17cc0ce81a3203633022facccf190a159466c85e90be7473c39385eb8f663d722f4c19d203615ea0e9cab515722a942b9856503a607740fdc5ab0c1e2aca0e9c2df0c960f14150887503f61cd42fd872103a517266258c350b9207742eec60f0b5631122e4c1490b46183c3598c448b8701fc6278ce919aa2af4645856519be16f422787230f363fe467645bd833a068c80d8ce480ff067c6048c0317b22a145fe856500fe30042a185b18b461acc2d7c60f17f516ae279858f8b3e171a2c4c3ad213646bc88d85a30b124aea2c6c14903b6168c2c4c19d0d7108862cc8513057e045c2c984a520b901063908040828f2e6c71f8b9680ff2ffc2cb901b0b6601fc0a3822107f615822c0c59f00c515f65fe857313f115ee7d88ce08ab710d41fa90be833f06245f58189033e30d20c4c189074620946044559856637322abc39b0d5d155630889ca8a9f0e5435744c79e1616121bdc2df0e1e1c8444384c706f5153625085348a972e8c4f1856d17351526514856d19b115162b68cbe8a5f338c513856d19ad14b6133826301e6022a294c49320250ed60f985c6802f005c1da434b802e0d2a19dc01706750dde00b83768327005c0c94121802e04821a0c01706810f4e00b83d284e3005c13843b1802e0ec2290c0171111147e00b901083ff005c0ff4161802e0582286c01712b9141e00b928489fb005c36644f5802e1ff2275c017253113a600b92a489cf005c94844e3802e4802270c01723c1137e00b84f489b3005c75b44cd802e475a262c01721f912e600b908c896b005c91842cd802e0b32240c01709010b5600b82d481a7005c06944af802e427a019c0170065128600b909488a31904228449f83ba072224cc60f1441124e094812513c5116e17183630f6d11268958bfe8883184c597440f83be048c7e143d58c1e31f21c3d12b18050d7e3088aec8693339c19bc611166507960ef843e829b005c95781af094a0e1c0ff80d309ee02b40be411184f6417c00940df86c61a8a068ccd3081e339a054c63900ef005c1a4406f9c9e452a036c13100d3005c8914023883249ba010c0df0221005e01187eb00460b4400b802300da01a41b48268802f116c054806d00d2008400b82691efa01bc03b813f1b0502a6011806d00d20d7c134407780ee15d42b487de80ef1f442b6892680df008c70583690ae6425a035c5991c35011e04a80911e81009616c8651074e3d743d687af1fa61c3c38d91df0645008e012802308b624c2012c023004a116c49d4025804a43cc32d83bb0cb21104011844900de01b4035845b212e22b449383a7029a3d3c7b285f51ed10096012802308b624da012c45b004a110401190970ada15cc493804709ae382a023c023125a382c21389230872184c8a14025815200941ea81e5008e008c03b860f1245011e2b98e0a804b183c7fc87990ef6172c2fd85db092610142f38611042a00940378069066e1262012c44100461124068806b00d200940108017086a10cc43e8e0f1092168424f80468927112422080d100d601a4010801703ca21f40fa8047902604fc091804683cb01bc034849680ef01dc32081e50b4240621eac5fb0b963fe43cc877b080a179c3078611042a008c037806907aa126403b834f0f421cec3cc8721004611244568849073a0b1c37b84cb11a50f5619b884907aa0e747b54337866e13c442640a9888201bc0349097093213c4054444180ee0d6403b802308b611041b78936888301dc22d844108b6008c45682d90892192c03680690926099410a84030e1a426c38b893b074e35dc01d85a31b6a249a249c07708b6008c45687f1004624b4249861110920b1c32584490cc61e643908753042a008c26588d30746424434788c1103d124e01185fb126111061b1887c86a309649254337858e215a054c60f0fa901de034807700de450203bc44900da01ac03b8245066e0e8424980a906a2077403680690fc2046c09d887d078a1cd4387927705f90d46054866b00ee01ac1a88f7c815302a424943519c160d44220449380d601a42494351a4d601ac036833700460d442b2892680ef01ac034807709270664033909680ef03440fa8023115a07740358069032e12843358f7d0892124c6da85a300ed128608d844900da01a409d887d23923a12249c4930ade15a44a94493924e1594492445b80de01a48a044538b9642da224c44911f911461ca90a0889b16746c6444989f201a42a244178a261b3a208c6370fc1083e107860c880f184458a43fd884e168479241bd895e06f40df81b91cf90fc633685be87df12348c243e7811e025474343e5834643c21edc6f907710e261cb83888797167429d43b5a12a14e21bbd0cd0db90d2e31c833b8a42147c019433989f2124a07ec1ef01f90cae1cb82b984f60aa215bccc519ea103468342b38c7e) (ReplayFast.packedGroup 6 0x1b163628f508f8f16842694069813a128c03443998732190416887cd227d1f0e02c810c8f6f016421a46c5853a1b123d5c02f003e0502380c70106251d766d3902a86670ccc3ae8e8f1c591dd608d90168ebb3efc2318e268dcf1d7418941178cba056408b4487890e363227ec4230dcd133627e84cd1b6d162e3ba866286731a94951858b06711e8e2ba85691489136e674857514a50fae1ee83eb23b9038626d80e08f3b2e6421389e70472005a3cdc5a104191e46288926e8553026c04b88b105511c162d591cd09cd037e11980de8b7b1c142de478f8be2006401588030861107620e85d489d713ac11992a8807b022401e478b83ba1e262d190328f0b28cc2b48a208f07192c33187970e2e0b7c1d1832302e2207a3c0c59700c507de74681f7142d14a67af91088927124c2948a708eff286c30889c88ba71e441e785d317311dce1ce86ae80db0b8c036406f8cc201ba273c4f3217904461cb811087cf02441f343cd8a2a0f3201dc64f00750d863ec84e6830700bc1b041818cb20602070c0e1030505b61a9816c83d7166c0f54771a2de26f227ac01509e91dae31f859d0d911d7e1cb90408ebb016438047598eb215cc2b78a148eb3285c2ba8c7e8eaf016421b4755881a102c518454989e6200c2a447518c6e145c28a84c5061d13a627486a48e9f10342058c5080d30d8c270806889d3109420a832109421f82034c4e9005a01a23a6c0890de2455421b406d86c60e5403692048e9707c41a242c587360b140fd47498c92192c610419b833604240cc474594a627ec1d38a1a8e87109402b853a8517192c3238c2a84570b1c1ce8973048e08ac145473d84b6126a35dc4f90d751156693857314a5079e0f384548d1313c434c85a1083e1a2488844ed85a209ac27682688e6f18dc173914887630ec41f045af89f216ba397c61114b51c8e1ce897304560b1c12382ad04ca098c1b180488e3f0054168869a856f102415b40eb81d60aa22f4c5e91c9d1c666c1807b0a5d1c4602482648e1703bc801470987a635ea383c14300011b2e36582a48e0b15a42b78d148e0715d42b78a3c85170a2c13246f58a3e4832086c10d02811bb605784d08dd3147436646e78d4a17c428a85170dc7416411a80328bab128437145d38ba6175419046e387a61f82370c39f0d5d1b7600a86dd0a3e185a36ec0150b611b46044835904d51b3e31e85d123811b3632e92388d97400c15446c7884e24547c046c587623eda360c5d3062111062208cc28d77148422646b596b6184c68546b19582184c53246ab9692184c67946a1937628d405089d48d3f13e488391db0de11a763098cc28d3716c430b45038a0649a234ac4f10b42444420f8e2b0d134acc83a84d48d0f0b1c26546818c262c82257c4af1a6d196e3098cfa8c3701dc1bb46198576492a2fac27b07420e221d9c393076644122f9c5ff1a9917a62898599036306c408585928bbb086425b45c980a20ab2190c13d0641170e2d085c30a6a14cc20c83d28b87168428a84a107a610a429d45bd99b2159466745b189fe034a183c3070a6916be81183c28b1b1fbc2a1457d802a15da2bdc5730ade278a2bbc4f30a9314842d5454389fe185a297c3ab0866135a257c5651a4d11d616d821523a910ee25783b5876a034a1efc10b036d0dee2d38fcc864304d401942cf83e60d4c16783de84430bb491940d5846203520fcc1f303f107ee1b4884a816f05a405b407f842a039a01fc06f180e051c6778ce7189a01fc55d803f19c6040419b403f875a068c8e787250db200fc8788cdc807f360c26b811b007d01fe55d8cd3066e07ec6718597073619cc314807f17460eb432892710e1a426c8d791cf033a16442d1867c83f70b7c32881a30a0a473c391877f0b9633aa0e1c505115647720a3c06f1912301c6738cef028e2e8c0e1863f0b3a183c66384f3025a19ca0e1c7ff1d5e183c0ee85ab198d058e279812c828f01bc673807f8c1e18446638581166501be0fd806f00fe058c0a381c304420c8408085891c9e1c3408d86110f2644247e08aec864310ec1d6864b08ea168c33c87ad0c220c84596929506f511d615f81650a5d10ee1d685430b4e168c30781650d6632fa110c3ad0876088423a8548887715ec67090f10a863364164c5a302c9070e0e18c4a853f0b4491a41fb80de051c55c863f0b3a184486b8a5c82cb14442ce81648387167431f861121ae2c3a0b2c2c91b05051e0b1807f00de070c0fd8165075a192c0a38577199a10ec39091cf053e183c0ce826d043a32f22bbc3ad0a86168c30786b31979051e2b985650aee1c3c19092710c1e165c6ac81468aef0eb4325843b8f5a19da190c721239e183c0d18cc1144e0aae0f885aa82cb333c2b98565145233640f885e90b56473c661872321da49c43098b9f02ca2cba0fdcc4b188e15cc50181f10bb9070e55a8ab90ae620640f881fa82c701bc67481c302c5074e3088b34838718fc307861119922cd42d090d6807f070c01f81c682c733546748573145e07c42d741178b660aaa03fc06f180601fc2ce863f1806184486b8b0080ff15f40f8843a80df067c03f81d30b62074c325819f0b920b7c08b8c85154a058c2d185430cf225a464187ad08ea01bc3879145023604ec8848b8882c71acc1ea411785be1674325811702c607742e085a30f52)) (q (ReplayFast.packedGroup 6 0x4743b9903f194209ce2b88146823b03cc1cc803d06ca0472079c399007a0d8c0798773207e1d62079c399007a0d8c00183650efe15d42b9814724960b4c24380f30b3e0f5a0e7c60f0c2209cc0c889cd16221e0c58140bda0ba17a2001c0bd253e0e54357803d039e0b0c1a880028587073c01e83630f56114492584f904be1d5c24d426f82a634020e7c03d06ca0d8c228827922fa1844381830a832f158414441918c1e184458d411d823a32d20b0c7b31d8504763088b22817b0b8c1cc827b0ebd021620a8320807b02f40428089007a08cc161403d807a19c404280bd0112065c138801910061b9a066c61506521252042c0bd019a0214119878f09d502161cc803d072a02f433581470ce20e740668161238e02040428191085e15441db811d08ba119415b847120c9064627990bd112e02ca0b0c03d019a02f4335811d0cbe0e641ca83b7028e0e742a8819109e60e741ca864102c211a40e782e504620bfc37f41cf8c820c040e74191807a0e541cc83b7073a03343358551028e10bc137411d873200f41ca839d017a03343358551076e0e2c0c8808502c2034c08e8ffb0ecd064621781470e3a11ec27f81908717200c18ec4f30b1e0c4e0f780d285cf158c56742e5861e18d417282e702961d9c01980810bd90b0e82c831284df1c740b0c6f3219200c429140cd817a03344018160819b02f409d83ff007a19c4066813b0a7502f601e839d0ce20e2c05e84f122ae0b4c059809d0a3d02f618e826f07fe0e2c05e803d073a13cc16191c7009e156a161c26f07fe0e2c2798803007a0e7418e80bd0b560b0c85f83f5086a007411885ed8496098628f8260863b09bc1c5803d0ce2200c18e446388c6294a1ffc2330bda18d4187438b87160ffa283c5070a450ffe05e81cb07fe10bc856823306250ffe01e80bd04de19c41ff80cd819a0c721ffc233085a1d4205ec0bd07171cf401e4329a5664a0401883ff23c902f685a866b01790136026825b0a8502f63ae8399007a0e541db839d028e154419484f3017a1bcc1c54329828e15441db8329208e0ade04183350bfe0ada3aec26f007a19c429d426f807a09bc39ec3990ce21cda137c66b007a0c2413780590e7a1d4682c89ab01160c4a3a6c7ab0f6d1cf61378059007a0c2439e89ab01151cf61cc803d072a051c184831304d600c486486150f7109be01e83990ce21cdc01e826f03a20c244d59253062509be01e83090be20e543388399027a1cdc13784d7028e26ac04583130062431c2374737890e492a391c04f0115072e02790ab03950c763a88534832f04ec6bd831d032d13ee33884fa810f021c85581f50b8d1c7638e87228dff0a8c37f842e88cb41c4232906a8e4741942398e3284df09bc352471d88fe119471a47018e020eb41d38c368e032f6c1d28bec8dff10d4316814a8d5711b429c45b7a38e210c26a44a38e82098223cc60f14a111de7e481711ec5118e30889da8717118c1c5906508f241ba231d07108c641e20a5c14b094505563fb8155075a2f7c61d445b99da33bc2fd8ce880cf02140f78198807b00f42288066866b17fc3008d2281eb0cd418540dfa0ce03d4840846b20fd019e0338e3b01be019c044803d0df201b4018824b0a3e09a206fc067007a037c37f845b08830c2c1eb856f04f11046237830a87af1aac3078611166d0c2e3c9844081eb11dc2329088807b0c2c033803d0e45020e04180f51a490c2e335830b0c82428403383d7082216dc373c4f90e9a1a7a2dbc0670732051c2db841104f215bc35545b78732051c0338411085e0edc2a886110eba411a291c5d723c913a63208e7a890720248d083a5074e2f72208c13b08210f5e1188ed48627092c133430d8e3a0f5a07ac409081a3422041c40b081a33da033c39901ea019c35182310619019e033866b207e020c185c23323d9020e07a806709f2190433986172142165c041865f0616096c193430b8c820c4c18587ab0a4618d42414083810608c411284f90c821cdc30b90a1086e1cf2041c4f90dce020c38044978fb22d72233c61116c1115e52883038c22276207ac06708ce08941188411073203d404380f281eb19ac18180f508ad11b631987670941115e32083210942105422b87d5092d119e18582e50c6e019c1cc84e901eb033c079c1f50899019e03387cd01e603d430b446388c641aa1c5c46d08ce41a2186c2e3061a4812033c06705c64814351823107322014186c14102160e2a033c30d0732033c0fa83b70ffa1e5408e809900ce002c3e487bd1ece1f92186d2610b6e0c3431886670b6e0c4c186823109c208944028737051116de40285b704661b9c2f845b7900a1eac3db866b102620143d592890ffe16dc14490c90ac1204e1cc847b028d20462cf8e9a8823104418648058b3a1ffe32086728ffb047404b80991f76002c45787bc8e6f00bc2eb8141061a481431891e507f61cda3f9c61114a11fc62938a5082f705ec7e447df8ece0dda251c4a30c19115e20a8457092d1f663098d0c8fab0ffc8d147d196aa18446a047cd809a022c02583128ebb102c2068b368967135c1fb852e890712a4107447b8fa2122423e84831c8111be6d38dc90eb911a623787cd08d211ec837446fa0d238cc2379064895b12b42598f268fa31f4423f84771ca91f46722848521011f3671a84631c71) (q (ReplayFast.packedGroup 6 0xf4065848722ad032e3a68704810f001c01e8003069e02fc1cc87a507fe089411880870512051c12680d4800f032c09e8135007a033c3cd80030cba050405f82e1069e001c320832501a1033e00180bf007a1a241a78399019604d409e813b019e089407a40cb80060d3c3d282250462032a0a0c2330ba50486697852a821b08cc2e98641216a1744287841b08560434187863509c210ac2f740cd83960992042c4fb01a500f6066803d2256033401e80bf0109034603b81208107020c06841218dd618e4124846c81ff257c6a740f38c66175c2198538819b03341a7822a819b0d94042c007253e09e200ec01d0495001e00380bf0005003e05a80510229001e94f8085001e03cc00780ff240a0e5437c80070462089400182e10c8203343ef8077021618241c7400f810a003c003800301fe052c0348fd506120aca034c231024201a40a041218242093411880d48297021400780070462089400180ff0732033423680cf026a0822067c27302950336042800f000e000c33080ff0512190404380c386124282043c4f1046244b43388617039e147a042c1570a9e001c112823102ae000c07f80850186033c18486ae810b492c0ab80ff0006001c0438121001e08c4112839904b6032c09a8273010a03320abc0ff0006001c0438121001e198414480ff0006001c04381212496096c30a8326824308c411282e10732190432e87df068e0d0c2eb815b07b61312067d12d0ce21aaa043c007049a185c27f830d01a501a6170839903b5003e0038231044a000c07f80cf010e000c00380ff08a208c411283990242051c184813100d2052c8f283db001d051e8968671039e052c0ab8221214a0e041224121849a48d206ad12d0ce2185c0e784de810f000c03680070462089407f8087019f04ec065c46d0411030e2198f5709c6148a036c3990196030c1ed802f00da0ee2043c0ff0242021c37c86f501a5021e07f8121000e089411880cf01aa021a090c007049a048437c869a8243001c1288231044a033c090869f0821048694092b30a45035604480cd04d1033e7408507086d021e3308440800f000c17080ff0c821e94149867101aa001c043865d036204f409a8699028e048404b809d019e134404582e483630b8414987a50c8206c40e8865d0ce2095404e860706ee1f0c8284087800e035400180ff0d461e941cc8087027a04d434a8273029603d6124852c810f001c06a8003052619c407f87a5073203d40d880870e9a16dc25184d4810f455c1338741010e135212ac67109a211643a0805122ae0a8a07ac0f5036313c442182e481eb1c143a6915704aa0c9a003c00301fe1e94170800701ea04f409a8db7061a01da07ac003000e035417080ff0d461e941cc83b91bea056c0a080191356034a003c00301fe1e9400381350732035417086a301ea09241dc86bc81eb000c07f87a5000e04d409e839901aa09cc03b82930ce21a8c23680331f22479205dc9990d69001e06a800301fe1e943d58757000e012c13382e5250206c407a4007800603fc3d280d50d46074413f80bb0dba098430a800722e9098600180ff0f4a03540a081090d460e648c3800301fe1e9406a87ab25021d5c33082890363125412a861681ab000c149867101fe1e9417086a301aa04ec09880c30362084e0e780770296092410984f30ce2182c4d580b2839f00ac04e80cf247a3a94059414b80ee052c01940c381aa0b841cc86410196030c1ed82490c3506c607f86a30c820e6400182e10f4a0a4c33880d5027604c40d8826104920abc0e7426181fe1a8c320839900060b843d282930ce2035409d813104c10b9630a826a84c309fc0d88260855f1854131426181761b740e78615000e1b44157830a839f16d42df41b182d601dc0e7862f0362129c01982490772091435f826083ff00cc25381fe8587184452f427387b61d9c0af922c84134a5c89641db82b60ee46fa41cf869609248e14147883210043e3918d08b104762e585f881ff0d3c00140fb8c2245d2079c3950565000e94f80fb073203cc001803d06ca0d8c0058773207e09cc24140fb8732000c2a880f38732000c01e836306ca190407980fb01fe0e743b9903f214204748b18d2c823b40fc0a38209023a149c0e785711835073e0e789b6823b294461681cf15c503fe07d803d06ca03fc6a7803d06ca119a07fc03d06ca03ec07f8c2d0c222c2207fc0ff01e600f400180fb06ca04740e78a670c222b8a0e7c651058504762038c7281ff00f41b1836508ae03ee001803d06c60d941cc80fb0ee640fc2c081470aea1c0c2b787d281f70e640798003007a0d8c08e80fb185e27fc6198a9106f23fe207dc0fb08c6073c07f861114d103fe0ef80ff03b617ec2b6819d034634ec80d8d46839f136c172845481f7284c63c8c75154617ec07d411d8006423c079803d06c604740e7885905fe0b740ef872e85ff0b0c54641cf873200f41b28363000603cc08e908f0c82058c0e782c30d620bfc2fd8f0685ff15d42b98147159a0b962ce87368587077c16e41cf839e269a0b1c1632141047608e89f517c62a0c5f281df0bf60a8208ec11d05860b940ee81df153e17ec3d485a3057a183c54a42e5854205242b685730bf6168c630816518d10b0e54e81df1fa504764e38611141903ce001803d06c60d941cc80f3143a) (ReplayFast.packedGroup 6 0xa8c30982210462197431f86af006a0e7c6ab82e90d7612ca118cd830236036c342823122121c3484d86af02ca00d42d18d7716b508c60bb8b0684432bdc0bbc0350d5d045e17482fe8083010430982a3046205dc11081170c26036c34282a30516349c5ad8d430ade04a4343850519d231d4100878b087d0a2e36e80db0d0a19148f187990f421b5438787210eb61da439d83eb05160b841eb428b8dba036c342856f025244cc7ee8621097612c40e481dd055e1a1c636828b18950abe0a9830b05171e242bf42218dba1a1406d8af70d0e2f3c16a8b8282ef1b7406d868514f61ac401a8687153a2b941d286451e021bbc34740418546184c14582bf044200d406d8685016a1984343804102ee3ed4386870f235e1cd417d86f7055e317a17dc661182e0abe2b7903f007d05de5db8b7117060e8c1578bc505f605dc2d181dd206615bc5cf42af9cf60f8c1db8d6e808314f41808129182e317c1578d1d03460104693430196e214f45c182af178a068c5e780418082473a110c0db0d0a0884583870d21363d745ad42bf81b61a14358903f157217fc57042af807239ea145c0db0d0a0abc15f83010252394c583828b0d0e44cc16d8be28603036c34283d7182e00d432586630f321e84390873b0dee0b863438c5e857f036c3428b7115ee192c01a86630f321e84390873b0dee1a1c5c142af81b61a1454686b10c9600d433187990f421c8439d86f70d0e2a72118c6dd05461a1406d82af057e1a1c170823108a90b865c189ed03be01d45e742bf8d0a0752157c9bb0ae62b2a151c1910c7e167415180350ce50a8e05a868501b61a020c8c0b50d0a036c0c84267806a0e7a0c8cc9d0ade184c642903f1641030e0618d8281b7000c06d82af0c1e1a140c8800f017506465d8859d0c7e1b7405a86e10322198c3cc87970e1e3164132c2bf23b906463248673006a33fa06dc2af0c1e099c36e80b50c220a8c132800f04c2064406d81dd089a2c9c2b481cb1671036e8f187a10e761e5c84d87990e1e1b5415083c70752036c2ce8d7b1c9e2ce48428b3a84cb183c15782a30dba478c3d0873b0f2e426c3cc87210e1e167431f80b504ca0b843398035032a314c2b4903f1889036e08d82fd0392086c06d831685c3478c3cc870f0f2e19145c58c371dee0afe8e9811b0bbe49a428087e08547184436e80b50546003c16142af8006183c34282af017640fc664856f19f10abe30782670dba1a1432291e30c221e64387875b055e0ba417082be85ff181481484ca85c30b8434383d705cb04a417e85e51fb90b863438260857f02d45538a5f0c0a132c1d082bb0d1d0abe36e91e30f421cec3cc87210e1e184430780b50546099415791e30f321d6c387903f05aa2dec62882bf1fd50b561d2909c857f1d3c62242af991a2e2c7978c3684cb18440c8826515dd0a8e8f187a10e761e643878aa7152a29cc8fb91f31e02474c07186c2852730e43438b1c84eb2a1c0948c0a84e741545d440b781c602da133c0b504ce17ec30782699a1e18042fd800319262eb46078cc5207e214410c80e684cf02d413386871332478c3cb909b03223d740684267816a000c133860f04d109be5c58b6914e62dec0f68ba884d32ec46088c97158a316432582d90746207c3d381b92265099e05a860f0e024272132c3eb162104ee0018bac814308640508e98826f15ec8c041358b3a0eac6bd813f004e10ea05ac0b5251a1a141688265076604d49258267026e04ec2de4267857e072c05e85b482770b4409d83a10dba42744cc413783e20d4c09b925902ea02040a2413585a2492c34280b5251a09941688267026a16741d58d7b0e3204fc3fc802701a5099e05a83530dba4a34342814304ce3d7c78f4267816a4a3413283530dba099c0a18ff50bba3c7a133c0b504ca4a34130426586a64ac41cd81f909690986308860f15dd02d616880b52562392481f82c5048e1c4212ac535060e14cc7ab813e84a3198422d86010be506d61ac81b48493176413a4175805e1ba2011c515004502d616880b503f607c43388175048b16c42e340b585a2000c342924b03aa1c6409a401b98be1594633400f816a03d4007801b003e01ac119863503661cb2119c4a9002508c61798f5f1dee28342b98c5e84570e1426c42258596492a110cb4915ee29949388b0684273ed45e74209a0aa0ce20edc4f9002a0b5430b41d587ae15cc4c841d184de184488e41cf89f2165c44141cb8b3a07540a341b1849209d20bfcc990f421cec3cc87210e1e05fc68d41959f9a13048f9417f97662b1c1f58c5a82af0d4c29f414f85a204ea09ad1790c2604d20a5c5bb0c2d05062888d7b060e05020a3cd83075614440a0c07b0d9a04fa09ec355109504ee0f8817e826f07c40ac8194826b1e142ba8544826304a44559270822b07cc069410d872e09ec0a740f5816a015408a40d583fe138c19d83830b25034630786111605033e2cb8590819733dc0508b4a80db01b45a740c385c236dc2ec8320817f192c16f8690810f1424875406d8c22196a034c9d50ada2d3a01ec5bb0a41000e9558002800f137c85f4003807a114400180870cba001c1a780bf007a01b408680690361021e01e8641010e030c0438007007a000c05f82e1069e0a4c3428671019604c409b82128197001c3428003052619c40438399017e))))) (q (q (q (ReplayFast.packedGroup 6 0xbf408d812919960a141fe8cbe850b184c3028b2a84eb09bc073844884e707b48958cdc84df0854064868519b104ae3da83a504de19da064ccdb19be04ac62480c904d233748958bff1eba09be3d98245156d09a61d285fb213903260958c4905b6176c66f87b519b632041348cdd007e17ec3318f350c221e6410a8b2b06a61c841cd91d101924ac2134c611165609961b586c4825724a43088b2b058e0cac307812b197d094e03f8686849f0e840c2424980062e6a122c73b0e2a1c9c1f542318cc6478c118423399de32241d28c4c8463191c67640eba5160e6c07542038406000c11d42218432000c5b941d983b211ba109cd1913b1084608a81fc841300ec13c41fd86a60b441f08671048907b636e909c83cf25bc4ad8565132906f61d0853e8377353c07f83e518e506ce0fe82b5050903ae07586ca836333ac2b18d28834f1a84000400d882e00343f041a588461a920c9c59d032506565728bcf0252349a052cd2902522b9a04ccb4b0252299a04bc0970032026c0148099014621a411d81bd1df23b64052837507a23bfa0c8c2cf01a505568588ba2828f0bac0aa4135800604d40a3418585d218120bfc5d706210556111824e829b015c11d413985d60612040c2e903610176040805c81b710342058c8c81630064015843524790176058813908520172043c23b040647aa037c00300dd021620285e680df02142be808502fe034406d814d056600d4847859f034a054c3318087010a053484786630f2e426c3cc8721056600d40a9859f034a176c0378191032a069c2b4815518d6094c56b41a78ad2308a0cad08502aa42720c8d08f0cc61e8439d879721361e64390870f029a06440ca8f5d0ad234c20cac265187906460ca8bf2810f1e5c84d87990e42423c0c881a7010e06cc7ae81ed170d06ce5ba8b6306f62db20bfd08f010a053406d859f034a38ac0bf41a783ce2e520d2c39704f61b24315904082ff06940a686630bb601bc2b7856902fd06960a6808501b6176c01a90a10c56069c0d2806e834f09ec82041a5810a053427980db006a428416386630f321c8438783b70ade120c84e8d9b1b12465c46191ac832b30a45f083eb151506463cb909b17922dbc7ae8b8e82a7200c0a4412b815e034a06dc0db0c8a192c09540db810a036c06880db02a6021433186110f321e5c57d8b0b16be1c3c88482d90b96046c34585010ec9054e0a691e30f2e426c3088153059206a20a9c19102a62c020c8c569163e3d7458240db81b6198c3cc870f0c222d345348afb24e22c2a06dc0db0109054e7ae8b18829b0a7c04240b7907202da0a4c59b094a034c26f86ec82770a7408a80b7077a4a2a043ca6d14d629e453e8a7705be021a095c6111615036e0d480d58b461aca068c41f041102fe2528013022218cc0a640b784f6252c06940b5894a17a2042c003010900be171872d046600bc0d940858c1e021405a85fb04d102d638f80858c1e021401d82150ea60344607803b042a07a47fc82db0f322f6c387839705fa1abc13a40858c1e02142fd8bac810b183c0428b690c96198c3cc877b007608545d685cb04c2179c81f84050f321c845cb840d174e21542ce86c904de15e413940858c1e00ec10a813b0bf63fe42e582610aae2e9c3cc877b0bce10342678b9680d3015c022d211027d01063728d848077000c007868501b62eac01d800f0d0a036c685403b816a1a1406d800f19222b040228c0d0dba478c3cc8797025a1b5484d8c55008233ec2b28cf30d0e2cf401d8211039207742268569198500ee35786851292048c51a803b210a3402020c685008a303436e91e3025a315417487a10e761e64387864500820bf403482ff167901a636e82910d1e0f1c1d081df034e28d2022c12b074e046c094804119e633ec7278d010b4e43c40dc81488083046c0948d8319e5006e1778248801f000c342801b0d0e02ec00786dd23c61e5c84d801b0082184c06d86850d0e355c5a781bb0d5e01a401d908502a500ee2ce85130d4e415418380d5010a1b9200dc68501b6006c63a80410dba036c342803b15ca2f3c69b82db0c9244cc331811b0f32393c3f087210ed2350c2808633034616141bf849d04da183201dc0db0d0a12ba00dc6450dba198c3d0873b0f2e426c02086130076006c2ce81950d0a036c63381a90b46169c95180bd18d9006e36e80410c2600ec06d868505aa006a01dc6dd01b602d43428aad194e2c845c88687196e30fc16d86492266198c2b2811b0f3232743b48e4f0fc232ac28081a4801f000c0074015a1361c5c01d400f84421a1406d81910082184c00a800f1aae2d3c35782710ad20c2a00ac045016e005434286af04e2094205bc045002a1a1406d80bf016d04b63cc87a10e1e1c8439d83ea817f1abc09684f900de17fc2b48d32816f3084357856904e2300a022c68501b61d2402280b7185e1a1406d87490cc61e64390870f18ea0e8c227881f0372084a05bc59d0d0a24cc15084c10f510116292868501b629ec54686b1057e003c33187531ca62a743d08045074602fc39d881f016e0f0a110c68501b6010430981bb207e16f20ddc0db0d0a0f5c2b28b4e832302d434280db0c262ab40dd8b210322003c00189130d5e088413884dd00dd08865c88c3f1ca6046c7278cab03460fa43d340418006010434280b501b6) (ReplayFast.packedGroup 6 0xe3a0bec4a5036213cc0be41b1896a03b427b86168333123c38340138ba2004c114823915aa129c01941978d32072a0c8c191225627720c8c9f30cca27a432b92350576043c16889e082930e841d383a513ba06144ef41458ae6349a018c6470b1617e200fc031003e08ea098c2bb1f5104861d281ec821f0e9c7d4410d8b3e00ea081c3f50d6e438a077c6310ccd03864b585c48197050c09f810f0a650306001813e816b35cc33940a580062eda050c6dd0f5101e62498dd080e3493438690f7235e142c03c85cc80c314140948ede80b701840018bd116ba028465c8ae700b60294038809fa0ee072436b86d921da1ce408682fc80e307745ae86130b56343202dcb5d016a016a030c0a1197201841d080711aa20e9c070407180c2028465c8c77074a3542030c0ef1a522b9c03880a100c226746a880cb0b46034c1dd867b059a0ba43d6832b0e5a1b5404f80af033a34340e386ad0c1e046c5e880c11a95032e03883970196352c31e90a1005613fc30a868520060caa065c02b09e62a62038c0ef1a522b9c0388c77133a032c926870d235e46dc0d18d450b2e073c69c856714aa0c4c6c640ef80c2028431f859d0d920ee2030d03f00c234a431f859d0d9203bc0318bd081df31dc57380ef0e1a477408d8d831a72117472787e11a8a140428b81a3036e46dc7d687250a823c42077d09b235e46dc0ce81a31a8a1ae42d1867b1aa1018681f8ceb15ce14940018bd10252032c63b80ef0c7a363c6b78061028606343db90c90e3903be1cb8e7b214235146868505081204c4070c1851861032e292924d0e1a46bc8db819d0346351480d81b11a71028605080cb18ee03840018bd1012e30c46a8865107420b2c1cd827b054a085483e40eb85960e6c7db80d301de0ae2070c0e101420b2c065836118ed03867db80a081bf06bc0ff40cb814210e406540b98596173405c91b68197032c6a2809718622b9c0d18d510ca20eb46f991ce819702846a5899d02922a6205cc3a104da03aa05ac0b90d8e3432050cb5d00b62d743ec80b5014234e205ac497055602d46a2863d00062f445738a550246125c2cf80651e0634a463b8505248e130410040b580062f445738b5d012e30c42cb80b5203616cc71f819d201a34344ba8a54816b18f42cb8f0318ee000c5e88097186234e40658a55092e1d2c05a81b081972b9c443870d0e2e0c7c1d68d508173184c5ae40a1a076108421381b080e3000c5e8405b8c22352a015c0030b1a16fc050866100e2165c19886b30b8a00ac04e90e3017100ae02d861700561acc050803b00e240ec864801f058e021a02dc6170b1a00ac35980a10076198403883310b8a40ec08180b88057171435980a1007601c4330833100b610c401583f30b1a02e6189903d032d028605080b90c2e096433540b98142085403885bf0b2e0cc435980cb0bb6020c06f80e11586340c05c8cf681c3183c06540df81961acc4d840cb814201c42df859706621acc2e281dd01962f3453f8bc7175e2eec5d185050812037c745822f15f1037e198889b0b8a0c4c24740cb8662028410a80710b7e165c35985c501be0384065848f032204a456184091575032e050821506621acc2e281dd01961acc03880a1042a17140ee8121198e2aec17e87130db21fb41178b3282431acc07085c5081225442b88313146d038605080710b7e165c19885c503ba051468f8add19c604a407087610a5604842b8850114961cac0f88c27195e3abc6a441458662028435985c5028a123c0cc812910620c4a0ccc48f032325941894145842a07740708761243e032e56782fd0e261b640e4822f0195038610a830481bf020c5718d411a4a02e628281291075028634285c50c2e1fbc16880a11c7607d2050c5bf0d66171430b82c7017201c4198842f0b2e028487181450a3d028606f85f11746339c6638abb1666020c05040718d6616fc2cb81990b8a10140c881ef01c200ec19881dd207e38ec069883112a2226c4b2898910d204a403841998de206420a2c019004e20c44a8889b12ca051409484ac8323171492582d305a207d2070d24b0fde47a4198825b04b2034c36e802711ba38c483190611d7e03820b6c1851705057e4f6814f8c1e279209ac64708a63fe2051c6111385025e1a9809701a607e427f81f30fd1025e0518003076600a400c80270056143c09f82d111ce08ec89584cf10061d9c219803b0c6614dc41888f5103a025a051c13507420d4c00183b321aa0b140f8814f05a2143c014801904763d1c401816b007623d4051883113121b7c44d414f83e207f209ac135029e0d4c108809b004e02740af922d0c1904d60b68135032105b61a9815903e205b40cc4135800600a41a9853f0a1e006411d80271e9a04d440e813f10723bf401d80a28133026457c410d85220f1a07ac66923b900462e8827b0be2043400880f482571d6c38782e4819309240958c81019233644948cdf156e09bc16886850c2e416410a823517fe100c3868715213646bc3d0827307260ec41b58cdd0e3e478a139c7b518920eb48e7867d033a068c2d18cd70ba21ae473c42358256320416880c919b2185c1378685046a463482c8b2b07660d4c13f86dd092109be064843919b104ae66f812b189209bc0738bff05d21ed40648cd904e60e8413a8cdd0dba2adc33187990e1e)) (q (ReplayFast.packedGroup 6 0x167492f83cb0fc20db485485c103c60f9a097c02f0122025428585830b0a258c2d185010a1216744bb82c102ca04bc39581f4835f001c13c419b8c26253a0bfc36f1f4105d645483a5114903b604680d3062a024404983c91f2e120407480ed065e0cb4223415b8c1e25120a0c60f1101049630788d88227142c4ac40fd9222183c48040f79b1a13e429040cb81be1f9a017c7eb005d02de048808f0d5a071c09280a2805f00bc433861101be264a017c82f011e024c1cd855712c6032c39280f711e602dc13d802f1cf619040d88d63113206bc45c81291ad500be4a7882f0122025404789870a161dbc36d86ad113200bc2e8860f132503de1cd8091011e024c1b9897b06fa0dfc44c83a105be19044638e7b069a104c00283df07b247a414b8e7e819720bc0488095011e1b643b686ad0a1622642748986813b1cfc4bd409b8c1e253a03dc00311310046048808f0d5a1b4c8d7897b11e6001c4a7860f0022264a02ac60f20a501363078c8e803b059c04b84cf05a2185c276804d09fe022c00e8262807b0164001802d027d009e001802705d60bb46c1803d00aa027401983fb0cfe04fa02ac003004e18d417582ed1b0600f4288860d013600cc26b83f31fbe04fa01ecd8300a200d40894027807a36dc2eb85d10bb2000c32e80350c7e371c013815b00f616540198055022501ee154850c804f00f42888dc71b6e1744001865d006a18fc0bf8027084a0aa4054403d8cba000c6db85d90bae01ec16380350a2218fc40683d3007901ee01684d6807b203403d83410b9204fa013c02d1b06056c28e86cf0cba157474080270b3e00f46c6402d81ee032c0018143083e009c27e8665005a40fc6c2820881ef032c00181430a620502065c17505da42cc0ad80270196093432e9293091a122c0da848101fa034a065c35902b6009c32e929307de066c06980f704d5012e29d804b019507e60fc807b219107e60dc814283e71ee434b847a839f183c67c41bb9a6a06ec6a040c9806e15b406441b98a2209da0a7d1b703724772071c14f0fd6000c500814f01c6284c05180df141a13e4895802b13ea168c81f90df0432271a071c0e30006028c308800b029d06b692584f90cd6097c193415780060dc20a7c0df141a1b740d687972136055c5048a13142218444e3814f02a6421450541ad9426478c508415781c6000c5098a1102ae478c3cc80a3135a01bc0958a07032e053a0abc5fb141d052617b861d02631b7433140e381be2832065c0cb0a75002e01b800b0cca27444eb845d0bfa110c82d912b06d6276c4e489c513a2194c1d3813109e62612005c00b0b3a176c12182f300eb255412a400b8bb60bcc01b8265048610bc89582c70cca185c27f800b0ce2117423780490226022a005c5db085e00dc3aa81430c761b2400583b720d63c842fe81ac806f03ac2aa8037142a0e640518a2f00ea28b436e806f02fa478c50187991e6a1c8410a815680eb00dc1328a14806f000c2aa803700ea28b451780e3140612641cb881081c7028c1d291d30e1a426c7618a2a806f01d451683bf145e1f3c10a80030146086410b89cb0d0e44ac501800b13f20b6c32882dd006e3ea4071845f232901d636e81cf029228bc8f187a10e76085430889cb0d0e280c03a91f711823c020e7ca2f0006028c3088f350ea6272c50189f9035706ac0c240118a1e004205bc557016d02062ec808083931d9c06941b3879e072209cc359027103ce2e880f282bb118415b415185d2004c0ae40eb81be03560a881b318960354642839301d62044185415181d633a467381510e2a1e848f1857d0615054606a8c8507322e7c0e78c0305b205443ed82f8839f03540e78c8481ab33a40f980d503f2339c36e81a883f307e41c341fd8dba478a0fcc1f90b4603ac597869d02a206cc6258ce908a20af45cf87db03ba3aba0fccce901d62cbc7d782910006437c5cf415183e607e46018151190a18fc0b18ce883f307e48958ce683f306cc62586dd03e6001c6708ce923c61e5c84d8451032e421406441f381d60c2a0a8c0eb0366312c836830a81d724bc0d98c4b02a203ac642415182a2300c0d98c4b19d2000c1298b9e83af13241564151a25605420e7c1b30766312a0a8c1b318960ba467385f502a106ce0d981cf19d22ae40eb8c85074a103c51490d5180633a40eb8c85157209142f541d78fd6073e6748ce70c8a1b743318f351dee1e8410a8ab9007609140918c85055628a20abd2b104da112c1d08156826304c430b41b380062e7a0d5c6dd240d054636e909d19d1041e1a986c481b3068c06c8e0c806f3d743d68721089e075c84887af0e360e9c087926505ba0c8c0718037020e06cc37d86fd0b5a16a48b891610356077c0a84011802600420e4c5a10f3906de2cb8e9a8323084465a4181a0ee07220afc1b71611003e255800e829f183c50241498006028e0a480a301be27b2051c0a3032227c20a4c0df02bd04562ce81808147028c4f9811513c205240e787a90542168c0ee82bd029d073e2fd89ee822b27cc36e87c5213a0e8408a928a82fb0ecc0374057884616741438057019505ae5258d1f0ae2338a08cc0031745037e06f850f0d3501c60d1807081bf143c28f40ad962a2d841d28b22800f05f42cd84a502d6087408c80df01a602b400341b7844230b20d8c66f0c56) (q (ReplayFast.packedGroup 6 0xf3407284b880fb1dac009402f812202542c2897e80271c84046801300a600bc49f80cb11be02fc03e80df12b1032e4bd814080fb00bc00980530f421cec4ab81410ed21c3c048809500fa08547b882f6805f004c02987690daa024404a808f0a16032c031800301fa00ba077c00301dd032e04886d5011e000c065407d801a0014179807d022e01ba031c08d017e000c03180ef8e420014048809301dd03f6356882281972204356881680a7037c008c0530022014c308812501221b5404780ca80a71da43908005012202540498959128e142c4bf8007132e383447540138c1e014c00980fc8203184c42f40fd81221b540478613000620dc065c6ad0ff5004e25580b7042a004a05bc03b0019004e255870f0daa02dc00180130806032a009c7690e4200140468093112221bc0179091002621ca05bc4ab016e000c3908005011a0244049889102a203be4398e0d113d02de029809109561c8436a808f12f61ab4413808d02a2202a029c4ab0e421c3c04689590d0a0854309885300062214201897b1166054446f40118c22214a002c053001a00140fe8011132d014e006800501b9004636e8011227a10e43428095011e024c0778053016d03be14f801081bb3fe42e740b79d92182c756400580221e6406f80dd00061c8405b863f020216640028f0301ed0016390800d000a01ba05bc7210daa03bc07e80b711be25ec44240b7801a01bc39086d50122024c0318873100202dc308837d06aa06f441b40638e421b54048808f12f6018a07ec17d001903be048808f11222564356882681bb1e643b4800d0122025400180dd00fa0ecc037811312fd03763cc87210006037410a870f01de0ecc07b80fd0d5d03be006806f1176100c44840dd8ed21c8400680ef00fa03dc06e806e81ef354c448407d8ed21c840488095005e03dc4bd807c81bb003406e80fd8e420e6c002c611000903de3b4872111be25ec01740ef801a05f41c9800d012202544bf850b12b20376159803a8197024404788070d5a22ca04ec68510821da43878091012a085417b86130c4223642c2919f094a23a203ec50b11d100be0488095005d01ee46c81b311bd018e356880a805f2214285888c800b176c0068091012605f4420897b106e03741a6928d000a080c03e8f968023203c00888450c2200ba008c011000621e4049809100f639d44678007121a018c48285a10c7e1b2203dc00310f2037c4888219108a08540068687123a027487a81fc805f037c488401181be03f2006c00d005e03bc3e5800310f201ec00880cb0dae43b4443912b1151032e006802f01de1f2c0018879011e01ec0918091038d003600680cb01ee0496001883681ef032c006801101ee38ec3df40f78196003403d80110122023c0ef812303821b5c8768887225620f2077ce3b0021032e00880ef0c2238ec06540ef81de01ec0088091011e077c091861103821b5c87688872256037c45d40ef8006004471d80a30cca222c0d6856b10fd036634991f68137184406a407b801a1fec06f8611104d018e0488095011e39da006c063002200bc0488095011e00344c58833123a01ec4b3850b0a0a1dbc26386db03be1ab40e387f5113e046c1ce836701de225203dc00d1066018c4c58091012a023c0bb897d0a121614263876f03ba1b6c0e3811b0361003621c80110136018c0178091011e024c03d890d12fe03641ce8397111a23a41d28e0d081e1c943f186d921aa1ab41db8957001a05fa06cc063002220440ad407b8022026c31d8091012a023c049807b024a03dc307896d006a19cc2ce89590a1614143b780d9098e1b6c47581df0d5a071c3f38775025d03de01780f6824b0244751409d90f225ec467407b802200bc0488095013a24044088397006a01ec48587250eda161a04ec011005e0244047809303361dbc3b686db0e4e1ec40e281c71c1a077c08d8125072e027407185a721e243546bb8174824b0044048808f1022049446c87d70d5a405c440419b8122025428585870b06168c09280350d662502092c0110c7619cc408859d127d02761cb803511c9026e092876d01360272092c0631046024404a850b0b0e206c0bb8820813b201c017880f0f623d7204dc063104602743b6809a813b024404a850b0b0e206c01388208137004486a87bb005e203c39287130e72026c1748003030a0bfc40083a1042a43941e24063813a018c47c8397036e004204ec0631066018c008863b024a1664727811b013a492444f412580c60244047896703361c9436c86ad0249066e031897b024905060018884824b000c44f40f78c1e2442031c0110c7600bc048808f01ee203c2cb86c900c6233c43c897b0e4a1b643568141120903de00880f7072e06da07bc0f701be054c09288ea828341140e340f78122024c1d28e0d0e4a1b6407b878102a6050409740f781ee037c0a988270c1e205a07bc091011e103c3568439011a066c4ac859701ee054c05e419b85020044046859701ee38ec005412f81be224204dc02f0122024c4058e0d101d01ee01788cf120225ec2c08878802300444b1863f005e01ec4c38e7b0006026c433839f000e066a04dc07b130e037c4c981530135004603d898701be264c417800311320044308886680f720bc048808f0af204bc3b786db038e071408d81dd0362258c356807a8363) (ReplayFast.packedGroup 6 0x2462da86b28107037c01f8abd01aa005c3cc8003174a04ac66a893d0c1e332402184f300aa00da01fc0df01aa0cdc01f83970d5e334c06f8cef01aa020c0018ba3157604ac3d68011830a004402d4083823202546038cef0ca2024467182d90106334c282868b0e1a49c455d409581be03542e5805a810700fc041839701be156406a408381be0d2201fc0931666020c21c803e8107024c5998439010608cc6448cef00062e8c626805b157609140b0408380062e8c0498b33189a0244671893907360b2c09e855719a605540e180830b3e13cc1da40938126026a048c0910127176c0754091869210e406a81531b99023e03780d4803300a400c8834811b167c05884ef0b49021e0148019047501f67c286a480f71c0c6c187a280f3194c28140778c9a3b1202ac31324bd014e04b806e808f327c06f8c9d0b96014c02a8ca10bf6000c5c6804703d20b6416d8bef1872005c1cb87990ef6183c2f38c8d080a42842738627015e0722023c0551942037c64e806f01be32740018b8d042e086c10a8053207e31fc64f8055194217ec32382810b96240c18a80170f321e7c387877d15520a4c651909d026a17dc08f83af087a011a02ac05301be327464f8003207e090c5c68c7f085e036c71d814303ee17f4795405381be409a00bc6dd0262191c32491e31a76037c09886470dba478c6a680530c8e268c06f8d4d002e0152035c51b07f63f7a031c4d7008200ea029c1310c8e1b748f18ced0ade1844695802716bd01463c3803a808f011c1ab4005800a1aa2023c0050d05010e02180510dba000c11887990e1e011c10c805302ce01e48ee917d0d0e15cc623405382ce000c0e580c8808f000c0298167026d010e36e80630c22011c31f8051021a010a031c04700a718440294051842a0144308859d0c7e1b7402980438462010c3cc405382ce19840018aed004e152a021c70f02ce3fc48e9812300861b2452e4051842a011e36e800302ce01e411887991fe204da019c60f157d00c60019118805f04a41fc40178a3e455a009c01716ae004c3088d428027005c5ab801319ca40ec2108d04804304a417e80c72351005e009903f19c9004e0098a4d0aea15ac6a486651a61004e0098e3b1a91004e0098d43131a15bc2b48d211a621a141d582270839004e23085db002629348c185750ad634846a48d310cb2360c26b8115224a06e420c90c88027004c00b90d51a91005e4c6856f0ad2348469881390325004e71d806f1a910036692857101a900260068a1d0012037c528809702760c0a006c00d146e11e42e8800d146e184c70889d8801b004c071800d1496000c0518017137e1b1c0388a40802f295c00980e3001a292c00180a3074a26fc0d18e2313ee43c4109848f02ee291a009c0131482168431f86c913b21b1c3f94013937e003452580030146141409480df14a2184409589d90f5a016c2e5902d13fa061452b801187423b0a006c00d13b2184406f8a50801b054c004c0df0fe1001600680050f3204c432385ce800b000c009821500121a1c0028013042a1c84006868500de03da002c013042a004400480050e4200340fe81310c92005c4bd88f8802f2214013888a80270014387800d03fa04c4849889e8023025404887690a160024002800d016e018c0fe898a8013002400180110026184c0294011842a1a1400480110c1e0402009c0050e1e00340a488368013001400485cf01be003404686470cc617fc35d80d480130374006400580060024002883701be1844448400980fa03bc002c72105e625ec00280091082184404e80f68013002400282f300261c840108215002e090407b401780260014004872112f60034037802711ca005c20f856911a9005e390897b0b421da43878091012a07ac8418016804312ac390897b05e614943b4870f0ef6024404a82fd05ee046c30f862100f61b7407b85e7080a07ac00bc58511d10026002872112f60bcc46c86131082183c21c80f6800b004c3b4870f0122025403e8005002e008410a82fd05ee046c310806b0012184c2c289448013024404a80088043001405b4017800a01f40108685002e1844307884e8043101410a802101be005a010c70f05ee187c3bd86dd0bcd005e42f8613128d001603e82f30026023c0498005002e10a4213841f010e080c19e86dd1d59005e009870f000a085417e811b079a0bdc310808d0b4201f429c806b0a2e1b8c00b40058026168403e870f000a10a42f890830042129400bc7690122025400b40218b421c3c21490830ed2024404a87c700a201ac00bc02f0c2200262c2885a800b004c011808d0e1e004c05f807d000a00242d0808d002e09f42a64009811a02fc00b827d00660b6400480c50122025408d810b02120bf401891cd238e1d043058f83008e37b47cf816f004100c6046827d0066042c30583e6802f0b6430f808d002e01dc06583c9021600c40194077811a024404a80931f3a183408580768197023426185f1019600c4019810b01da0e42065c0fd0019005e30f85a1011a032c07284c30062005a07ec06f1175039604a80931fc60bd478640cb811e024c74982f5000100c600686dd003608f401885ce800b004c3cb909b0e1e023417c811b1732032c2508081000a003403788bb1eba265a065c0130e1e0be408d8764817f18dc16b82f90236)))) (q (q (ReplayFast.packedGroup 6 0x32b4024c7a10e761e6439091f323ee23048d34033800600ac447831d014500c6001803f01be1674015898114920c74000804f002e1e64387803b042a474c0e886c9009100ae001816700aa001401580310066034401d821500ae013c56c8bc5206a005a019c03100be00aa018c02b00aa00140018033006203442b98bb4806300c4019c055000a016403f80d1006501fe01580590ae62b2202cc02b00de015430880170f321c3c002857302460bf410a803b01a240fc5a3402b80aa001402c84f90cca16d401540598002004c001802f15ba32bc5e381df02461cc463780590b3e1b240474059843e020a02ac0010126016402a802f0aea32bc0ef808b024601fc2ce86c918de1cc4009409380aa15d4047c0df0fa1022e02a80030aea2f1a041c0df1a8101fe02a857502ce11840b5405f81be15cc68e405980aa15d456e40558cca01542b58ad280ab015402c805f00fe360c041407f80be0154230800302ce01fc041d12b002641cc2b58c1e80ff196489281f880bf00bc332856b194901662b886650ad6344a02ac0030cca15ac5df404f805e003c0378c248093037c636402f812e00ba021c001063100be06f87eb005e35043f5911f0fd6183c09d8d02805f012406f804300de309456c8d1d05b200bc2b7857d000a08940e840498086012406f806f184a2b6402787531ca60854091803b05562922027c1db000a17fc69f404981be1fac6a080490fd60e6c159821e80931fac88f404380061fac5e3806f007f037c5e2403785862b02007c31500de00dc01d8215001e000c5c88c910ea6184c5908cb30bfe00e6163924b000900de18a800f00de00dc6538565008e03442b48004806f0c54037800f155a192c0018b9105b200e40238129006d00e66c1811b006f15f4899400f801e0c540378037007602ec10a8003179e1d4c81f8250806f192c00180370f3200e201bc00f062a01bc5e7803715ca192c38787210806442410a811b032a1a1c02f83e918ea09440a79242806f0c54037800f16b600fc3cc87a10e1e1cec01b840305220f1c0ee85aa807f192c01cc57d0cc500de0018bce801f0e9c84e803701ce08540074037862a01bc01b8003179500de325810f074e186400285ff2139003e2be803a8003020c021803f001e00dc3378001055a0a9407484b4801f097401f4001807e471c01f8043009206340c3808b000a003c31d863f009e000402a8d7f1ac206fc173803880ab00fc0218049031a003c02a8187009e001431d863f0c82086403f8bba800300dc6b38d6d051e0002027c005007e18f4312863b0c7e19043148b59169602642068d710ac6013c873855f16a101260078043007e00dc31d863f0c820974024848f0126095c06680588117003c021803f0c7618fc32080f1031e0974869808b0092013c2478059806e19bc156866d0c7a18ec05a8d671ada35c400085e3051e2d62007c00f008600fc336866f0dba0fc402c833f000a025405a405989f20fc2007c00f006e052a007c63f0c82023c2d1800f0dba06a40938059001e001404ac5690071003e021803f0cda19bc04a8005001e06342b780b50c7a18fc19a400f807e00dc024825d001e024c6b680011ace095c6b482b1014d025627a8043012619b433780b4812700fc31f8641031a050a047c66d0b810166044803e808718f431d863f00b213e427980051b2a10bc0ae8d90807f00dc925803f000a010c2398485012613cc6d2403f800a010c244803f00b1010e002808f00863552047c0590c7a18fc0474093800a18f431f842f1b4d023e279842e810713e402c407f8ac600e202cc0370c2d015631e863b0c7e1f74692403f8cda19bc002803f0d2e015429e8059007202d202ac63d0c7e122c873404388fa357201fc48908fe368a01bc2d30c4e0722002c037000a30140478c8701be03540018ba10c222cc40028ced0c1e331403f8082800b001401bd12b007d00160028c09011e322c021803f00062e9402a8397157a313c0c4840f1c7600da02ac0050caa015406a85cb00062e9401f863b1d36183c66491030b422af4009806119a9023e3f5803e80ab10e40214005807e037c06a8043000644ac02a82430c1e24840028b9680ab010c01f8055058e37e410a863b011e1b2419584c90e15023e01f804304ca44ac5f580031712067c86d8ec280ab00fc06f80d500860154132808307a9015602a803f01be0354021912b0c1e020c4908005800a2fea041c03f22560b1c0418671011e0a9c123860b04c6134c1b780cc811f44ac1638df9053612fc306862d0bb2444c125871081070b1c6fc81d71d35015606f80d50086000c12180d68087037c06a81d301aa0154021803f0136211c8958b01000b0e9c16c864d0b963b0c07387ad0f5e1ecc10d82170bc21c3c3c6871b0eee1cec2fb9109020a47e41e283ed02d2151c0e6800480ab000c1af4043807e1fac0498b18807f037c01f808f01be035401f86dd0136025c041860f008600dc02a8a5d154a0274903818480ab037c01f80970106005c06a860f0f42000c04a80af09e60152057cb9718fa09146224055807e03540218037002e1e640018055013b00fc00b879721361b741ae909d0242168c3018c4506260af202ac0d511fe2e240958055008d025601f80df0136020c00b87990356000c06a8aed061604ac0038b29032e) (ReplayFast.packedGroup 6 0x16436e91e30f3200ac02980070d5e0e7401d8b7b042a015202cc02b0ed6001a015c06f000600ac00b879900e60854387805300b2183c5d391d30122314202cc053039d00ae03980530c1e01640158bb080b3005c3cc805900e6183c0408053005602440908b7a812306ac003402b8dba005c3cc82150c1e014c09587c10ae61014206802b136502060298b8b02562a9a039c05300750166083800680a7090c0034037842a0b1c368402d806a020a003c053000d006635c8012800f001c001839f0106000c307806f0076085400b87990e1e001c3088b3f04c1001e03782e90032001c32e80371b060eac26b802d027e016437c80c2806f00642ed81d5006e12ac00c84510c2201bc00b87a10e761e6438786d5096e020402389cf15e2077c17e80730789020609580458ae6028a01bc0190c2229842b989a8800f00640408037000e144c2ed803b2086000c02287e0806f000c0098611010201bc00b87990e1e00642ed8091012600ec10a82fd0c1e26440918036812703448bc40918c2201bc00b879721362bec8428af28103006407d407381220f1a00cc07300de005c3cb909b003200ec0408093000e004c3088b4d210a2d12049c5db002216aa040c06f003200ec40180810b85006630880930006006410a806f002e1e6436e860f00aa0c7457740938006176c0378359003e085400b87990e1e1dec36e80730c222bc417b83d70c3e179c20284f3253a139c8648005238e0cca039c00300e6098403780170f321d6c38786110c1e0b9452f40738b3e176c003856f000a363435980110b6901860da801180220d6403082e90e8e0e840f6801106b201841748747074204e400181f1002e1e8439d81dd078a2e5448f8073032600142b7804680e707c4008835900c20ba43a383a1002e1e6438786dd03ba20b408d82f905fa187410a9243007632dc55880d10256011a030c15906b207c40398ebb0b72000c133804e802307bc0f8806f001e22f4069400d802232d4049800d03e20b1403040118022024a030c5ab04f1015e0ef812303010046008899504f20c740064011812a01fc008859d1a49004604a8d4f014e2b8c02b8013013a1eb47e8823f00220184616409598e6015c00983bf1a9e2b8c04d81a316b202541488e2280af02a41df8d4f18e603fc04f8d350c9e2b8c0018bcd048a1ecc33c85a3015e033c0ce8056815f2b8c5e682450f660b6c280823f0c45027e1df80ff18e62b8c28c901b033a024c02bc09913ee4914692400d94a22b8c091800d0b3a02bc02b8c7300c632d40ef807f013e2d6202bc0130b3a048c8ee81a3248e1c3438981df235e1b6465a85cd00ae071a057c00d14a22b8c09189951a9e02a463991dd0e1a1c3c2c48735185a0c6c0c8400d94a22b8c0918d25001a353c2cb80a918e647742b3870d0e261c3c69a91af0db21cd480d831b033a32d42e686ad00af015c1468b588153165c03f81ae801b29441798013015231cc5718123001a010c2cf84f316b2018c65a81df20ee023c0cc400d94a209e481f800c81533494571812323ba10fc0d181e50e1a077465a800d235e0d1405c8278814f0e841d38185185902761cb870f0d0e1abc10a8ea91a49026e1b9801315c606ec65a83a502ee34940d18093013304a44fb409581b20f72049c003179902461e081a0811f47642e3404d809a037c653861104862c7a026c0df009a329a000c00103b1022e00080a8810b000410740838002428203fc0010d9101ee000818280c70004781405f8002082a02cc00107ed015e00090d6809f00043394049800218e201fc0df006701bc018c031001e00140198569184100ce6178033000a05942d18c2b0bfe06a2019c031000a003c2b78c16806300cc018806f000a15d403d89fb0236394c2ff8a4e80670aac1cc803f06d200c403780050076085400f80410ad215bc01980491842135c60b4049800a100c38a87a123c611c423e90c9209d00ce1cc803f0076007c0378005006614bc69b403f8736155c0378005059607ec38140338ade349a018c06f0732001401885750ad215bc0518bc1176e0aac031403185a20e64002839b0aea07ec051402fa3a60b6c024402ba53a0012010c00102c5004e01580211c76004c047402b802600ac06f8d410c1e090c681402b9c760086015802101be2922010c6110056000c05180130012274c81f800a8027004c02780df0dba00cc018803b042a008468e860f19e1004e0008031007e00cc01780170026013c09680df0f321b5436e859f00ae3474636812900421b245a985ab052a127a02bc001002e1e64308812b168e1b2462e404f8002037c01f802f00262b64308860f14c62afc2cf86c915b609a454d402f802e1e6436e8033006200bc5558047025600844c18caa807f037c0274033800600fc001802f171e004c03780170f2e1e84308860f21361cec57a8ba909e6167c0218b8123e6401c7e64031800600c403780170dba1e64019803b042a446402ac70f0ef63fc417b811b0c3e02141e5403380aa00cc40185c280670004018806f005e005c01986110f4216740158a191372274c36480e3048a004a02ac001006218442ce802b00aa015c36489d280af00a418e405580aa00c43088b1302ee024202ac033006201bc00b87990e1e477408d91d305b61e5c06387e10a0249a42e5802f0026)) (q (ReplayFast.packedGroup 6 0x2cc85f84fb011d007e06f80010c2240fc02a800f004601140258451002e04ac3d6897100260a0a007c02d00064404007401d83460262007c00f04ce020a00dc093102a034c166832b04f60e241788397071a0444055876300c612e2007c00f01be000404b80590042037c017400f800a02841d9800f003601240258055007e037c000812b0e6a00740ac806701a50076174800903be0f1c1e282bb074237d42a1903c80370ecc024804b00aa0d6400481df01be00040958735078e0aec06f923500f90046037812900ad001606f801d0cca00f40bb800501be360c008800300d1004600280df1b061674106814d040a00a426b8207003a010400f866502660eac1018405042a0004288860d0116432425e805b0c8603842e585a30bce466405240058cca037c000801d0a2205dc0028405013a49bc036400580f619940018005010a037c000802709ca05dc00885110b421e4420c85a50e12020c133801b047a017c02d86430b9604743bc85e6802301ec06f86650022020400080218c2201240108044800b0014042c02709ca44f2002c6650022055c00e800509ad009e03d84f3004e007403d87910b4235ec830818d1caa02548c29088804f029c33280090006007400881571b060eac09f8109004d01ee06f866500f501963078056804f3d840b981711c5a434c7e3401d8e521994068807a802302b42168d8300221b3c056401181820044099801c8023197428880af015a056436080110cfe01940138dc70206021200ec0af015a056436085110cba00440328027061a133400e8084815f02b428881a4815b449401380a98a9201f2053c0910fd60a7c04b40a58c2219d4022402f8002184401740a18006005a03dc17700f900f602d8007000100163358009000a42ac718809502f605e482d85bb1e3e111401e8164800b4184002807b1c610016830866b00121c8c07880a10b8a11dc002855320b50286830869720b600162358004812b11cc00240878ae2001203dc485000901ce2b5800480d7110c0024013894a004a031c4a7002501462cc80128087165c009401d80d601ea00bc01d002e018c018c60f0129005e018801702a6010c009805101220076007801c80a7037c000405180a2014c1d283e500e6099c06f8083010e000203cc07900c1027e307805c80db1844036409d8816001204dc1f30009025e06f807c812b10e40004093858e0e5c0218ffd0456185a048c29d0b623eda044c60f0075021e3078062801b1844000c001001900260008008810300040af407f800202b202dc00100b501f6000827880e700045e1406f800233da036c0011681018e0008bae80c3000467e405d8002325202bc001158501560008a6680a700045c9405180022e12025c001169501260008b22808b00045b0403f800221a201dc0011a2100e60008d2c806f000462b403380022c52018c00117a900be0008b0880570004574402380022d4200ec00115f1005e0008a7e801f000406f86110019001e2fe8004800300042a4803a8003001c06f80010006021a003c5770006000406f801f000e003c29780050ad2018a003c0030002037c007859d0e8608ec01486ba800340fc0078001007608bc00e80bd000e000401d822f001e00fc00b87990e1e05dc1168223042a000c009846d0b3a008c079811b05fa29ec5e0806d179d008e000800f0d5e015403e860c803b01fc2ce800e8003003c0688053004e0004117801d000a001c3d1401d801e014c0138001045e088c00780d1000a001c2b4896f0b850006007805301a2009c0028007003a1e8c000800f0046007402980d1004e0014003856912de051c2ea4001801e014c0688027000a1684001805d08520c1c025862f0c6e000200ec6c7001d00461748048801f003c21c8010801f00bc0088007001e00c451e400f806615cc322801d000e000c0238011001e2b2c60b81df0dba005c921824f005500ce0038144803b004401780070066007451e4033802200c62b78038803b007481f8353007d00be008843900ae00c40088045000e01440198017006e2ab40f6802f00c100de00b87990e1e004402281290ade0bf401b80048067004481f803280c30e840c28a9c80a3003c0038c2f0aca15bc69b8061000900c6008843900a200440038d270062015c0f683a1030a250a02bc2c50021014681f801181be001c008805100ae003c60b4057800e00446938b49002e2b2c001805100560ba43cc86d5193a011402b8a3d06b207b41d087470d3e16f2028c0970066004488083d6805f1e64387802e802301442b780050006004401d8b43253900462d58051000e198400881ef03ce034a028c0070006050c7af856f0ae60014028859f249644042434051800e00ec80781a6808b000c00380df014a011406f8007014a01442b7800480a3022406f8007014a000c4498565178213e4378827122aa020c028406d802e1e643b480070b4e028488783a1034605b2031c00700d901662cf80628057001c6938047176e00ac5654055853200ea029c0d1007d00ae0968c5e800f183c01580070ed6014c015800700aa155c01d82150dba325c61b8f350ee62e2a02ac05900aa00ac02980070ed6316202cc05900a601bc01d8475002d016602a800300a62ec202ac6dd0056478c3cb87a121361cec02a8fcd0b4647cc0ee82c080ab) (q (ReplayFast.packedGroup 5 0x140034001802e021c0058017001a18440098000800f008c01280068017006406f800f0026003400d801105b2002c529801f005a291400a87330b5d002e002800b004a349c2b38d368037001406f801b010e01cc0088d1480370014006801901be004c529801f1eba1eb4387852880330064002800f01be305c00989fb0022159c6104019800a003c00e8013001a00641408df909f2021c0004019805600a4308800f002627142b38b04802f004400b400d800a0062003c005000e2b42005c0050046159c013400980360016009800b0006167400285ab0011002e2ce8d8d000b00342ce85330a6a002c002859d0a6a0036317802a800b10540029281001a00bc0788020801b062c006402f8016034420a872909f23dea005c00521a6026c006818b01f20082000c00b000100b60538744805743cc00040298cb20002013c0a70099008e05380468043029c0fa401f814e286a00ec0071511006e00389b4803300043328001001a0dbc0518019002e021a00cc00714e9004e71d80008013002400040078002001c009853d1c76005c8af4007800238ec009853d000e005e0d68000800f000400181430026037c00b8007147a18440054007814e037c00780130a7a011c8398123182e117460c806b000e3cc200bc00300e6028a009c003000219940538001008e2ecc68d801700260d6c000401780021a340538001008e346c5d98013982641cc71d8a3880231994000400fa2560002006c66b0001002606f80748003037c00780030012000400b8011001e00240008089001a0024000801300c9003e00d80a8801b0004053809f0013090c0008611001200fc18e4009801e001400680230012003c06880728027003c0028245074a1ecc30780610c9e0f9433c80510b461dc400c40118c1e00da007c00f012e003c00d801f00260074140800f004200a434280010c1e01bc01d83a50006005c008812b004e1cc407a8735042e078422f91f680530084009801d001e085411780010c1e01bc01d80a1004f0e9416d82f702561c343d68043009e08fc01a807900b50086048800f0041004e048800f00260086018805c8027003c00986850041004e007821500ae00ac009801700ee016a010c06500010076048800f0036007400fc031006d0076007801d007600e430780130002005c038802a803b0074007801f00dd00760078003002e007400fc60f00a5007602e83a5003a015a009c60f000208dc342400f801e037c0008611011a004c02580870b560c4c004401381be020c046800f006a0c74144400f801e037c0008611207e008c00f80a700aa020c2cf8033008a13c403f83e50026) (ReplayFast.packedGroup 0 0x30032004c00680010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33859 : (runProg 6 (evenMask 217) (s33859,get4 s33859 0) p33859).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h78 h79 h84 h108 h112 h116 h117 h119 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u48 := (R u112 Z2454 112)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u55 := (R u119 Z2825 119)
  have u115 := (R u120 (R u119 (R u117 Z2852 117) 119) 120)
  have u127 := (R u120 (R u119 (R u117 Z2853 117) 119) 120)
  have u103 := (R u120 (R u119 (R u117 Z2854 117) 119) 120)
  have u87 := (R u120 (R u119 (R u117 Z2855 117) 119) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u128 := (R u126 (R u120 (R u112 Z3304 112) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33859 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4059 u78 78),Z7572,(R u1 Z4 1)⟩,⟨(R u65 Z840 65),Z4813,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),Z5446,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2680,Z6800,Z2680,Z2680⟩⟩,⟨⟨(R u84 Z181 84),Z4271,(R Z7810 u116 116),(R u84 Z181 84)⟩,⟨Z1076,(R (R Z4951 u78 78) u127 127),Z1076,Z1076⟩,⟨Z1834,Z5589,Z1834,Z1834⟩,⟨Z3318,(R Z6922 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z389 1),Z4427,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1320,Z5210,Z1320,Z1320⟩,⟨Z2083,Z5726,Z2083,Z2083⟩,⟨Z3545,Z7089,Z3545,Z3545⟩⟩,⟨⟨Z575,Z4628,Z575,Z575⟩,⟨Z1476,Z5332,Z1476,Z1476⟩,⟨(R (R Z2318 u46 46) u61 61),Z6318,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3789,Z7300,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4087 u78 78),(R Z7643 u28 28),(R u65 Z25 65)⟩,⟨(R Z888 u20 20),Z4838,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1750,Z5475,Z1750,Z1750⟩,⟨(R u57 Z2947 57),Z6833,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z267,Z4313,Z267,Z267⟩,⟨Z1119,(R Z4977 u78 78),Z1119,Z1119⟩,⟨(R Z1897 u53 53),Z5615,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3372,Z6964,Z3372,Z3372⟩⟩,⟨⟨Z450,Z4469,Z450,Z450⟩,⟨(R Z1363 u28 28),Z5241,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2128 121),(R Z5767 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3591,Z7137,Z3591,Z3591⟩⟩,⟨⟨Z606,(R (R Z4707 u115 115) u127 127),Z606,Z606⟩,⟨Z1553,(R Z5358 u115 115),Z1553,Z1553⟩,⟨(R u126 Z2391 126),Z6610,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3864,(R Z7353 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4199,Z7718,(R u1 Z41 1)⟩,⟨(R Z940 u20 20),Z4866,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1771,Z5519,Z1771,Z1771⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6858,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4351 u115 115),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1206 u56 56),(R Z5006 u78 78),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z1955,Z5655,Z1955,Z1955⟩,⟨Z3425,Z7010,Z3425,Z3425⟩⟩,⟨⟨(R Z488 u78 78),Z4519,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1388,Z5266,Z1388,Z1388⟩,⟨(R u44 Z2194 44),Z5826,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3633,Z7182,Z3633,Z3633⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4750 u78 78) u127 127),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1614,Z5384,Z1614,Z1614⟩,⟨(R (R u112 (R Z2503 u108 108) 112) u128 128),Z6739,(R (R u112 (R Z2503 u108 108) 112) u128 128),(R (R u112 (R Z2503 u108 108) 112) u128 128)⟩,⟨Z3984,Z7438,Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4232,(R (R Z7761 u28 28) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1017 84),(R Z4927 u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1818,(R Z5546 u115 115),Z1818,Z1818⟩,⟨Z3071,Z6889,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z341 7),Z4384,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1265 121),(R (R Z5042 u78 78) u115 115),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1995 7),Z5681,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3471,(R Z7058 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z543,Z4582,Z543,Z543⟩,⟨Z1432,(R Z5312 u127 127),Z1432,Z1432⟩,⟨(R Z2240 u108 108),Z6046,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3715,(R Z7252 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z772,Z4786,Z772,Z772⟩,⟨(R Z1658 u128 128),Z5423,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u54 Z2573 54),Z6766,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z4016,Z7505,Z4016,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4064 u78 78),Z7598,(R u1 Z12 1)⟩,⟨(R u65 Z849 65),Z4817,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1723,(R Z5453 u127 127),Z1723,Z1723⟩,⟨(R u119 (R u117 Z2758 117) 119),Z6809,(R u119 (R u117 Z2758 117) 119),(R u119 (R u117 Z2758 117) 119)⟩⟩,⟨⟨(R u84 Z187 84),Z4278,(R Z7825 u116 116),(R u84 Z187 84)⟩,⟨Z1082,(R Z4956 u78 78),Z1082,Z1082⟩,⟨(R u44 Z1838 44),Z5596,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z3323,Z6932,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z415 65),Z4434,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1331,Z5220,Z1331,Z1331⟩,⟨(R u57 Z2095 57),Z5741,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3550,(R Z7108 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z583,Z4644,Z583,Z583⟩,⟨(R Z1495 u125 125),Z5340,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2325,Z6498,Z2325,Z2325⟩,⟨Z3830,Z7313,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4100 u78 78),Z7661,(R u65 Z29 65)⟩,⟨Z897,Z4843,Z897,Z897⟩,⟨Z1756,(R Z5487 u127 127),Z1756,Z1756⟩,⟨(R u121 Z2952 121),(R Z6841 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z272,Z4319,Z272,Z272⟩,⟨(R Z1126 u118 118),(R Z4981 u78 78),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1919 u103 103),(R Z5624 u127 127),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z3378,Z6975,Z3378,Z3378⟩⟩,⟨⟨Z459,Z4480,Z459,Z459⟩,⟨Z1369,Z5248,Z1369,Z1369⟩,⟨(R u44 Z2151 44),(R Z5781 u115 115),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3608,Z7147,Z3608,Z3608⟩⟩,⟨⟨Z620,(R Z4734 u78 78),Z620,Z620⟩,⟨Z1562,Z5365,Z1562,Z1562⟩,⟨Z2415,(R Z6646 u116 116),Z2415,Z2415⟩,⟨Z3880,(R (R Z7360 u28 28) u116 116),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4206,(R Z7734 u28 28),(R u65 Z62 65)⟩,⟨(R u84 Z945 84),Z4877,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1779,Z5523,Z1779,Z1779⟩,⟨(R u57 Z3021 57),Z6864,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4364,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1222,(R Z5013 u78 78),Z1222,Z1222⟩,⟨Z1965,(R Z5662 u127 127),Z1965,Z1965⟩,⟨Z3443,(R Z7025 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z493,Z4532,Z493,Z493⟩,⟨Z1392,Z5271,Z1392,Z1392⟩,⟨Z2207,(R Z5837 u127 127),Z2207,Z2207⟩,⟨Z3647,Z7204,Z3647,Z3647⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4771,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1633,(R Z5396 u127 127),Z1633,Z1633⟩,⟨Z2507,Z6743,Z2507,Z2507⟩,⟨Z3996,(R (R Z7451 u28 28) u116 116),Z3996,Z3996⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4248,Z7771,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z4936 u78 78) u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1822,(R Z5554 u115 115),Z1822,Z1822⟩,⟨(R (R Z3120 u108 108) u128 128),Z6893,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4391,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1274 121),(R (R Z5056 u78 78) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2053 u56 56),(R Z5697 u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3491,Z7062,Z3491,Z3491⟩⟩,⟨⟨Z547,(R Z4588 u127 127),Z547,Z547⟩,⟨(R u84 Z1437 84),Z5316,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u44 Z2250 44),Z6118,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3735,(R Z7263 u116 116),Z3735,Z3735⟩⟩,⟨⟨(R Z782 u48 48),Z4790,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u1 Z1668 1),(R Z5430 u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2596,Z6770,Z2596,Z2596⟩,⟨Z4028,Z7515,Z4028,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4072 u78 78),Z7612,(R u1 Z16 1)⟩,⟨(R u65 Z856 65),Z4824,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1735,(R Z5463 u127 127),Z1735,Z1735⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6816 u116 116),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4291,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u54 Z1089 54),(R (R Z4965 u78 78) u127 127),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1857,Z5602,Z1857,Z1857⟩,⟨Z3339,Z6940,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z424 65),Z4447,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1339,Z5224,Z1339,Z1339⟩,⟨(R u121 Z2112 121),(R Z5752 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3566,Z7119,Z3566,Z3566⟩⟩,⟨⟨Z593,(R Z4676 u115 115),Z593,Z593⟩,⟨(R Z1499 u125 125),Z5346,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2344 u125 125),(R Z6538 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3839,Z7325,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4116 u78 78),(R Z7676 u116 116),(R u65 Z33 65)⟩,⟨(R u84 Z904 84),Z4849,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1760,(R Z5501 u115 115),Z1760,Z1760⟩,⟨(R u121 Z2957 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z292,Z4328,Z292,Z292⟩,⟨(R u7 Z1135 7),(R (R Z4990 u78 78) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u54 Z1930 54),(R Z5631 u127 127),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z3386,Z6986,Z3386,Z3386⟩⟩,⟨⟨Z469,(R Z4494 u115 115),Z469,Z469⟩,⟨Z1374,(R Z5253 u115 115),Z1374,Z1374⟩,⟨Z2180,(R Z5795 u127 127),Z2180,Z2180⟩,⟨Z3613,(R Z7156 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4739 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1574,(R Z5372 u127 127),Z1574,Z1574⟩,⟨(R Z2426 u48 48),Z6722,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3885,Z7370,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4212,(R Z7742 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z999 84),Z4892,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1789,Z5532,Z1789,Z1789⟩,⟨(R u57 Z3031 57),(R Z6872 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4372,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R Z5020 u78 78) u127 127),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R Z1974 u118 118),(R Z5667 u115 115),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3449,(R Z7043 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z515,Z4548,Z515,Z515⟩,⟨Z1423,Z5283,Z1423,Z1423⟩,⟨Z2232,(R (R Z5868 u115 115) u127 127),Z2232,Z2232⟩,⟨Z3670,Z7221,Z3670,Z3670⟩⟩,⟨⟨(R u7 Z714 7),Z4775,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1640,(R Z5410 u115 115),Z1640,Z1640⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6753,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z4002,(R Z7472 u116 116),Z4002,Z4002⟩⟩⟩,⟨⟨⟨Z141,Z4256,(R Z7780 u116 116),Z141⟩,⟨(R Z1046 u53 53),(R Z4940 u78 78),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u44 Z1826 44),(R Z5565 u127 127),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u126 Z3209 126),Z6898,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4404 u115 115),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1280 121),Z5198,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u120 Z2068 120),Z5709,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3503,(R Z7072 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u44 Z553 44),(R Z4603 u115 115),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1443,Z5321,Z1443,Z1443⟩,⟨(R u44 Z2257 44),Z6138,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3750,(R Z7276 u116 116),Z3750,Z3750⟩⟩,⟨⟨(R u112 Z803 112),Z4797,(R u112 Z803 112),(R u112 Z803 112)⟩,⟨Z1680,Z5434,Z1680,Z1680⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6783 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z4044,(R Z7525 u28 28),Z4044,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4082 u78 78),(R Z7621 u116 116),(R u65 Z20 65)⟩,⟨Z882,Z4830,Z882,Z882⟩,⟨Z1743,(R Z5468 u115 115),Z1743,Z1743⟩,⟨(R u57 Z2939 57),Z6822,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4307,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1107,(R Z4970 u78 78),Z1107,Z1107⟩,⟨(R (R Z1869 u108 108) u116 116),Z5608,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z3353,Z6951,Z3353,Z3353⟩⟩,⟨⟨Z436,Z4462,Z436,Z436⟩,⟨Z1355,Z5235,Z1355,Z1355⟩,⟨(R u121 Z2121 121),Z5759,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3574,(R Z7130 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R Z597 u108 108),(R Z4692 u127 127),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u126 Z1539 126),Z5353,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2380 126),Z6578,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3859,Z7334,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4192,Z7705,(R u1 Z37 1)⟩,⟨Z909,Z4859,Z909,Z909⟩,⟨Z1764,Z5511,Z1764,Z1764⟩,⟨(R (R u121 Z2964 121) u125 125),Z6851,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z297 u78 78),Z4340,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u7 Z1146 7),(R Z4996 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u54 Z1940 54),(R Z5645 u115 115),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z3413,(R (R Z6999 u28 28) u116 116),Z3413,Z3413⟩⟩,⟨⟨Z481,Z4508,Z481,Z481⟩,⟨Z1378,Z5259,Z1378,Z1378⟩,⟨Z2187,(R Z5809 u115 115),Z2187,Z2187⟩,⟨Z3618,Z7176,Z3618,Z3618⟩⟩,⟨⟨Z653,(R Z4743 u78 78),Z653,Z653⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R Z5377 u115 115),(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨(R u112 Z2484 112),Z6731,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨(R Z3974 u78 78),(R Z7386 u116 116),(R Z3974 u78 78),(R Z3974 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4220,(R Z7751 u28 28),(R u65 Z70 65)⟩,⟨(R u84 Z1007 84),(R Z4921 u78 78),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1813 u103 103),(R Z5541 u127 127),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u121 Z3047 121),Z6885,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4379,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1239 57),(R Z5030 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1984 7),Z5674,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3456,Z7054,Z3456,Z3456⟩⟩,⟨⟨Z529,Z4567,Z529,Z529⟩,⟨(R u84 Z1428 84),Z5301,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2236 u108 108),Z6006,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3696,Z7241,Z3696,Z3696⟩⟩,⟨⟨(R u7 Z722 7),Z4782,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1654 u128 128),Z5419,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6761,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z4008,(R Z7491 u28 28),Z4008,Z4008⟩⟩⟩,⟨⟨⟨Z163,Z4263,(R Z7789 u116 116),Z163⟩,⟨(R u117 Z1056 117),(R Z4944 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1830,(R (R Z5580 u115 115) u127 127),Z1830,Z1830⟩,⟨(R (R Z3234 u61 61) u64 64),Z6911,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4419 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5206,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u120 (R u112 Z2073 112) 120),(R Z5716 u127 127),(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨Z3519,Z7083,Z3519,Z3519⟩⟩,⟨⟨(R u44 Z561 44),Z4616,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5328,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2295,Z6262,Z2295,Z2295⟩,⟨Z3775,Z7295,Z3775,Z3775⟩⟩,⟨⟨(R u1 Z814 1),Z4801,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),(R Z5442 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2635 u55 55),(R Z6791 u116 116),(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨(R Z4054 u78 78),Z7546,(R Z4054 u78 78),(R Z4054 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4060 u78 78),Z7582,(R u1 Z5 1)⟩,⟨(R u65 Z843 65),Z4814,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),Z5448,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2691 u20 20) u56 56),Z6806,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u84 Z183 84),Z4274,Z7818,(R u84 Z183 84)⟩,⟨Z1077,(R Z4952 u78 78),Z1077,Z1077⟩,⟨(R u44 Z1835 44),Z5590,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z3319,Z6923,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z392 1),Z4429,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1322,Z5211,Z1322,Z1322⟩,⟨(R u57 Z2086 57),Z5730,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3546,Z7095,Z3546,Z3546⟩⟩,⟨⟨Z577,(R Z4631 u115 115),Z577,Z577⟩,⟨Z1481,Z5334,Z1481,Z1481⟩,⟨(R (R Z2319 u46 46) u61 61),Z6426,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3799,Z7301,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4091 u78 78),(R Z7646 u28 28),(R u65 Z26 65)⟩,⟨(R u84 Z891 84),Z4839,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1752,(R Z5480 u127 127),Z1752,Z1752⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6837 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z268,Z4314,Z268,Z268⟩,⟨Z1123,(R (R Z4978 u78 78) u127 127),Z1123,Z1123⟩,⟨(R u117 Z1903 117),(R Z5616 u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z3373,Z6965,Z3373,Z3373⟩⟩,⟨⟨Z452,Z4470,Z452,Z452⟩,⟨(R Z1364 u28 28),Z5245,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2131,(R Z5774 u115 115),Z2131,Z2131⟩,⟨Z3593,Z7139,Z3593,Z3593⟩⟩,⟨⟨Z609,(R (R Z4708 u115 115) u127 127),Z609,Z609⟩,⟨Z1554,Z5361,Z1554,Z1554⟩,⟨Z2401,(R Z6622 u116 116),Z2401,Z2401⟩,⟨Z3866,(R Z7355 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4200,Z7720,(R u1 Z42 1)⟩,⟨(R Z941 u20 20),(R Z4867 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1773,(R Z5520 u127 127),Z1773,Z1773⟩,⟨Z3018,Z6860,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z306 7),(R Z4352 u115 115),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5010 u78 78),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z1957,Z5657,Z1957,Z1957⟩,⟨Z3427,Z7016,Z3427,Z3427⟩⟩,⟨⟨(R Z489 u78 78),Z4520,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1389,(R Z5267 u127 127),Z1389,Z1389⟩,⟨(R u44 Z2196 44),(R Z5827 u127 127),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3635,(R Z7186 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4768,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5388,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R u112 Z2504 112) u128 128),Z6740,(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩,⟨Z3986,(R Z7444 u28 28),Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4235 u115 115),(R (R Z7766 u28 28) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4929 u78 78),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1819,Z5549,Z1819,Z1819⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6890,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4386,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1268 121),(R Z5045 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z1998 u55 55),Z5685,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z3472,Z7059,Z3472,Z3472⟩⟩,⟨⟨(R Z544 u79 79),Z4583,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u84 Z1434 84),Z5313,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u44 Z2244 44),Z6054,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3727,(R (R Z7255 u28 28) u116 116),Z3727,Z3727⟩⟩,⟨⟨Z775,Z4787,Z775,Z775⟩,⟨Z1659,Z5425,Z1659,Z1659⟩,⟨Z2576,Z6767,Z2576,Z2576⟩,⟨Z4019,Z7506,Z4019,Z4019⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4067 u78 78),Z7599,(R u1 Z13 1)⟩,⟨(R u65 Z851 65),Z4818,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1724,Z5454,Z1724,Z1724⟩,⟨(R u119 (R u117 Z2761 117) 119),Z6811,(R u119 (R u117 Z2761 117) 119),(R u119 (R u117 Z2761 117) 119)⟩⟩,⟨⟨Z189,Z4279,(R Z7830 u116 116),Z189⟩,⟨(R u54 Z1083 54),(R Z4958 u78 78),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1845,(R Z5597 u127 127),Z1845,Z1845⟩,⟨Z3325,Z6934,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z418 65),Z4435,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1336,(R Z5221 u127 127),Z1336,Z1336⟩,⟨(R u57 Z2097 57),(R Z5742 u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3551,Z7109,Z3551,Z3551⟩⟩,⟨⟨Z584,(R Z4647 u127 127),Z584,Z584⟩,⟨(R Z1496 u125 125),Z5341,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2334,Z6502,Z2334,Z2334⟩,⟨Z3833,Z7314,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4103 u78 78) u115 115),Z7667,(R u65 Z30 65)⟩,⟨(R u84 Z901 84),(R Z4844 u115 115),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1757,(R Z5494 u115 115),Z1757,Z1757⟩,⟨(R u121 Z2953 121),(R Z6842 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z285,Z4320,Z285,Z285⟩,⟨(R Z1127 u118 118),(R Z4983 u78 78),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1924,Z5626,Z1924,Z1924⟩,⟨Z3382,Z6976,Z3382,Z3382⟩⟩,⟨⟨Z460,Z4484,Z460,Z460⟩,⟨Z1370,Z5249,Z1370,Z1370⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5782 u115 115) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3609,(R Z7150 u116 116),Z3609,Z3609⟩⟩,⟨⟨Z621,(R Z4735 u78 78),Z621,Z621⟩,⟨Z1565,Z5367,Z1565,Z1565⟩,⟨Z2417,Z6713,Z2417,Z2417⟩,⟨Z3881,Z7362,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4208,(R Z7735 u28 28),(R u65 Z63 65)⟩,⟨(R (R Z969 u87 87) u115 115),Z4881,(R (R Z969 u87 87) u115 115),(R (R Z969 u87 87) u115 115)⟩,⟨Z1782,Z5526,Z1782,Z1782⟩,⟨(R u57 Z3022 57),Z6866,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4366 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u120 Z1223 120),(R Z5015 u78 78),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z1968,Z5663,Z1968,Z1968⟩,⟨Z3445,Z7037,Z3445,Z3445⟩⟩,⟨⟨Z499,(R Z4535 u115 115),Z499,Z499⟩,⟨Z1393,Z5275,Z1393,Z1393⟩,⟨Z2226,(R Z5855 u115 115),Z2226,Z2226⟩,⟨Z3649,(R Z7205 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z707 7),Z4772,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1635,(R Z5403 u115 115),Z1635,Z1635⟩,⟨(R u57 Z2509 57),(R Z6746 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3999,Z7455,Z3999,Z3999⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4252 u127 127),(R Z7774 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4937 u78 78),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u44 Z1823 44),(R Z5558 u127 127),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),Z6894,(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),Z4399,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1276 121),Z5194,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z5700 u115 115),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3498,Z7068,Z3498,Z3498⟩⟩,⟨⟨Z548,Z4590,Z548,Z548⟩,⟨(R u84 Z1438 84),Z5317,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u44 Z2251 44),Z6122,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3737,Z7265,Z3737,Z3737⟩⟩,⟨⟨(R Z783 u48 48),Z4791,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u1 Z1672 1),Z5431,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6772,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨(R Z4031 u115 115),Z7516,(R Z4031 u115 115),(R Z4031 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4074 u78 78),(R Z7616 u116 116),(R u1 Z17 1)⟩,⟨Z859,(R Z4825 u127 127),Z859,Z859⟩,⟨Z1738,Z5464,Z1738,Z1738⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6818,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4292,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u54 Z1092 54),(R Z4967 u78 78),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5603 u115 115),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z3341,Z6947,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z427 65),Z4448,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1340,Z5227,Z1340,Z1340⟩,⟨(R u121 Z2115 121),Z5753,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3569,Z7122,Z3569,Z3569⟩⟩,⟨⟨(R Z594 u108 108),Z4687,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u126 Z1530 126),Z5350,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2346 u125 125),(R Z6546 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3841,Z7326,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4119 u78 78) u127 127),(R Z7691 u28 28),(R u65 Z34 65)⟩,⟨(R u84 Z905 84),Z4850,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1761,(R (R Z5502 u115 115) u127 127),Z1761,Z1761⟩,⟨(R u121 Z2961 121),Z6848,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z294 u78 78),Z4331,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1137 7),(R Z4991 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1931,(R Z5638 u115 115),Z1931,Z1931⟩,⟨Z3388,(R Z6990 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z470,(R Z4495 u115 115),Z470,Z470⟩,⟨Z1375,Z5256,Z1375,Z1375⟩,⟨(R Z2183 u108 108),(R Z5802 u115 115),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3614,Z7158,Z3614,Z3614⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4740 u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1580,Z5373,Z1580,Z1580⟩,⟨(R u112 Z2428 112),Z6724,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3886,Z7371,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4215,(R Z7743 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z1001 84),(R Z4893 u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1790,Z5533,Z1790,Z1790⟩,⟨(R u57 Z3032 57),Z6875,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R (R (R u71 Z333 71) u79 79) u87 87) u103 103),Z4374,(R (R (R (R u71 Z333 71) u79 79) u87 87) u103 103),(R (R (R (R u71 Z333 71) u79 79) u87 87) u103 103)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5021 u78 78),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R Z1975 u118 118),Z5670,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3451,Z7044,Z3451,Z3451⟩⟩,⟨⟨Z518,Z4554,Z518,Z518⟩,⟨(R u84 Z1425 84),Z5286,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2233,(R Z5990 u28 28),Z2233,Z2233⟩,⟨Z3683,(R Z7228 u28 28),Z3683,Z3683⟩⟩,⟨⟨(R u7 Z716 7),Z4776,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1643,(R (R Z5411 u115 115) u127 127),Z1643,Z1643⟩,⟨(R u121 Z2541 121),(R Z6754 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4004,Z7474,Z4004,Z4004⟩⟩⟩,⟨⟨⟨Z152,Z4259,Z7782,Z152⟩,⟨(R Z1047 u53 53),(R Z4941 u78 78),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u44 Z1827 44),Z5575,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z6899 u116 116),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),Z4415,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1288,Z5199,Z1288,Z1288⟩,⟨(R u120 (R u112 Z2070 112) 120),Z5711,(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,⟨Z3505,Z7073,Z3505,Z3505⟩⟩,⟨⟨(R u44 Z555 44),(R Z4604 u115 115),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1447,Z5325,Z1447,Z1447⟩,⟨(R u44 Z2258 44),(R Z6162 u116 116),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3756,Z7278,Z3756,Z3756⟩⟩,⟨⟨(R u112 Z804 112),(R Z4798 u127 127),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u65 Z1689 65),Z5435,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2617,Z6786,Z2617,Z2617⟩,⟨(R Z4046 u127 127),(R Z7526 u28 28),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4083 u78 78),Z7634,(R u65 Z21 65)⟩,⟨Z884,Z4832,Z884,Z884⟩,⟨Z1744,Z5471,Z1744,Z1744⟩,⟨(R u57 Z2940 57),Z6823,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4308,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1110,(R Z4971 u78 78),Z1110,Z1110⟩,⟨(R (R Z1870 u108 108) u116 116),Z5609,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z3355,Z6953,Z3355,Z3355⟩⟩,⟨⟨Z440,Z4464,Z440,Z440⟩,⟨Z1358,Z5236,Z1358,Z1358⟩,⟨(R u121 Z2123 121),(R Z5760 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3575,(R Z7131 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R Z598 u108 108),(R Z4703 u115 115),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u126 Z1541 126),Z5354,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2382 126),Z6582,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3860,Z7336,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4194,Z7706,(R u1 Z38 1)⟩,⟨Z915,Z4860,Z915,Z915⟩,⟨Z1765,Z5512,Z1765,Z1765⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6853,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z298 u78 78),Z4347,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1182,(R Z5000 u78 78),Z1182,Z1182⟩,⟨(R u54 Z1943 54),(R Z5652 u127 127),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z3415,Z7001,Z3415,Z3415⟩⟩,⟨⟨Z482,(R Z4510 u127 127),Z482,Z482⟩,⟨Z1379,Z5260,Z1379,Z1379⟩,⟨(R Z2188 u108 108),(R (R Z5810 u115 115) u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3619,(R Z7178 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z654,(R Z4745 u78 78),Z654,Z654⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),Z5380,(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨(R u112 Z2489 112),Z6732,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨(R Z3975 u78 78),Z7405,(R Z3975 u78 78),(R Z3975 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4223,(R (R Z7752 u28 28) u116 116),(R u65 Z71 65)⟩,⟨(R u84 Z1008 84),(R Z4922 u78 78),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1814 u103 103) u115 115),Z5542,(R (R Z1814 u103 103) u115 115),(R (R Z1814 u103 103) u115 115)⟩,⟨(R u121 Z3048 121),Z6886,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4380,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1242 57),(R (R Z5031 u78 78) u115 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1986 7),(R Z5675 u115 115),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3458,Z7055,Z3458,Z3458⟩⟩,⟨⟨Z535,Z4568,Z535,Z535⟩,⟨(R u84 Z1429 84),(R Z5302 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2237 u108 108),Z6010,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3708,Z7242,Z3708,Z3708⟩⟩,⟨⟨(R u7 Z723 7),(R Z4783 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1655 u128 128),Z5420,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2560,(R Z6762 u116 116),Z2560,Z2560⟩,⟨Z4010,Z7492,Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4264,Z7798,(R Z164 u20 20)⟩,⟨(R u117 Z1058 117),(R Z4946 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1831,(R Z5586 u127 127),Z1831,Z1831⟩,⟨(R (R (R Z3235 u55 55) u61 61) u64 64),Z6917,(R (R (R Z3235 u55 55) u61 61) u64 64),(R (R (R Z3235 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4420 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5207 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u112 Z2074 112),Z5719,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3521,Z7084,Z3521,Z3521⟩⟩,⟨⟨(R u44 Z564 44),(R Z4618 u127 127),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5329,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2308,Z6270,Z2308,Z2308⟩,⟨Z3776,Z7296,Z3776,Z3776⟩⟩,⟨⟨(R u1 Z817 1),Z4807,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),Z5443,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2668,Z6794,Z2668,Z2668⟩,⟨(R Z4055 u78 78),Z7552,(R Z4055 u78 78),(R Z4055 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4061 u78 78),(R Z7588 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),Z4815,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,(R Z5449 u115 115),Z1712,Z1712⟩,⟨(R (R Z2692 u20 20) u56 56),Z6807,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R u84 Z184 84),Z4275,(R Z7821 u116 116),(R u84 Z184 84)⟩,⟨Z1079,(R Z4954 u78 78),Z1079,Z1079⟩,⟨(R u44 Z1836 44),Z5592,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z3321,Z6925,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z396 1),Z4431,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1326,Z5213,Z1326,Z1326⟩,⟨(R u57 Z2089 57),(R Z5731 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3547,Z7101,Z3547,Z3547⟩⟩,⟨⟨Z578,(R Z4632 u115 115),Z578,Z578⟩,⟨Z1484,Z5338,Z1484,Z1484⟩,⟨(R (R Z2320 u46 46) u61 61),Z6470,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3800,Z7308,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4092 u78 78),(R (R Z7650 u28 28) u116 116),(R u65 Z27 65)⟩,⟨(R u84 Z892 84),Z4840,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1753,Z5482,Z1753,Z1753⟩,⟨(R u121 Z2949 121),(R Z6839 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z269,Z4315,Z269,Z269⟩,⟨(R Z1124 u118 118),(R Z4979 u78 78),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u117 Z1905 117),Z5617,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z3375,Z6971,Z3375,Z3375⟩⟩,⟨⟨Z453,Z4474,Z453,Z453⟩,⟨Z1367,(R Z5246 u127 127),Z1367,Z1367⟩,⟨Z2136,Z5777,Z2136,Z2136⟩,⟨Z3595,Z7145,Z3595,Z3595⟩⟩,⟨⟨Z611,(R Z4730 u127 127),Z611,Z611⟩,⟨Z1557,(R Z5362 u127 127),Z1557,Z1557⟩,⟨Z2412,Z6634,Z2412,Z2412⟩,⟨Z3868,(R Z7356 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4203,(R Z7721 u116 116),(R u1 Z43 1)⟩,⟨(R Z942 u20 20),Z4870,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1776,Z5521,Z1776,Z1776⟩,⟨(R u57 Z3019 57),(R Z6861 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4362,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1219 84),(R (R Z5011 u78 78) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1961,(R Z5658 u115 115),Z1961,Z1961⟩,⟨Z3428,Z7019,Z3428,Z3428⟩⟩,⟨⟨(R Z491 u78 78),Z4523,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1390,Z5268,Z1390,Z1390⟩,⟨(R u44 Z2198 44),(R Z5830 u115 115),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3642,(R Z7192 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4769,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5391,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R u112 (R Z2505 u108 108) 112) u128 128),Z6741,(R (R u112 (R Z2505 u108 108) 112) u128 128),(R (R u112 (R Z2505 u108 108) 112) u128 128)⟩,⟨Z3988,(R Z7447 u28 28),Z3988,Z3988⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4236 u115 115),Z7769,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4931 u78 78),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u44 Z1820 44),(R Z5550 u127 127),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z6891 u28 28),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),Z4387,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1270 121),(R (R Z5046 u78 78) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2030,(R Z5686 u127 127),Z2030,Z2030⟩,⟨Z3473,Z7060,Z3473,Z3473⟩⟩,⟨⟨(R Z545 u79 79),Z4584,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u84 Z1435 84),Z5314,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u44 Z2245 44),Z6074,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3729,Z7258,Z3729,Z3729⟩⟩,⟨⟨Z779,Z4788,Z779,Z779⟩,⟨(R u1 Z1663 1),(R Z5426 u115 115),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u54 Z2579 54),Z6768,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z4020,(R Z7510 u116 116),Z4020,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4068 u78 78),Z7605,(R u1 Z14 1)⟩,⟨(R u65 Z853 65),Z4820,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1726,Z5458,Z1726,Z1726⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6812,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z194,Z4283,(R Z7835 u116 116),Z194⟩,⟨(R u54 Z1086 54),(R Z4960 u78 78),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1848,Z5598,Z1848,Z1848⟩,⟨Z3326,Z6937,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z421 65),Z4439,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1337,Z5222,Z1337,Z1337⟩,⟨(R u57 Z2100 57),(R Z5745 u115 115),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3563,Z7112,Z3563,Z3563⟩⟩,⟨⟨Z586,(R Z4648 u127 127),Z586,Z586⟩,⟨(R Z1497 u125 125),Z5342,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2336,Z6510,Z2336,Z2336⟩,⟨Z3835,Z7320,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4104 u78 78) u115 115),Z7673,(R u65 Z31 65)⟩,⟨(R u84 Z902 84),Z4847,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1758,Z5497,Z1758,Z1758⟩,⟨(R u121 Z2955 121),(R Z6843 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z286,Z4322,Z286,Z286⟩,⟨(R Z1128 u118 118),(R Z4985 u78 78),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1925,(R Z5627 u115 115),Z1925,Z1925⟩,⟨Z3384,(R Z6980 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z461,Z4490,Z461,Z461⟩,⟨Z1372,Z5250,Z1372,Z1372⟩,⟨Z2169,(R Z5788 u127 127),Z2169,Z2169⟩,⟨Z3610,Z7152,Z3610,Z3610⟩⟩,⟨⟨Z625,(R Z4737 u78 78),Z625,Z625⟩,⟨Z1566,(R Z5368 u115 115),Z1566,Z1566⟩,⟨Z2418,Z6715,Z2418,Z2418⟩,⟨Z3882,Z7363,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4210,(R (R Z7739 u28 28) u116 116),(R u65 Z64 65)⟩,⟨(R u84 Z997 84),(R Z4882 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1787,Z5530,Z1787,Z1787⟩,⟨(R u57 Z3029 57),(R Z6867 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4368 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1224 120),(R (R Z5016 u78 78) u115 115),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z1971 u118 118),Z5664,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3446,Z7038,Z3446,Z3446⟩⟩,⟨⟨Z503,(R Z4536 u115 115),Z503,Z503⟩,⟨Z1421,(R Z5276 u127 127),Z1421,Z1421⟩,⟨Z2228,(R (R Z5856 u115 115) u127 127),Z2228,Z2228⟩,⟨Z3651,Z7209,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z710 7),Z4773,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1637,Z5406,Z1637,Z1637⟩,⟨(R u57 Z2515 57),Z6748,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z4000,Z7462,Z4000,Z4000⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4254,Z7776,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,(R Z4938 u78 78),Z1023,Z1023⟩,⟨Z1824,Z5560,Z1824,Z1824⟩,⟨(R u126 Z3205 126),Z6895,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4400,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),Z5196,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2056 u48 48) u56 56),(R (R Z5701 u115 115) u127 127),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨Z3500,Z7069,Z3500,Z3500⟩⟩,⟨⟨(R u44 Z550 44),Z4599,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1439,Z5318,Z1439,Z1439⟩,⟨(R u44 Z2252 44),Z6126,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3739,Z7272,Z3739,Z3739⟩⟩,⟨⟨(R Z784 u48 48),Z4793,(R Z784 u48 48),(R Z784 u48 48)⟩,⟨(R u1 Z1674 1),Z5432,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6773,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨(R Z4032 u115 115),(R Z7520 u116 116),(R Z4032 u115 115),(R Z4032 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4076 u78 78),Z7618,(R u1 Z18 1)⟩,⟨Z864,Z4826,Z864,Z864⟩,⟨Z1740,Z5465,Z1740,Z1740⟩,⟨(R u120 (R u119 Z2914 119) 120),(R Z6819 u28 28),(R u120 (R u119 Z2914 119) 120),(R u120 (R u119 Z2914 119) 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4295 u115 115),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u54 Z1095 54),(R Z4968 u78 78),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R Z1867 u116 116),Z5606,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z3351,(R Z6949 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z428 65),(R Z4451 u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1341,Z5233,Z1341,Z1341⟩,⟨(R u121 Z2117 121),Z5755,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3570,(R Z7128 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R Z595 u108 108),Z4688,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u126 Z1533 126),(R Z5351 u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2347 u125 125),(R (R Z6562 u28 28) u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3854,Z7332,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4120 u78 78) u127 127),(R (R Z7695 u28 28) u116 116),Z35⟩,⟨(R u84 Z906 84),Z4853,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1762,Z5509,Z1762,Z1762⟩,⟨(R u121 Z2962 121),Z6849,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z295 u78 78),Z4332,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1141 7),(R Z4992 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u54 Z1934 54),Z5641,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z3390,(R Z6992 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z476,(R Z4496 u115 115),Z476,Z476⟩,⟨Z1376,(R Z5257 u127 127),Z1376,Z1376⟩,⟨(R Z2185 u108 108),Z5805,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3615,(R Z7161 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4741 u78 78),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R (R Z1600 u79 79) u87 87),Z5374,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z6725,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨Z3922,Z7377,Z3922,Z3922⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4216,(R Z7748 u28 28),(R u65 Z68 65)⟩,⟨(R u84 Z1002 84),(R Z4896 u115 115),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1791,Z5536,Z1791,Z1791⟩,⟨(R u57 Z3033 57),(R Z6876 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z334,Z4375,Z334,Z334⟩,⟨(R u120 Z1228 120),(R Z5027 u78 78),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z1976 u118 118),(R Z5671 u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3452,Z7047,Z3452,Z3452⟩⟩,⟨⟨Z519,Z4558,Z519,Z519⟩,⟨Z1426,Z5290,Z1426,Z1426⟩,⟨Z2234,Z5998,Z2234,Z2234⟩,⟨Z3690,Z7232,Z3690,Z3690⟩⟩,⟨⟨(R u7 Z719 7),Z4778,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1644,(R Z5417 u127 127),Z1644,Z1644⟩,⟨(R u121 Z2542 121),Z6757,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4006,(R Z7477 u116 116),Z4006,Z4006⟩⟩⟩,⟨⟨⟨Z156,Z4260,Z7784,Z156⟩,⟨(R Z1048 u53 53),(R Z4942 u78 78),(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨Z1828,(R Z5576 u127 127),Z1828,Z1828⟩,⟨(R (R (R Z3232 u55 55) u61 61) u64 64),Z6901,(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z4416,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1296,Z5200,Z1296,Z1296⟩,⟨(R u112 Z2071 112),(R Z5712 u115 115),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3506,Z7075,Z3506,Z3506⟩⟩,⟨⟨Z557,Z4614,Z557,Z557⟩,⟨Z1461,(R Z5326 u127 127),Z1461,Z1461⟩,⟨(R u44 Z2262 44),Z6202,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3757,(R Z7281 u116 116),Z3757,Z3757⟩⟩,⟨⟨(R (R Z805 u78 78) u79 79),Z4799,(R (R Z805 u78 78) u79 79),(R (R Z805 u78 78) u79 79)⟩,⟨(R u65 Z1692 65),Z5437,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,Z6787,Z2623,Z2623⟩,⟨(R Z4047 u127 127),(R (R Z7529 u28 28) u116 116),(R Z4047 u127 127),(R Z4047 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4084 u78 78),Z7637,(R u65 Z22 65)⟩,⟨(R Z885 u20 20),Z4836,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1746,(R Z5472 u127 127),Z1746,Z1746⟩,⟨(R u57 Z2941 57),(R Z6827 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4310 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R Z4973 u78 78),Z1114,Z1114⟩,⟨Z1871,Z5611,Z1871,Z1871⟩,⟨Z3357,(R Z6957 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z441,(R Z4467 u127 127),Z441,Z441⟩,⟨Z1359,Z5237,Z1359,Z1359⟩,⟨(R u121 Z2125 121),Z5762,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3579,(R Z7132 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z599,(R Z4704 u115 115),Z599,Z599⟩,⟨(R u126 Z1544 126),Z5355,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z6594 u116 116),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3861,Z7337,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4195,Z7712,(R u1 Z39 1)⟩,⟨Z917,Z4862,Z917,Z917⟩,⟨Z1768,Z5513,Z1768,Z1768⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6856,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4348,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1203 u20 20),(R (R Z5001 u78 78) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1951,Z5653,Z1951,Z1951⟩,⟨Z3422,Z7002,Z3422,Z3422⟩⟩,⟨⟨Z486,(R Z4512 u127 127),Z486,Z486⟩,⟨Z1385,Z5262,Z1385,Z1385⟩,⟨Z2189,(R Z5816 u127 127),Z2189,Z2189⟩,⟨Z3620,Z7179,Z3620,Z3620⟩⟩,⟨⟨Z657,(R (R Z4746 u78 78) u115 115),Z657,Z657⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R Z5381 u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R u112 Z2495 112),Z6733,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨(R Z3976 u78 78),Z7417,(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩⟩,⟨⟨⟨Z87,Z4224,(R Z7754 u28 28),Z87⟩,⟨(R u84 Z1010 84),(R Z4925 u78 78),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1816 u103 103) u115 115),Z5543,(R (R Z1816 u103 103) u115 115),(R (R Z1816 u103 103) u115 115)⟩,⟨(R u121 Z3060 121),Z6887,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4382,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1245 57),(R Z5034 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u7 Z1990 7),Z5678,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3469,Z7056,Z3469,Z3469⟩⟩,⟨⟨(R Z540 u79 79),(R Z4571 u115 115),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1430,(R Z5305 u115 115),Z1430,Z1430⟩,⟨(R Z2238 u108 108),(R Z6022 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3710,(R Z7250 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z758,Z4784,Z758,Z758⟩,⟨(R Z1656 u128 128),Z5421,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u54 Z2561 54),Z6764,(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z4012,Z7495,Z4012,Z4012⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4266,Z7800,(R Z165 u20 20)⟩,⟨(R u117 Z1067 117),(R (R Z4947 u78 78) u115 115),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u44 Z1832 44),Z5587,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z3237 u55 55) u61 61),Z6918,(R (R Z3237 u55 55) u61 61),(R (R Z3237 u55 55) u61 61)⟩⟩,⟨⟨Z386,Z4422,Z386,Z386⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5208,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u120 Z2075 120),Z5723,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3522,(R Z7085 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z573,(R Z4619 u127 127),Z573,Z573⟩,⟨(R (R Z1471 u30 30) u61 61),Z5330,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2310,(R Z6286 u116 116),Z2310,Z2310⟩,⟨Z3784,(R Z7297 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R u1 Z823 1),Z4811,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1700 65),Z5444,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2669,Z6795,Z2669,Z2669⟩,⟨(R Z4056 u78 78),(R Z7555 u116 116),(R Z4056 u78 78),(R Z4056 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4063 u78 78),(R Z7591 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),Z4816,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1717,Z5452,Z1717,Z1717⟩,⟨(R u119 (R u117 Z2757 117) 119),(R Z6808 u28 28),(R u119 (R u117 Z2757 117) 119),(R u119 (R u117 Z2757 117) 119)⟩⟩,⟨⟨(R u84 Z186 84),Z4276,Z7824,(R u84 Z186 84)⟩,⟨(R u54 Z1080 54),(R Z4955 u78 78),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1837,(R Z5593 u115 115),Z1837,Z1837⟩,⟨Z3322,Z6926,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z398 1),Z4432,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1328,Z5216,Z1328,Z1328⟩,⟨(R u57 Z2091 57),(R Z5738 u115 115),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3548,Z7107,Z3548,Z3548⟩⟩,⟨⟨Z580,Z4643,Z580,Z580⟩,⟨Z1487,(R Z5339 u127 127),Z1487,Z1487⟩,⟨(R Z2321 u61 61),(R Z6486 u116 116),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3823,Z7309,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4099 u78 78),Z7654,(R u65 Z28 65)⟩,⟨(R u84 Z894 84),Z4841,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1755,Z5486,Z1755,Z1755⟩,⟨(R u121 Z2951 121),(R Z6840 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z270,Z4316,Z270,Z270⟩,⟨(R Z1125 u118 118),(R Z4980 u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u117 Z1914 117),Z5619,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z3376,Z6973,Z3376,Z3376⟩⟩,⟨⟨Z456,Z4478,Z456,Z456⟩,⟨Z1368,Z5247,Z1368,Z1368⟩,⟨(R u44 Z2140 44),(R Z5778 u127 127),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3596,Z7146,Z3596,Z3596⟩⟩,⟨⟨Z615,(R Z4732 u127 127),Z615,Z615⟩,⟨Z1560,Z5363,Z1560,Z1560⟩,⟨Z2413,Z6642,Z2413,Z2413⟩,⟨Z3875,(R Z7357 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4205,(R Z7733 u28 28),(R u1 Z45 1)⟩,⟨Z943,Z4874,Z943,Z943⟩,⟨Z1777,Z5522,Z1777,Z1777⟩,⟨(R u57 Z3020 57),Z6863,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4363,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5012 u78 78),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z1963,Z5661,Z1963,Z1963⟩,⟨Z3441,Z7022,Z3441,Z3441⟩⟩,⟨⟨(R Z492 u78 78),Z4531,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1391,Z5269,Z1391,Z1391⟩,⟨Z2204,(R (R Z5831 u115 115) u127 127),Z2204,Z2204⟩,⟨Z3645,Z7196,Z3645,Z3645⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4770,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5395,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R u112 (R Z2506 u108 108) 112) u128 128),Z6742,(R (R u112 (R Z2506 u108 108) 112) u128 128),(R (R u112 (R Z2506 u108 108) 112) u128 128)⟩,⟨Z3992,(R Z7448 u28 28),Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4247,Z7770,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4935 u78 78),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1821,Z5553,Z1821,Z1821⟩,⟨(R (R Z3119 u116 116) u128 128),Z6892,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z4388,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1271 121),(R (R Z5049 u78 78) u115 115),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2052 u48 48),Z5696,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3489,Z7061,Z3489,Z3489⟩⟩,⟨⟨Z546,(R Z4587 u127 127),Z546,Z546⟩,⟨Z1436,Z5315,Z1436,Z1436⟩,⟨(R u44 Z2246 44),Z6114,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3733,Z7259,Z3733,Z3733⟩⟩,⟨⟨(R Z780 u48 48),Z4789,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u1 Z1666 1),Z5429,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2584 u58 58),(R Z6769 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z4027,Z7513,Z4027,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4071 u78 78),Z7606,(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R Z4821 u115 115),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1729,(R Z5459 u115 115),Z1729,Z1729⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6815,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4284,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,(R Z4964 u78 78),Z1088,Z1088⟩,⟨Z1851,Z5599,Z1851,Z1851⟩,⟨Z3333,Z6939,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z422 65),Z4440,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1338,Z5223,Z1338,Z1338⟩,⟨(R u57 Z2102 57),(R (R Z5746 u115 115) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3564,(R Z7118 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z589,(R Z4675 u115 115),Z589,Z589⟩,⟨(R Z1498 u125 125),Z5344,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2342 u125 125),(R Z6534 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3837,Z7323,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4115 u78 78),Z7675,(R u65 Z32 65)⟩,⟨(R u84 Z903 84),(R Z4848 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1759,(R Z5498 u127 127),Z1759,Z1759⟩,⟨(R u121 Z2956 121),(R Z6845 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z289,Z4324,Z289,Z289⟩,⟨(R u7 Z1132 7),(R Z4989 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1928,Z5630,Z1928,Z1928⟩,⟨Z3385,Z6983,Z3385,Z3385⟩⟩,⟨⟨Z462,Z4492,Z462,Z462⟩,⟨Z1373,Z5252,Z1373,Z1373⟩,⟨Z2171,Z5794,Z2171,Z2171⟩,⟨Z3611,Z7153,Z3611,Z3611⟩⟩,⟨⟨Z644,(R Z4738 u78 78),Z644,Z644⟩,⟨Z1568,Z5371,Z1568,Z1568⟩,⟨(R Z2423 u48 48),Z6716,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3883,Z7364,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4211,(R Z7741 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z998 84),(R Z4889 u115 115),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1788,(R Z5531 u127 127),Z1788,Z1788⟩,⟨(R u57 Z3030 57),Z6869,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4371,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1225 84),(R Z5019 u78 78),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z1973 u118 118),Z5666,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3447,Z7041,Z3447,Z3447⟩⟩,⟨⟨Z514,Z4547,Z514,Z514⟩,⟨(R u84 Z1422 84),Z5279,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2230,(R Z5862 u127 127),Z2230,Z2230⟩,⟨Z3663,Z7218,Z3663,Z3663⟩⟩,⟨⟨(R u7 Z713 7),Z4774,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1638,(R Z5407 u127 127),Z1638,Z1638⟩,⟨(R u57 Z2521 57),Z6750,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z4001,Z7468,Z4001,Z4001⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4255,Z7777,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1044,(R Z4939 u78 78),Z1044,Z1044⟩,⟨Z1825,Z5564,Z1825,Z1825⟩,⟨(R u126 Z3206 126),Z6896,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4403 u115 115),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1279 121),Z5197,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2067 112),(R Z5707 u127 127),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3501,Z7070,Z3501,Z3501⟩⟩,⟨⟨Z551,Z4600,Z551,Z551⟩,⟨(R u84 Z1440 84),Z5319,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u44 Z2256 44),Z6134,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3741,Z7275,Z3741,Z3741⟩⟩,⟨⟨(R u112 Z802 112),(R Z4794 u115 115),(R u112 Z802 112),(R u112 Z802 112)⟩,⟨(R u1 Z1678 1),Z5433,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2611 u118 118),(R Z6777 u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z4042,(R Z7524 u28 28),Z4042,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4079 u78 78),Z7620,(R u65 Z19 65)⟩,⟨Z873,Z4828,Z873,Z873⟩,⟨Z1741,Z5467,Z1741,Z1741⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),Z6820,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4296 u115 115),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,(R Z4969 u78 78),Z1103,Z1103⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5607 u127 127),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z3352,Z6950,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z431 65),(R Z4452 u115 115),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1352,(R Z5234 u127 127),Z1352,Z1352⟩,⟨(R u121 Z2119 121),(R Z5756 u115 115),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3572,(R Z7129 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R Z596 u108 108),(R Z4691 u127 127),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u126 Z1535 126),Z5352,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6570,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3858,(R Z7333 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4191,Z7699,(R u1 Z36 1)⟩,⟨Z908,Z4857,Z908,Z908⟩,⟨Z1763,Z5510,Z1763,Z1763⟩,⟨(R u121 Z2963 121),Z6850,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z296,Z4334,Z296,Z296⟩,⟨(R u7 Z1143 7),(R Z4993 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1937,(R Z5642 u127 127),Z1937,Z1937⟩,⟨Z3412,(R Z6995 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z480,Z4506,Z480,Z480⟩,⟨Z1377,Z5258,Z1377,Z1377⟩,⟨(R Z2186 u108 108),(R Z5806 u127 127),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3616,Z7173,Z3616,Z3616⟩⟩,⟨⟨(R Z651 u79 79),(R Z4742 u78 78),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1602 u79 79) u127 127),Z5376,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u112 Z2482 112),(R Z6729 u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨(R Z3955 u115 115),Z7383,(R Z3955 u115 115),(R Z3955 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4218,(R Z7749 u28 28),(R u65 Z69 65)⟩,⟨(R u84 Z1004 84),(R Z4903 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1793,Z5540,Z1793,Z1793⟩,⟨(R u57 Z3034 57),Z6884,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4376,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,(R (R Z5028 u78 78) u127 127),Z1235,Z1235⟩,⟨(R u7 Z1981 7),Z5672,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3454,Z7053,Z3454,Z3454⟩⟩,⟨⟨Z522,Z4559,Z522,Z522⟩,⟨Z1427,(R Z5291 u127 127),Z1427,Z1427⟩,⟨Z2235,Z6002,Z2235,Z2235⟩,⟨Z3691,(R Z7238 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u7 Z720 7),(R Z4779 u115 115),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1649,Z5418,Z1649,Z1649⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6758,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z4007,Z7490,Z4007,Z4007⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4262,(R Z7785 u116 116),(R Z162 u20 20)⟩,⟨(R Z1049 u53 53),(R Z4943 u78 78),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u44 Z1829 44),(R Z5579 u115 115),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R (R Z3233 u55 55) u61 61) u64 64),Z6910,(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z3233 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4418 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5202,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u120 Z2072 120),Z5715,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3517,Z7076,Z3517,Z3517⟩⟩,⟨⟨(R u44 Z559 44),Z4615,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1464,Z5327,Z1464,Z1464⟩,⟨(R (R u44 Z2264 44) u48 48),Z6206,(R (R u44 Z2264 44) u48 48),(R (R u44 Z2264 44) u48 48)⟩,⟨Z3763,Z7293,Z3763,Z3763⟩⟩,⟨⟨Z811,Z4800,Z811,Z811⟩,⟨(R u65 Z1694 65),Z5441,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2634 u55 55),Z6790,(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨(R Z4048 u127 127),Z7533,(R Z4048 u127 127),(R Z4048 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4086 u78 78),(R Z7641 u116 116),(R u65 Z23 65)⟩,⟨(R Z887 u20 20),(R Z4837 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1749,Z5473,Z1749,Z1749⟩,⟨(R u57 Z2946 57),Z6832,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z247,(R Z4311 u127 127),Z247,Z247⟩,⟨Z1116,(R (R Z4974 u78 78) u115 115),Z1116,Z1116⟩,⟨(R Z1894 u53 53),(R Z5612 u115 115),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z3359,Z6962,Z3359,Z3359⟩⟩,⟨⟨Z446,(R Z4468 u127 127),Z446,Z446⟩,⟨Z1361,Z5238,Z1361,Z1361⟩,⟨(R u121 Z2126 121),Z5766,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3589,(R (R Z7135 u28 28) u116 116),Z3589,Z3589⟩⟩,⟨⟨Z602,(R (R Z4706 u115 115) u127 127),Z602,Z602⟩,⟨(R Z1547 u78 78),Z5357,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6602,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3862,Z7347,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4196,(R Z7716 u116 116),(R u1 Z40 1)⟩,⟨(R Z938 u20 20),(R Z4863 u115 115),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1770,Z5515,Z1770,Z1770⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6857,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4350 u115 115),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5004 u78 78),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z1954,Z5654,Z1954,Z1954⟩,⟨Z3424,Z7003,Z3424,Z3424⟩⟩,⟨⟨(R Z487 u78 78),Z4515,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1386,(R Z5263 u115 115),Z1386,Z1386⟩,⟨(R u44 Z2193 44),(R Z5823 u115 115),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3627,Z7181,Z3627,Z3627⟩⟩,⟨⟨Z663,(R Z4749 u78 78),Z663,Z663⟩,⟨Z1606,Z5382,Z1606,Z1606⟩,⟨(R (R u112 (R Z2501 u108 108) 112) u128 128),(R Z6738 u28 28),(R (R u112 (R Z2501 u108 108) 112) u128 128),(R (R u112 (R Z2501 u108 108) 112) u128 128)⟩,⟨Z3983,Z7428,Z3983,Z3983⟩⟩⟩,⟨⟨⟨Z88,Z4231,(R (R Z7757 u28 28) u116 116),Z88⟩,⟨(R u84 Z1013 84),(R Z4926 u78 78),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1817 u103 103) u115 115),Z5545,(R (R Z1817 u103 103) u115 115),(R (R Z1817 u103 103) u115 115)⟩,⟨(R (R Z3069 u115 115) u127 127),Z6888,(R (R Z3069 u115 115) u127 127),(R (R Z3069 u115 115) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4383,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),(R (R Z5035 u78 78) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1992 7),(R Z5679 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3470,Z7057,Z3470,Z3470⟩⟩,⟨⟨(R Z541 u79 79),(R Z4572 u115 115),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u84 Z1431 84),(R (R Z5306 u115 115) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2239 u108 108),Z6030,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3713,(R Z7251 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z770,Z4785,Z770,Z770⟩,⟨(R Z1657 u128 128),Z5422,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u54 Z2567 54),Z6765,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z4014,Z7503,Z4014,Z4014⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4267,(R Z7801 u116 116),(R Z166 u20 20)⟩,⟨(R Z1070 u87 87),(R Z4950 u78 78),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u44 Z1833 44),Z5588,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z3317,Z6920,Z3317,Z3317⟩⟩,⟨⟨Z387,Z4424,Z387,Z387⟩,⟨Z1319,Z5209,Z1319,Z1319⟩,⟨(R u120 (R u112 Z2076 112) 120),(R Z5724 u127 127),(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨Z3524,Z7086,Z3524,Z3524⟩⟩,⟨⟨Z574,Z4627,Z574,Z574⟩,⟨(R (R Z1472 u30 30) u61 61),Z5331,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6294,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3787,Z7298,Z3787,Z3787⟩⟩,⟨⟨(R u1 Z830 1),(R Z4812 u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1701 65),Z5445,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2674,Z6799,Z2674,Z2674⟩,⟨(R Z4058 u78 78),Z7569,(R Z4058 u78 78),(R Z4058 u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33859 ok33859)
