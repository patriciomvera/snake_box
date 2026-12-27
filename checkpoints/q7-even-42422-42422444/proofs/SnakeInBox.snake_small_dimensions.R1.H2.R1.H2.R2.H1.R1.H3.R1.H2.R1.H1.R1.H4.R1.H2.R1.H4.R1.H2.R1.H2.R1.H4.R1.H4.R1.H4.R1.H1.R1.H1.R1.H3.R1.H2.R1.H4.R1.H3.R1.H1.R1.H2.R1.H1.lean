import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s39658 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326241) (lf 936849887629803542) (lf 57349)) (node (lf 15235080355) (lf 1035933476740448320) (lf 15235080355) (lf 15235080355)) (node (lf 9445602264933595545776) (lf 8412616112101741101100) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101305041) (lf 1103490769484300296) (lf 15101305041) (lf 15101305041))) (node (node (lf 13490004101) (lf 3424597) (lf 8191246174918057443370) (lf 13490004101)) (node (lf 11611234467) (lf 1053967664244621319) (lf 11611234467) (lf 11611234467)) (node (lf 40136939708425) (lf 8265123228703135580212) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 7674521149379438624776) (lf 1925227) (lf 1925227))) (node (node (lf 11879456909) (lf 116557292929035) (lf 1071965570348154950) (lf 11879456909)) (node (lf 1450129) (lf 128655075131446) (lf 1450129) (lf 1450129)) (node (lf 13893198023) (lf 9150539929242110165056) (lf 13893198023) (lf 13893198023)) (node (lf 2007219) (lf 8191264170624869285896) (lf 2007219) (lf 2007219))) (node (node (lf 120407194820755) (lf 1008892084880637963) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711622837) (lf 774704902915325980) (lf 16711622837) (lf 16711622837)) (node (lf 15034122440) (lf 1053968763756265548) (lf 15034122440) (lf 15034122440)) (node (lf 17249067257) (lf 909804097522712588) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1335429) (lf 3211569) (lf 7453250302382673575962) (lf 1335429)) (node (lf 125906229436579) (lf 5771984907) (lf 125906229436579) (lf 125906229436579)) (node (lf 15235342531) (lf 1008900880974135340) (lf 15235342531) (lf 15235342531)) (node (lf 15772442819) (lf 1103490770423824406) (lf 15772442819) (lf 15772442819))) (node (node (lf 80999653353768227677749252) (lf 3408225) (lf 999903583229689918) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 98966515908636) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399365) (lf 900819986133090358) (lf 14027399365) (lf 14027399365)) (node (lf 876589) (lf 8191093033839028895752) (lf 876589) (lf 876589))) (node (node (lf 14161191059) (lf 12886040640) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 126457259802696) (lf 1482805) (lf 1482805)) (node (lf 15101206729) (lf 981894675969966152) (lf 15101206729) (lf 15101206729)) (node (lf 8121147447) (lf 7674512144379207122956) (lf 8121147447) (lf 8121147447))) (node (node (lf 121506572181645) (lf 94563100622859) (lf 121506572181645) (lf 121506572181645)) (node (lf 103366039781530) (lf 981870486714155036) (lf 103366039781530) (lf 103366039781530)) (node (lf 122610245066907) (lf 9150611997831264501844) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260675) (lf 828752501322055700) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630585349) (lf 3244351) (lf 8191246171619522560036) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 1026937269984591883) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125908377182403) (lf 9150620983040286703660) (lf 125908377182403) (lf 125908377182403)) (node (lf 134155788124324) (lf 6124949611188743929864) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 385031) (lf 3162479) (lf 1071971072872398928) (lf 385031)) (node (lf 4228243495) (lf 105564659515436) (lf 4228243495) (lf 4228243495)) (node (lf 129207314768067) (lf 1008906378532274230) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040943847) (lf 7305676339897124077576) (lf 16040943847) (lf 16040943847))) (node (node (lf 117108525670533) (lf 15033491552) (lf 117108525670533) (lf 117108525670533)) (node (lf 1499191) (lf 125358553464916) (lf 1499191) (lf 1499191)) (node (lf 14698569923) (lf 8486529204579442917448) (lf 14698569923) (lf 14698569923)) (node (lf 206716307161192) (lf 6272640659568023879692) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 6375596055) (lf 900818890580885556) (lf 6375596055) (lf 6375596055)) (node (lf 69823350956079) (lf 8634085118581622439964) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825498701915) (lf 1144039658134208598) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244301) (lf 999900282278887444) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221798021) (lf 3375433) (lf 7305793449980110340134) (lf 13221798021)) (node (lf 11879637129) (lf 139646433148939) (lf 11879637129) (lf 11879637129)) (node (lf 56630687948871) (lf 9371846808334429126708) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143297191) (lf 7305577260705321746440) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433759) (lf 3449251) (lf 891820485338775620) (lf 1433759)) (node (lf 35737416605713) (lf 116560312827956) (lf 35737416605713) (lf 35737416605713)) (node (lf 12248998395249496195084) (lf 8412616123096857378880) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16040730801) (lf 7453340364479616499720) (lf 16040730801) (lf 16040730801))) (node (node (lf 819742003734659206) (lf 17046683659) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642742935) (lf 136354072559706) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641470535) (lf 128649974693964) (lf 52232641470535) (lf 52232641470535)) (node (lf 1720444884563640414) (lf 891813890684928012) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1297089471254331408) (lf 954863182198259723) (lf 1297089471254331408) (lf 1297089471254331408)) (node (lf 17114325167) (lf 9371756731943835041836) (lf 17114325167) (lf 17114325167)) (node (lf 140202699612367) (lf 9371972933313251541088) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277079) (lf 8191264177221939052564) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548869) (lf 3211559) (lf 8191210135125922136086) (lf 548869)) (node (lf 1351717) (lf 109960223096904) (lf 1351717) (lf 1351717)) (node (lf 1153027620096901296) (lf 1008900880974053420) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6913040483) (lf 1103463281961631756) (lf 6913040483) (lf 6913040483))) (node (node (lf 106507) (lf 3424599) (lf 101166881767472) (lf 106507)) (node (lf 15772016811) (lf 1117018059967332363) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874309) (lf 9371927873127721943092) (lf 57729796874309) (lf 57729796874309)) (node (lf 13355938164155175485482) (lf 6051225685288554807304) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 14027202705) (lf 10469212171) (lf 1071967769371410506) (lf 14027202705)) (node (lf 3557187619) (lf 12885606464) (lf 3557187619) (lf 3557187619)) (node (lf 16040714439) (lf 1026926274868330560) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 999873891047030792) (lf 1859795) (lf 1859795))) (node (node (lf 1286173) (lf 1035913685531148316) (lf 1286173) (lf 1286173)) (node (lf 12819341483) (lf 8633850931400998748188) (lf 12819341483) (lf 12819341483)) (node (lf 136354475966664) (lf 1144042956669141068) (lf 136354475966664) (lf 136354475966664)) (node (lf 2105593) (lf 8781650055176219508748) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1597575) (lf 3326257) (lf 8191210137324945391642) (lf 1597575)) (node (lf 12148056197) (lf 125353654517836) (lf 12148056197) (lf 12148056197)) (node (lf 1613893) (lf 1116987273641639980) (lf 1613893) (lf 1613893)) (node (lf 57731139264549) (lf 134700510019610) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 95118293082253) (lf 3539297) (lf 936856486981271620) (lf 95118293082253)) (node (lf 792728653582860428) (lf 10469605404) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 936859236700815496) (lf 100061330112566) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1957999) (lf 828753600028393480) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 1105996) (lf 12013756563) (lf 12013756563)) (node (lf 169328347742228) (lf 14227767372) (lf 169328347742228) (lf 169328347742228)) (node (lf 1008921229322158224) (lf 1117002666804346952) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7986798679) (lf 828744804203675660) (lf 7986798679) (lf 7986798679))) (node (node (lf 990895282651873420) (lf 981879282806915083) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548461) (lf 1053928081825824796) (lf 1548461) (lf 1548461)) (node (lf 999920078253801626) (lf 1008926169741606998) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3449251) (lf 738671709728833556) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483200005) (lf 3440961) (lf 828755801064947750) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 1053958870366240852) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377182341) (lf 8043600170231632674868) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273252903) (lf 7231754255613330292744) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81605370723245044590002182) (lf 3309935) (lf 7305793463174249873470) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 11543429164) (lf 11879702695) (lf 11879702695)) (node (lf 1053962173196812426) (lf 8412697182392592056374) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 17114718439) (lf 7305703361494888349704) (lf 17114718439) (lf 17114718439))) (node (node (lf 954848892909928580) (lf 15301927012) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11437512780695877238806) (lf 139652204838996) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 186922681647172) (lf 8634112164368642523208) (lf 186922681647172) (lf 186922681647172)) (node (lf 17249018041) (lf 8191102043237306908684) (lf 17249018041) (lf 17249018041))) (node (node (lf 14966579355) (lf 98961818288139) (lf 14966579355) (lf 14966579355)) (node (lf 96114251527134608588390430) (lf 8634112140179386712092) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69825364451415) (lf 1144050653250650198) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162383) (lf 7453340371076686266388) (lf 3162383) (lf 3162383)))) (node (node (node (lf 319495) (lf 3244363) (lf 8191246172719034187814) (lf 319495)) (node (lf 12416491657) (lf 1026940568519524363) (lf 12416491657) (lf 12416491657)) (node (lf 98531217821735768159698950) (lf 1008905279020564532) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071983720075411622) (lf 666607518621007880) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1187857) (lf 3187075) (lf 8191291225207982391364) (lf 1187857)) (node (lf 1369129474381430800) (lf 125356405981236) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 6376005711) (lf 1008911876090331200) (lf 6376005711) (lf 6376005711)) (node (lf 15973613744) (lf 8781505937789120135176) (lf 15973613744) (lf 15973613744))) (node (node (lf 819742003734659206) (lf 819740897712504843) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7010591510958326464662) (lf 128657893703776) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232641372183) (lf 1026940568519524428) (lf 52232641372183) (lf 52232641372183)) (node (lf 141304358953183) (lf 8191210129628363997196) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 2617548835) (lf 1026920777309929483) (lf 2617548835) (lf 2617548835)) (node (lf 9371810785588483047582) (lf 8043600165833586163756) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1144037465621479582) (lf 9372063005305799114848) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3195163) (lf 999880488116797460) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548875) (lf 3326247) (lf 7453376400973216923670) (lf 548875)) (node (lf 55528894275589) (lf 1035937874518523976) (lf 55528894275589) (lf 55528894275589)) (node (lf 5033746499) (lf 1116987273641558060) (lf 5033746499) (lf 5033746499)) (node (lf 7181459523) (lf 1103475377126588436) (lf 7181459523) (lf 7181459523))) (node (node (lf 1155211) (lf 3440987) (lf 882802290967740464) (lf 1155211)) (node (lf 26941055131685) (lf 1053968765970890854) (lf 26941055131685) (lf 26941055131685)) (node (lf 12101532530700077023300) (lf 8634103146174271488052) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 129207851638955) (lf 7010456377123196321800) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1812111379) (lf 11543863340) (lf 1812111379) (lf 1812111379)) (node (lf 1482931) (lf 126456722931776) (lf 1482931) (lf 1482931)) (node (lf 53331750395977) (lf 8412724209487914467392) (lf 53331750395977) (lf 53331750395977)) (node (lf 2040053) (lf 6124985642184786214924) (lf 2040053) (lf 2040053))) (node (node (lf 1946329101) (lf 1116978477548142603) (lf 1946329101) (lf 1946329101)) (node (lf 12684976283) (lf 8412535038512355262492) (lf 12684976283) (lf 12684976283)) (node (lf 1558297154224275482) (lf 8412697198885266473044) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 2105537) (lf 6125012668180596998164) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1335443) (lf 3506485) (lf 936833391868379162) (lf 1335443)) (node (lf 125906229502117) (lf 136347495530507) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042054213) (lf 9150566939844758159404) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047258149) (lf 16443179112) (lf 7047258149) (lf 7047258149))) (node (node (lf 774698310208405636) (lf 3228009) (lf 936857586492899398) (lf 774698310208405636)) (node (lf 1433647) (lf 123155772080156) (lf 1433647) (lf 1433647)) (node (lf 58829979639883) (lf 1035927976699068470) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438291535) (lf 7453232278088559411208) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 46732801122323) (lf 14227767307) (lf 46732801122323) (lf 46732801122323)) (node (lf 103916265447573) (lf 15301640268) (lf 103916265447573) (lf 103916265447573)) (node (lf 5704933443) (lf 981894675970048072) (lf 5704933443) (lf 5704933443)) (node (lf 16712130791) (lf 6272586616372495335436) (lf 16712130791) (lf 16712130791))) (node (node (lf 253979) (lf 1035922481624170540) (lf 253979) (lf 253979)) (node (lf 12953559197) (lf 8043735265026314502172) (lf 12953559197) (lf 12953559197)) (node (lf 14832853205) (lf 1026943867054456918) (lf 14832853205) (lf 14832853205)) (node (lf 3178761) (lf 7674611227969055965204) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 891813892429758502) (lf 10000343173)) (node (lf 15503646887) (lf 123151745466375) (lf 15503646887) (lf 15503646887)) (node (lf 8412670170696942895236) (lf 864790089602433076) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029808136231) (lf 630578721601978376) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433745) (lf 3391859) (lf 891817186803892286) (lf 1433745)) (node (lf 12819226795) (lf 126455380754476) (lf 12819226795) (lf 12819226795)) (node (lf 44535388921869) (lf 9371954895824997842998) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718383) (lf 891813890416492552) (lf 17114718383) (lf 17114718383))) (node (node (lf 954862087519248516) (lf 15435874315) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105015777091751) (lf 15435874390) (lf 105015777091751) (lf 105015777091751)) (node (lf 186922681532436) (lf 1026937269984591948) (lf 186922681532436) (lf 186922681532436)) (node (lf 2105533) (lf 7305676342096147333132) (lf 2105533) (lf 2105533))) (node (node (lf 999903581552459926) (lf 1116991672963498036) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114341567) (lf 810742496027377708) (lf 17114341567) (lf 17114341567)) (node (lf 105784551419033653416149022) (lf 9150593986731289870426) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293455) (lf 8191237155624174780436) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1368199) (lf 3391821) (lf 936839988938145830) (lf 1368199)) (node (lf 101166211170440) (lf 1117012563684425818) (lf 101166211170440) (lf 101166211170440)) (node (lf 927851487757353094) (lf 1144013269854945332) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 66527500755045) (lf 6124994647185017716744) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5435957261) (lf 3383707) (lf 8191264204709729747014) (lf 5435957261)) (node (lf 12953460911) (lf 139650057355316) (lf 12953460911) (lf 12953460911)) (node (lf 7449731147) (lf 1116998268757835840) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 8191237149027105013768) (lf 974899) (lf 974899))) (node (node (lf 10404368998033204142090) (lf 85767007469579) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 9076653869361651826838) (lf 136354743648356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248672278) (lf 1035951066443415628) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204310388959) (lf 882782499758440460) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 3422871587) (lf 1144014369970962486) (lf 3422871587) (lf 3422871587)) (node (lf 106115691421881) (lf 9371765739143089799212) (lf 106115691421881) (lf 106115691421881)) (node (lf 1843297) (lf 9150639028225121796196) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 7010456384819777716246) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260715) (lf 909809595080851478) (lf 77978150488493595035746308)) (node (lf 12148056227) (lf 1144024265575612488) (lf 12148056227) (lf 12148056227)) (node (lf 14161584323) (lf 8412670155297269645356) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 1103490770289606676) (lf 15369789603) (lf 15369789603))) (node (node (lf 1155085) (lf 3277151) (lf 936845486496284720) (lf 1155085)) (node (lf 3288703013) (lf 1117021359777448042) (lf 3288703013) (lf 3288703013)) (node (lf 110514274869385) (lf 864791189114060854) (lf 110514274869385) (lf 110514274869385)) (node (lf 129207784521898) (lf 8191047997842755108872) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 5570224147) (lf 12214255627) (lf 5570224147) (lf 5570224147)) (node (lf 12282388643) (lf 116561655005256) (lf 12282388643) (lf 12282388643)) (node (lf 12396644407632502259728) (lf 9371972915721065496640) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023543) (lf 7010429357724455305228) (lf 2023543) (lf 2023543))) (node (node (lf 121506572230805) (lf 864785690750451723) (lf 121506572230805) (lf 121506572230805)) (node (lf 12013887643) (lf 900805692481929244) (lf 12013887643) (lf 12013887643)) (node (lf 122610379350219) (lf 9150593983432754987092) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195139) (lf 7305604288900155785236) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3424567) (lf 7674728330355460833316) (lf 1089541)) (node (lf 1368103) (lf 116557292945492) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 8634103141776224976940) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 125909316706469) (lf 5460866824533992112136) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 253969) (lf 3441003) (lf 999910180299456586) (lf 253969)) (node (lf 7449485359) (lf 136349911810076) (lf 7449485359) (lf 7449485359)) (node (lf 99740291233317385788735498) (lf 8265096208204882935862) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503516619794991923246) (lf 8781397851398063046664) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 99516339626131) (lf 1138774) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759956) (lf 17046683724) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107586627) (lf 8265123239698251857992) (lf 6107586627) (lf 6107586627)) (node (lf 16577781943) (lf 7453178237092054122508) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080595991) (lf 1116987274916986924) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 1008892084881113116) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 1144037459110920278) (lf 14832803997) (lf 14832803997)) (node (lf 3293449) (lf 882806691967041556) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074117765) (lf 3227975) (lf 101166210678822) (lf 11074117765)) (node (lf 11879637157) (lf 125351037157387) (lf 11879637157) (lf 11879637157)) (node (lf 47833655337027) (lf 900818886621462580) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407143526567) (lf 6124985639985762959368) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695883) (lf 3252619) (lf 1071961172301643838) (lf 1695883)) (node (lf 16040583343) (lf 100067638165556) (lf 16040583343) (lf 16040583343)) (node (lf 5436448837) (lf 9371981917422762115126) (lf 5436448837) (lf 5436448837)) (node (lf 140203773452495) (lf 101164197412872) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10256632915856606773254) (lf 16644104312) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802102669479) (lf 123159932829786) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832804037) (lf 1144030862041055308) (lf 14832804037) (lf 14832804037)) (node (lf 140753864720572) (lf 765688909446594572) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 6509797393) (lf 864791193341919286) (lf 6509797393) (lf 6509797393)) (node (lf 140200686117023) (lf 8264952087519248678956) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202833862875) (lf 9371972930014716657754) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227925) (lf 7674737328758622568468) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9740205138888510980100) (lf 3260753) (lf 891813892698193962) (lf 9740205138888510980100)) (node (lf 10994466657705893576714) (lf 1053965465221333003) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1035941177349128326) (lf 1008905279020646452) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1621361843598311524) (lf 7010438362724686807048) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 401425) (lf 3506559) (lf 936857581124190278) (lf 401425)) (node (lf 106114751766673) (lf 119858981978166) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027448523) (lf 8265096213702441074752) (lf 14027448523) (lf 14027448523)) (node (lf 1666396739890462770) (lf 8191246156226359771144) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10537361555) (lf 954848892238331932) (lf 10537361555) (lf 10537361555)) (node (lf 12953526455) (lf 139653412798566) (lf 12953526455) (lf 12953526455)) (node (lf 16711950549) (lf 1035953265466703948) (lf 16711950549) (lf 16711950549)) (node (lf 1153061708850118878) (lf 891789699013197836) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 12013838499) (lf 954868679756480523) (lf 12013838499) (lf 12013838499)) (node (lf 141300197744817) (lf 8412580083304722071596) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025212113) (lf 9372063010803357253738) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178785) (lf 828753600967917590) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 90117) (lf 3195173) (lf 999900282413105174) (lf 90117)) (node (lf 12013887651) (lf 1053947873035026443) (lf 12013887651) (lf 12013887651)) (node (lf 1153027620231151800) (lf 954857684640301100) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17248821457) (lf 1103496267042521096) (lf 17248821457) (lf 17248821457))) (node (node (lf 13490069641) (lf 3490133) (lf 891806191687614506) (lf 13490069641)) (node (lf 129204227498147) (lf 1053967666190827620) (lf 129204227498147) (lf 129204227498147)) (node (lf 57729796874311) (lf 8412697181293080428596) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449960523) (lf 8191029983444245594120) (lf 7449960523) (lf 7449960523))) (node (node (lf 14026940557) (lf 119855827861515) (lf 8191291228506517274698) (lf 14026940557)) (node (lf 12953460881) (lf 109964048269376) (lf 12953460881) (lf 12953460881)) (node (lf 14966972619) (lf 9371900858127027437632) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 909801898499457032) (lf 2023651) (lf 2023651))) (node (node (lf 14698143899) (lf 1026906483658555403) (lf 14698143899) (lf 14698143899)) (node (lf 16711688377) (lf 7822194192156302082076) (lf 16711688377) (lf 16711688377)) (node (lf 16644833492) (lf 1117019159478976588) (lf 16644833492) (lf 16644833492)) (node (lf 2105599) (lf 8781559983183671934988) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1597573) (lf 3244337) (lf 7453277323980437848090) (lf 1597573)) (node (lf 12148121765) (lf 119852807847947) (lf 12148121765) (lf 12148121765)) (node (lf 14161633475) (lf 1026915279752052780) (lf 14161633475) (lf 14161633475)) (node (lf 15772442787) (lf 134700241584150) (lf 15772442787) (lf 15772442787))) (node (node (lf 81000833945388945089052676) (lf 3440993) (lf 104465953521726) (lf 81000833945388945089052676)) (node (lf 103915728511141) (lf 100066027552796) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912455598217) (lf 8412616117599299239990) (lf 114912455598217) (lf 114912455598217)) (node (lf 827469) (lf 738665112659066888) (lf 827469) (lf 827469))) (node (node (lf 10403111059) (lf 13422878792) (lf 10403111059) (lf 10403111059)) (node (lf 169328347856932) (lf 128656283091016) (lf 169328347856932) (lf 169328347856932)) (node (lf 123709085524113) (lf 1026930672914759752) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523800679) (lf 8191020978444014092300) (lf 8523800679) (lf 8523800679))) (node (node (lf 846763051944411276) (lf 94567328743468) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 104465551409306) (lf 1008892084881031196) (lf 104465551409306) (lf 104465551409306)) (node (lf 122610245001371) (lf 9371972926716181774420) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293443) (lf 7305649324896429572116) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3309887) (lf 891802893152731172) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 1026937272601968724) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377215173) (lf 9150638997438796218412) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 6272523563778688778248) (lf 1892455) (lf 1892455))) (node (node (lf 385055) (lf 3244399) (lf 122058139566174) (lf 385055)) (node (lf 7449468967) (lf 109962706092076) (lf 7449468967) (lf 7449468967)) (node (lf 981897982089117834) (lf 1026920777310191670) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17114718443) (lf 7453250292487068925960) (lf 17114718443) (lf 17114718443))) (node (node (lf 117110136348821) (lf 15033171979) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638307581975) (lf 126458065109076) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569875) (lf 8634103157169387765832) (lf 14698569875) (lf 14698569875)) (node (lf 25233924214) (lf 828753600296828940) (lf 25233924214) (lf 25233924214))) (node (node (lf 6375858207) (lf 98961147199499) (lf 6375858207) (lf 6375858207)) (node (lf 69823350956063) (lf 8486529180390187106332) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825498701911) (lf 1053968763756265558) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260685) (lf 101165002719252) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1105927) (lf 3457353) (lf 882796793409601574) (lf 1105927)) (node (lf 12416508041) (lf 139647305891926) (lf 12416508041) (lf 12416508041)) (node (lf 98530627489893313900199942) (lf 954862082686812212) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805189808295) (lf 7453151213295266594824) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695903) (lf 3473785) (lf 8781541999571487998020) (lf 1695903)) (node (lf 11215908654132681342992) (lf 12080300084) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1695823) (lf 954868679756578880) (lf 1695823) (lf 1695823)) (node (lf 17248690353) (lf 7674701293364533772296) (lf 17248690353) (lf 17248690353))) (node (node (lf 86871553228934) (lf 774704900767711243) (lf 86871553228934) (lf 86871553228934)) (node (lf 135802505322663) (lf 139652607492186) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232641470487) (lf 136347495612492) (lf 52232641470487) (lf 52232641470487)) (node (lf 1720444884563640382) (lf 101164465848332) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10625756967207314882576) (lf 100064618528822) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 17114325151) (lf 7379517379178834346028) (lf 17114325151) (lf 17114325151)) (node (lf 140202699612319) (lf 9371981940512506298464) (lf 140202699612319) (lf 140202699612319)) (node (lf 3293463) (lf 909808495569223700) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548871) (lf 3227943) (lf 7305793441184017317910) (lf 548871)) (node (lf 55528894275619) (lf 109960491532360) (lf 55528894275619) (lf 55528894275619)) (node (lf 1597507) (lf 1026915279751970860) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 1103466580496564236) (lf 7181475939) (lf 7181475939))) (node (node (lf 221195) (lf 3490135) (lf 7305766433879904206896) (lf 221195)) (node (lf 15771984035) (lf 1117018061242564708) (lf 15771984035) (lf 15771984035)) (node (lf 44535120437257) (lf 8634085131775761973300) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411962059) (lf 6125012661583527231496) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 936845489248239752) (lf 10470121500) (lf 999913473465630800) (lf 936845489248239752)) (node (lf 3557187603) (lf 119859653066816) (lf 3557187603) (lf 3557187603)) (node (lf 16040845519) (lf 1053947873035206720) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 5534689831825006821388) (lf 1859763) (lf 1859763))) (node (node (lf 1946378261) (lf 1053928083772227612) (lf 1946378261) (lf 1946378261)) (node (lf 12819341467) (lf 810733699934355484) (lf 12819341467) (lf 12819341467)) (node (lf 1794139) (lf 1144050653250650188) (lf 1794139) (lf 1794139)) (node (lf 17249018081) (lf 1071933684510949388) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1204363) (lf 3375413) (lf 7674728324857902694426) (lf 1204363)) (node (lf 15369412773) (lf 128649974611979) (lf 15369412773) (lf 15369412773)) (node (lf 55531042021443) (lf 8265123224305089069100) (lf 55531042021443) (lf 55531042021443)) (node (lf 6778806309) (lf 134701181108260) (lf 6778806309) (lf 6778806309))) (node (node (lf 95118293049477) (lf 3391845) (lf 999906881764573252) (lf 95118293049477)) (node (lf 846773498580123788) (lf 116558702215196) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1663051) (lf 981884780365316150) (lf 1663051) (lf 1663051)) (node (lf 69826438324327) (lf 7010510420318724866056) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14161240211) (lf 622603) (lf 14161240211) (lf 14161240211)) (node (lf 101716973740181) (lf 704588) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 1144024264971223112) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 7305586270103599759372) (lf 7986798647) (lf 7986798647))) (node (node (lf 8117414155484147122316) (lf 1008900880973791243) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548445) (lf 1116978477548535836) (lf 1548445) (lf 1548445)) (node (lf 990912328639266970) (lf 1026940568519524438) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3514795) (lf 828753600833699860) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 828759099599880230) (lf 4630683653)) (node (lf 15503515811) (lf 1117009263874179083) (lf 15503515811) (lf 15503515811)) (node (lf 1026937276696404162) (lf 8264961099116549947444) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 61029808365639) (lf 7305541231908302716936) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1187979) (lf 3342703) (lf 882809987549134910) (lf 1187979)) (node (lf 12819243183) (lf 119858310889516) (lf 12819243183) (lf 12819243183)) (node (lf 8634058124478159274122) (lf 8486484158687564480566) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 7453277314084833198088) (lf 16040911055) (lf 16040911055))) (node (node (lf 954862087519248530) (lf 15301640203) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105015777091763) (lf 14630469718) (lf 105015777091763) (lf 105015777091763)) (node (lf 186922681647124) (lf 116554004594764) (lf 186922681647124) (lf 186922681647124)) (node (lf 1153058410315284664) (lf 747674510937079820) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12819095703) (lf 981883680853491723) (lf 12819095703) (lf 12819095703)) (node (lf 12953575607) (lf 9150638988642703196188) (lf 12953575607) (lf 12953575607)) (node (lf 69825364451359) (lf 8412724223781565628506) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211535) (lf 7305793440084505690132) (lf 3211535) (lf 3211535)))) (node (node (node (lf 581639) (lf 3260747) (lf 891803992664358950) (lf 581639)) (node (lf 12416589961) (lf 1026940571136852058) (lf 12416589961) (lf 12416589961)) (node (lf 127007083520195) (lf 1026919677798481972) (lf 127007083520195) (lf 127007083520195)) (node (lf 1108012517094375590) (lf 8781316786604770230280) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1140957193) (lf 3219847) (lf 936856481612562500) (lf 1140957193)) (node (lf 11879702701) (lf 126455917625396) (lf 11879702701) (lf 11879702701)) (node (lf 7449747535) (lf 1026926274868248640) (lf 7449747535) (lf 7449747535)) (node (lf 140753461969072) (lf 7305793433487435923464) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1269787) (lf 864776894657298443) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 139653010145376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65427317907479) (lf 1053962166686400588) (lf 65427317907479) (lf 65427317907479)) (node (lf 141304358953151) (lf 7305793435686459179020) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 2885984291) (lf 1026920779927552054) (lf 2885984291) (lf 2885984291)) (node (lf 1581121) (lf 8264961094718503436332) (lf 1581121) (lf 1581121)) (node (lf 9371954918371161129118) (lf 8634112179761805312100) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244315) (lf 1071938082557460500) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 286739) (lf 3162411) (lf 7674737329858134196246) (lf 286739)) (node (lf 10773348923200854310916) (lf 1053952273028038728) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6644359235) (lf 1144008871808434220) (lf 6644359235) (lf 6644359235)) (node (lf 15504023779) (lf 1103478675661520916) (lf 15504023779) (lf 15504023779))) (node (node (lf 1269899) (lf 3490139) (lf 7674737344151785357360) (lf 1269899)) (node (lf 26941055131661) (lf 1117019160754192486) (lf 26941055131661) (lf 26941055131661)) (node (lf 12101424440460528091144) (lf 9150611980239078457396) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 130857656139978) (lf 7231817306008113594376) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 3422724115) (lf 12080701492) (lf 3422724115) (lf 3422724115)) (node (lf 12148170915) (lf 128655746220096) (lf 12148170915) (lf 12148170915)) (node (lf 101553310987325458780586000) (lf 8634085138372831739968) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007269) (lf 6272559594774731063308) (lf 2007269) (lf 2007269))) (node (node (lf 1279038238836817932) (lf 1116978478823964700) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819259563) (lf 8633895967397272535068) (lf 12819259563) (lf 12819259563)) (node (lf 1558297154224209946) (lf 9150566961834990714964) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 17248821441) (lf 6272586620770541846548) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597587) (lf 3522869) (lf 828753601907441700) (lf 1597587)) (node (lf 125905692565637) (lf 136348770959436) (lf 125905692565637) (lf 125905692565637)) (node (lf 55531042086981) (lf 8412724198492798189612) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139018789) (lf 1103503967650562116) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 774704907479523466) (lf 3309929) (lf 999907981276201030) (lf 774704907479523466)) (node (lf 3288719403) (lf 125354795368476) (lf 3288719403) (lf 3288719403)) (node (lf 99739700883462732043010058) (lf 1053942375476985910) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438291503) (lf 7674593206973476683784) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46732801187861) (lf 14228217940) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973625493) (lf 15435874380) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107619411) (lf 1008916274136924232) (lf 6107619411) (lf 6107619411)) (node (lf 16712130743) (lf 828747003226963980) (lf 16712130743) (lf 16712130743))) (node (node (lf 253975) (lf 1053936880133685292) (lf 253975) (lf 253975)) (node (lf 12685058221) (lf 8412670146501176623132) (lf 12685058221) (lf 12685058221)) (node (lf 14832853149) (lf 1035951066443415638) (lf 14832853149) (lf 14832853149)) (node (lf 3211529) (lf 765693307493105684) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 909828290939273254) (lf 11074084997)) (node (lf 127005875298467) (lf 123151745466379) (lf 127005875298467) (lf 127005875298467)) (node (lf 1026937276495052932) (lf 7822284277342989189172) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108203214782563847118798918) (lf 5534689829625983565832) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1695889) (lf 3424627) (lf 8781541996272953114686) (lf 1695889)) (node (lf 16040452267) (lf 128654404042796) (lf 16040452267) (lf 16040452267)) (node (lf 5167996997) (lf 8634103147273783115830) (lf 5167996997) (lf 5167996997)) (node (lf 140203773485287) (lf 909828288926007304) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1237015) (lf 15436177510) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 15704342614) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832804051) (lf 1035944469373550668) (lf 14832804051) (lf 14832804051)) (node (lf 2007261) (lf 7453250294686092181516) (lf 2007261) (lf 2007261))) (node (node (lf 6509813789) (lf 1144013269854748683) (lf 6509813789) (lf 6509813789)) (node (lf 106115691372703) (lf 7822230229749414133804) (lf 106115691372703) (lf 106115691372703)) (node (lf 105785658228184424664121374) (lf 8486529214475047567450) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326223) (lf 882786897804951572) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1630343) (lf 3178833) (lf 999890383721447462) (lf 1630343)) (node (lf 101166882275464) (lf 1144034160575987723) (lf 101166882275464) (lf 101166882275464)) (node (lf 8486430125394151096454) (lf 8412670159695316156468) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273498697) (lf 6272568599774962565128) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 139273) (lf 3408255) (lf 909835983359918150) (lf 139273)) (node (lf 12953460909) (lf 109963377180726) (lf 12953460909) (lf 12953460909)) (node (lf 6375989319) (lf 1144019866924712000) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 882780300735184904) (lf 811091) (lf 811091))) (node (node (lf 10404368998033136959498) (lf 85771235721244) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9076653868811560468630) (lf 139653278580836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104419007622332438) (lf 1053965465221333068) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140204310388927) (lf 7453376395475658784780) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6644097059) (lf 900825483422728203) (lf 6644097059) (lf 6644097059)) (node (lf 106115691421873) (lf 864785691555921964) (lf 106115691421873) (lf 106115691421873)) (node (lf 6510338129) (lf 9371999957110039068772) (lf 6510338129) (lf 6510338129)) (node (lf 3391773) (lf 7305604289999667413014) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1106053) (lf 3309867) (lf 936831192845123606) (lf 1106053)) (node (lf 15369281699) (lf 116557292929100) (lf 15369281699) (lf 15369281699)) (node (lf 15235326147) (lf 8634031084182186917932) (lf 15235326147) (lf 15235326147)) (node (lf 15772475619) (lf 1103503964429336596) (lf 15772475619) (lf 15772475619))) (node (node (lf 24740957921293) (lf 3318163) (lf 882809992917844030) (lf 24740957921293)) (node (lf 97318390292645) (lf 1144042956669141003) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399367) (lf 7822284278442500816950) (lf 14027399367) (lf 14027399367)) (node (lf 1071985919098699946) (lf 693629116385280008) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10134659219) (lf 12214951990) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 13422477384) (lf 12282388627) (lf 12282388627)) (node (lf 123709085573321) (lf 9150639008433912496192) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523817079) (lf 7231790286609372577804) (lf 8523817079) (lf 8523817079))) (node (node (lf 103914386186381) (lf 864785695783780396) (lf 103914386186381) (lf 103914386186381)) (node (lf 104466222563498) (lf 8412616103305648078876) (lf 104466222563498) (lf 104466222563498)) (node (lf 122610379350171) (lf 9371954912317672259668) (lf 122610379350171) (lf 122610379350171)) (node (lf 3219847) (lf 7453178241490100633620) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 3473719) (lf 8191237164420267802660) (lf 872488965)) (node (lf 30239724199971) (lf 116554004594699) (lf 30239724199971) (lf 30239724199971)) (node (lf 97926681115941660810297348) (lf 9150611975841031946284) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 134155788370116) (lf 5534653800828964536328) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 385041) (lf 3457387) (lf 111063023288394) (lf 385041)) (node (lf 3154468903) (lf 139648446742556) (lf 3154468903) (lf 3154468903)) (node (lf 120410416439491) (lf 8412670160794827784246) (lf 120410416439491) (lf 120410416439491)) (node (lf 13503584176538449985582) (lf 6494019600652427411464) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 117108525670547) (lf 14630838362) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002839869819446395028) (lf 14227783764) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698586323) (lf 8412697192288196706376) (lf 14698586323) (lf 14698586323)) (node (lf 1144050661371723958) (lf 7674539165976971395084) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 4228112411) (lf 819754091852234763) (lf 4228112411) (lf 4228112411)) (node (lf 35738356211759) (lf 1053928081825906716) (lf 35738356211759) (lf 35738356211759)) (node (lf 1008927827197329564) (lf 1035953265466703958) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3326217) (lf 891813891221798932) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221601413) (lf 3260743) (lf 1071957877524906022) (lf 13221601413)) (node (lf 12416508069) (lf 126452897726550) (lf 12416508069) (lf 12416508069)) (node (lf 47834058006599) (lf 900818887292551220) (lf 47834058006599) (lf 47834058006599)) (node (lf 127008828350631) (lf 6272559592575707807752) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302663) (lf 3375481) (lf 7453376426261984362564) (lf 1302663)) (node (lf 8781505959783715651750) (lf 105565196386356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388872717) (lf 9150639002936354357302) (lf 44535388872717) (lf 44535388872717)) (node (lf 9372022478413690945710) (lf 1071957875511640072) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10256777031044682629126) (lf 16643981323) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135802102669463) (lf 125358956118106) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832803989) (lf 123151745466444) (lf 14832803989) (lf 14832803989)) (node (lf 2089087) (lf 8781415867995595816972) (lf 2089087) (lf 2089087))) (node (node (lf 6510092317) (lf 900819990092513334) (lf 6510092317) (lf 6510092317)) (node (lf 12819292335) (lf 8412526040109193527340) (lf 12819292335) (lf 12819292335)) (node (lf 123710025195679) (lf 9371981937213971415130) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162391) (lf 8191246162823429537812) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9740205138888510980100) (lf 3342673) (lf 101166479114282) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 1117015861950873696) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1646665) (lf 1026919677798563892) (lf 1646665) (lf 1646665)) (node (lf 1621353597059760200) (lf 7231799291609604079624) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 663569) (lf 3539327) (lf 8781587036667273412678) (lf 663569)) (node (lf 12953460909) (lf 123157516910646) (lf 12953460909) (lf 12953460909)) (node (lf 14027448519) (lf 8412670166292385923136) (lf 14027448519) (lf 14027448519)) (node (lf 2023669) (lf 891787499989942280) (lf 2023669) (lf 2023669))) (node (node (lf 120407060603027) (lf 85770967367708) (lf 120407060603027) (lf 120407060603027)) (node (lf 136902151184567) (lf 136355146301546) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711852233) (lf 1053967664244621388) (lf 16711852233) (lf 16711852233)) (node (lf 1153061708850118846) (lf 8781541968785162420236) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 15235063971) (lf 981890277923356683) (lf 15235063971) (lf 15235063971)) (node (lf 106115557171377) (lf 8633941012189639344172) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101321425) (lf 1103463281693196296) (lf 15101321425) (lf 15101321425)) (node (lf 3211553) (lf 8191102048734865047574) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 155653) (lf 3227941) (lf 101165136936982) (lf 155653)) (node (lf 15235113123) (lf 1116998270033264704) (lf 15235113123) (lf 15235113123)) (node (lf 1153027620231151792) (lf 94563771973676) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1153045214564942032) (lf 1103503963624030216) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 900799099506311300) (lf 3539285) (lf 909820590197129258) (lf 900799099506311300)) (node (lf 15772000427) (lf 1053967664244621323) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453641) (lf 8486484157588052852788) (lf 44535120453641) (lf 44535120453641)) (node (lf 7181262891) (lf 675614717875765256) (lf 7181262891) (lf 7181262891))) (node (node (lf 11879456905) (lf 10469212167) (lf 936859780147445834) (lf 11879456905)) (node (lf 1466419) (lf 12885524544) (lf 1466419) (lf 1466419)) (node (lf 16040714443) (lf 981890277923536960) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 8191291192222633558024) (lf 2023635) (lf 2023635))) (node (node (lf 14698111123) (lf 1026906486276390940) (lf 14698111123) (lf 14698111123)) (node (lf 1116998273120780468) (lf 774704903586414620) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16644735176) (lf 1144040757645852748) (lf 16644735176) (lf 16644735176)) (node (lf 17249067233) (lf 936825695286984716) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1204359) (lf 3260721) (lf 101165405372442) (lf 1204359)) (node (lf 11611185285) (lf 123151745384459) (lf 11611185285) (lf 11611185285)) (node (lf 15235375299) (lf 1035922479141011500) (lf 15235375299) (lf 15235375299)) (node (lf 8634112179769926238370) (lf 1103475377529241626) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 81000834017446539126980612) (lf 3490145) (lf 1071961177267748926) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 105563585773596) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490495625) (lf 8633977046484216512566) (lf 13490495625) (lf 13490495625)) (node (lf 827437) (lf 6272640657369000624136) (lf 827437) (lf 827437))) (node (node (lf 12013723795) (lf 13422362635) (lf 12013723795) (lf 12013723795)) (node (lf 169328347856916) (lf 136352864600136) (lf 169328347856916) (lf 169328347856916)) (node (lf 14027399313) (lf 1035937872303718472) (lf 14027399313) (lf 14027399313)) (node (lf 8523800663) (lf 666609717644263436) (lf 8523800663) (lf 8523800663))) (node (node (lf 990878240020267148) (lf 954857684640038923) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1581245) (lf 1026906483658948636) (lf 1581245) (lf 1581245)) (node (lf 999920078253867210) (lf 9150639019429028773972) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3318163) (lf 7453223277486374420500) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 936838889426518052) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 1035944471588290644) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111478853765) (lf 9371999926323713490988) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029942616135) (lf 6493884492663606050824) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 647199) (lf 3260783) (lf 1071978769453793374) (lf 647199)) (node (lf 7449600047) (lf 11543347244) (lf 7449600047) (lf 7449600047)) (node (lf 1053955576127045770) (lf 1035927976699150390) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943823) (lf 8191120055436793167880) (lf 16040943823) (lf 16040943823))) (node (node (lf 117110136283269) (lf 15033524320) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512784544503578662) (lf 128657088397396) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 981901281160872082) (lf 9150611991234194735176) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 25233924200) (lf 7305658327697637818380) (lf 25233924200) (lf 25233924200))) (node (node (lf 10671579287) (lf 954862082686615563) (lf 10671579287) (lf 10671579287)) (node (lf 11732417495893667069982) (lf 8634103132980131954716) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 69825498701903) (lf 1144040757645852758) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293453) (lf 7231979442191768993812) (lf 3293453) (lf 3293453)))) (node (node (node (lf 73735) (lf 3162443) (lf 7453376409769309945894) (lf 73735)) (node (lf 12416589989) (lf 1008926169741606923) (lf 12416589989) (lf 12416589989)) (node (lf 98531217785703672605851654) (lf 98961818484788) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720846534) (lf 7674512142180183867400) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1695919) (lf 3506553) (lf 7674755369545411149892) (lf 1695919)) (node (lf 1369121227842879504) (lf 119858847760436) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5436465227) (lf 105558888251456) (lf 5436465227) (lf 5436465227)) (node (lf 17181819088) (lf 8191210127429340741640) (lf 17181819088) (lf 17181819088))) (node (node (lf 100065692762246) (lf 810733698323546123) (lf 100065692762246) (lf 100065692762246)) (node (lf 135802505322647) (lf 125359358771296) (lf 135802505322647) (lf 135802505322647)) (node (lf 47834326425623) (lf 139646433149004) (lf 47834326425623) (lf 47834326425623)) (node (lf 1720444884563509310) (lf 7305766414088694906892) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1297089473536049168) (lf 100061329932299) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 140200551833775) (lf 819749695282135084) (lf 140200551833775) (lf 140200551833775)) (node (lf 1144037465621479630) (lf 9150639026026098540640) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3326231) (lf 8781559987581718446100) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 155659) (lf 3260711) (lf 7674728322658879438870) (lf 155659)) (node (lf 29140078338053) (lf 109960223178824) (lf 29140078338053) (lf 29140078338053)) (node (lf 4765294659) (lf 1035922479140929580) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 1103475376589717516) (lf 7181492323) (lf 7181492323))) (node (node (lf 352267) (lf 3359067) (lf 7305793455477668479024) (lf 352267)) (node (lf 8633859947400709554314) (lf 1144039658134208523) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 9371954894725486215220) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407411962027) (lf 6272586614173472079880) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1204243) (lf 11543830572) (lf 1071971067906293840) (lf 1204243)) (node (lf 3691405347) (lf 123158187999296) (lf 3691405347) (lf 3691405347)) (node (lf 1712209) (lf 8265123235300205346880) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 5682263784414951669772) (lf 1728691) (lf 1728691))) (node (node (lf 1946378253) (lf 1053928081825431563) (lf 1946378253) (lf 1946378253)) (node (lf 12685041835) (lf 8633886960198017777692) (lf 12685041835) (lf 12685041835)) (node (lf 52232909840411) (lf 1026937269984608340) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018049) (lf 7305586274501646270484) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1335435) (lf 3391797) (lf 882790196339834906) (lf 1335435)) (node (lf 15369281669) (lf 128652189450316) (lf 15369281669) (lf 15369281669)) (node (lf 46734412161093) (lf 8412697176895033917484) (lf 46734412161093) (lf 46734412161093)) (node (lf 55531981545509) (lf 134702523793446) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 6346382602072256233604) (lf 3457383) (lf 107764488405060) (lf 6346382602072256233604)) (node (lf 846771849111306380) (lf 10469687324) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 50033081294923) (lf 1008906378532192310) (lf 50033081294923) (lf 50033081294923)) (node (lf 61030076833839) (lf 7231871349203642138632) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7748434236364146507923) (lf 1138764) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 14630469708) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 8412670170690432434248) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 675616916899020812) (lf 7986667575) (lf 7986667575))) (node (node (lf 990895282651824268) (lf 1026915279751708683) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12953559221) (lf 1144000075715411996) (lf 12953559221) (lf 12953559221)) (node (lf 999919527894007962) (lf 1035947767908483158) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3547567) (lf 747678908983590932) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 855785095410728998) (lf 4630814725)) (node (lf 12282355879) (lf 1117009265149542484) (lf 12282355879) (lf 12282355879)) (node (lf 954873085387358340) (lf 8486322028001467220020) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61029808365607) (lf 7453115184498247565320) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1187975) (lf 3482023) (lf 7674737351848366751806) (lf 1187975)) (node (lf 16040468655) (lf 123156845821996) (lf 16040468655) (lf 16040468655)) (node (lf 44535388921925) (lf 8412724203990356328502) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911023) (lf 855785093397463048) (lf 16040911023) (lf 16040911023))) (node (node (lf 954862087049461892) (lf 15301959780) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107957927) (lf 15033172054) (lf 101717107957927) (lf 101717107957927)) (node (lf 1531270608053633044) (lf 981901273039798348) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2105589) (lf 8781397853597086302220) (lf 2105589) (lf 2105589))) (node (node (lf 14966579351) (lf 1026919677798285323) (lf 14966579351) (lf 14966579351)) (node (lf 12953575599) (lf 9371999917527620468764) (lf 12953575599) (lf 12953575599)) (node (lf 69825364418639) (lf 8486511200076538052698) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244303) (lf 7453367392674450538516) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1122439) (lf 3293515) (lf 909818391173873702) (lf 1122439)) (node (lf 101166882275492) (lf 1053962166686400523) (lf 101166882275492) (lf 101166882275492)) (node (lf 127007486189767) (lf 1035926877187440692) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108016365720617126) (lf 5682272789415183171592) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 139277) (lf 3416479) (lf 999906876395864132) (lf 139277)) (node (lf 11879702701) (lf 128654940913716) (lf 11879702701) (lf 11879702701)) (node (lf 5302214727) (lf 1035933474257207360) (lf 5302214727) (lf 5302214727)) (node (lf 17181573296) (lf 7453367386077380771848) (lf 17181573296) (lf 17181573296))) (node (node (lf 10404098780955983101962) (lf 85767007469575) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9076653869361651925142) (lf 126459138850916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426780905495) (lf 1117012562409111628) (lf 65426780905495) (lf 65426780905495)) (node (lf 141304358887647) (lf 7453367388276404027404) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 6644080675) (lf 1035927978913873974) (lf 6644080675) (lf 6644080675)) (node (lf 4362592305) (lf 8412535047308448284716) (lf 4362592305) (lf 4362592305)) (node (lf 1144037465621381278) (lf 9150621013826612281444) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3277083) (lf 6125012669280108625942) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548883) (lf 3195179) (lf 8191246163922941165590) (lf 548883)) (node (lf 10773348927598900822020) (lf 1117002667811340360) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13356277955) (lf 8043735273822407524396) (lf 13356277955) (lf 13356277955)) (node (lf 15772459235) (lf 134702523645972) (lf 15772459235) (lf 15772459235))) (node (node (lf 1400971) (lf 3539291) (lf 8191246178216592326704) (lf 1400971)) (node (lf 24741897609229) (lf 1144040758518464614) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614661) (lf 9371972909123995729972) (lf 114912455614661) (lf 114912455614661)) (node (lf 130857656139946) (lf 7305604282303086018568) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 5570207763) (lf 12080734260) (lf 5570207763) (lf 5570207763)) (node (lf 12148170899) (lf 139650862661696) (lf 12148170899) (lf 12148170899)) (node (lf 12396576851988690042896) (lf 8486529200181396406336) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007253) (lf 6493920523659648335884) (lf 2007253) (lf 2007253))) (node (node (lf 86322065875085) (lf 810742494416699403) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819259547) (lf 864776895462899740) (lf 12819259547) (lf 12819259547)) (node (lf 1558295504352788506) (lf 8412724220483030745172) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162371) (lf 828747003763834900) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597603) (lf 3359031) (lf 101166076461092) (lf 1597603)) (node (lf 125906229436549) (lf 139646433067019) (lf 125906229436549) (lf 125906229436549)) (node (lf 55531042021381) (lf 8634085127377715462188) (lf 55531042021381) (lf 55531042021381)) (node (lf 6778560549) (lf 1103503967784779846) (lf 6778560549) (lf 6778560549))) (node (node (lf 774704907278172292) (lf 3342697) (lf 108864000032838) (lf 774704907278172292)) (node (lf 3288719399) (lf 126454307012636) (lf 3288719399) (lf 3288719399)) (node (lf 99740291179273090748661770) (lf 1116992771199696950) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503584176538450182222) (lf 8191102041038283653128) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 46732801122309) (lf 1106006) (lf 46732801122309) (lf 46732801122309)) (node (lf 103915996881045) (lf 15704342604) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839151171) (lf 1026930672914841672) (lf 5839151171) (lf 5839151171)) (node (lf 17114783975) (lf 7231817308207136849932) (lf 17114783975) (lf 17114783975))) (node (node (lf 516127) (lf 1116987274648551468) (lf 516127) (lf 516127)) (node (lf 12685058205) (lf 8634031075386093895708) (lf 12685058205) (lf 12685058205)) (node (lf 15101305045) (lf 1053965465221333078) (lf 15101305045) (lf 15101305045)) (node (lf 3227913) (lf 828759098391920660) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221568645) (lf 3162439) (lf 936849888703545382) (lf 13221568645)) (node (lf 127005875364007) (lf 123154631229526) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026937276696404100) (lf 8043645206227906461748) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 108203214755541699262988326) (lf 5682263782215928414216) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1302667) (lf 3506547) (lf 936853183077679166) (lf 1302667)) (node (lf 12819226791) (lf 136350985551916) (lf 12819226791) (lf 12819226791)) (node (lf 42336231399437) (lf 9150611981338590085174) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773485263) (lf 936849886690279432) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 47832446984211) (lf 15704580202) (lf 47832446984211) (lf 47832446984211)) (node (lf 135802505339063) (lf 16643981398) (lf 135802505339063) (lf 135802505339063)) (node (lf 14295916741) (lf 1053958868151468108) (lf 14295916741) (lf 14295916741)) (node (lf 2007229) (lf 7674611223571009454092) (lf 2007229) (lf 2007229))) (node (node (lf 6510092319) (lf 864791193073483830) (lf 6510092319) (lf 6510092319)) (node (lf 140200686117047) (lf 810742496698466348) (lf 140200686117047) (lf 140200686117047)) (node (lf 105785658223678075989245982) (lf 8634103167064992415834) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178773) (lf 8781532965983954173972) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1122313) (lf 3211601) (lf 8781650069469870669862) (lf 1122313)) (node (lf 101166882259080) (lf 1026943867054456843) (lf 101166882259080) (lf 101166882259080)) (node (lf 1035937878814244998) (lf 9150539922645040398388) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500755017) (lf 6493929528659879837704) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3288473609) (lf 3441023) (lf 8781560015069509140550) (lf 3288473609)) (node (lf 11879686289) (lf 12214435894) (lf 11879686289) (lf 11879686289)) (node (lf 7449731143) (lf 954868679890862144) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 7453376393276635529224) (lf 811059) (lf 811059))) (node (node (lf 10671595675) (lf 954848891969896476) (lf 10671595675) (lf 10671595675)) (node (lf 106115288719541) (lf 128658296356966) (lf 106115288719541) (lf 106115288719541)) (node (lf 12618104422856248573974) (lf 1117015860944044108) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140204310257855) (lf 7674737324360576057356) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 11208532131) (lf 105558217064455) (lf 11208532131) (lf 11208532131)) (node (lf 106115691389105) (lf 7822284272944942678060) (lf 106115691389105) (lf 106115691389105)) (node (lf 193520556818512) (lf 9150639029324633423974) (lf 193520556818512) (lf 193520556818512)) (node (lf 3440925) (lf 8191048005539336503318) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138821) (lf 3326251) (lf 999881587628425238) (lf 1138821)) (node (lf 99517413499043) (lf 116553870311435) (lf 99517413499043) (lf 99517413499043)) (node (lf 13624729795) (lf 9150539918246993887276) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 1103512760522489876) (lf 15504007363) (lf 15504007363))) (node (node (lf 42334217707533) (lf 3342687) (lf 891817192172601406) (lf 42334217707533)) (node (lf 97318390292621) (lf 1144050654123114616) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455614601) (lf 864791189785149494) (lf 114912455614601) (lf 114912455614601)) (node (lf 876645) (lf 7305649318299359805448) (lf 876645) (lf 876645))) (node (node (lf 10403094675) (lf 12886007872) (lf 10403094675) (lf 10403094675)) (node (lf 1466531) (lf 119860189937736) (lf 1466531) (lf 1466531)) (node (lf 14027448521) (lf 9371999937318829768768) (lf 14027448521) (lf 14027448521)) (node (lf 8121147495) (lf 7305577262904345001996) (lf 8121147495) (lf 8121147495))) (node (node (lf 121506572230797) (lf 900814492534374444) (lf 121506572230797) (lf 121506572230797)) (node (lf 104466222563482) (lf 8633977032190565351452) (lf 104466222563482) (lf 104466222563482)) (node (lf 121510733373595) (lf 8486529211176512684116) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227907) (lf 7674539170375017906196) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409359877) (lf 3522871) (lf 882795693897973796) (lf 1409359877)) (node (lf 56628540137507) (lf 981901276059746388) (lf 56628540137507) (lf 56628540137507)) (node (lf 117111478853827) (lf 9371972904725949218860) (lf 117111478853827) (lf 117111478853827)) (node (lf 134155788370084) (lf 5682227753418909384712) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 647185) (lf 3506539) (lf 999913478834339920) (lf 647185)) (node (lf 4228243499) (lf 98967589650476) (lf 4228243499) (lf 4228243499)) (node (lf 129206509461699) (lf 8486457137089800208438) (lf 129206509461699) (lf 129206509461699)) (node (lf 13503584176538181550126) (lf 828755799051681800) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 117110136283283) (lf 14630469643) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857884217955877012) (lf 119860995244116) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916739) (lf 9371927884122838220872) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 693631315408535564) (lf 2039929) (lf 2039929))) (node (node (lf 6375596059) (lf 864790088797028363) (lf 6375596059) (lf 6375596059)) (node (lf 35738356211743) (lf 1144000075715493916) (lf 35738356211743) (lf 35738356211743)) (node (lf 1826911) (lf 1053967664244621398) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 909828289731313684) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074183301) (lf 3293511) (lf 7305766428382346068006) (lf 11074183301)) (node (lf 11208532105) (lf 128649974693899) (lf 11208532105) (lf 11208532105)) (node (lf 56630687899719) (lf 8043681235024925491252) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941383) (lf 828743704423596040) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433735) (lf 3408249) (lf 7674737355146901635140) (lf 1433735)) (node (lf 1450033) (lf 109963242962996) (lf 1450033) (lf 1450033)) (node (lf 5436448781) (lf 9371999931821271629878) (lf 5436448781) (lf 5436448781)) (node (lf 17248936145) (lf 7231979435594699227144) (lf 17248936145) (lf 17248936145))) (node (node (lf 84023517546408279781031942) (lf 16644137080) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642841255) (lf 126458467762266) (lf 105015642841255) (lf 105015642841255)) (node (lf 14295802005) (lf 125351037157452) (lf 14295802005) (lf 14295802005)) (node (lf 69826975096895) (lf 7453277316283856453644) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 6510092305) (lf 100060658843659) (lf 6510092305) (lf 6510092305)) (node (lf 12819292319) (lf 8633886968994110799916) (lf 12819292319) (lf 12819292319)) (node (lf 140202833862863) (lf 9372063002007264231514) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211543) (lf 891794097059708948) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1188989884648439812) (lf 3375445) (lf 7305793452179133595690) (lf 1188989884648439812)) (node (lf 10994736874783047434250) (lf 1117015862219309152) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 44535120453701) (lf 1035926877187522612) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621361843598311496) (lf 7305586267904576503816) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 5436219409) (lf 1105931) (lf 999907975907491910) (lf 5436219409)) (node (lf 11879686289) (lf 125356540198966) (lf 11879686289) (lf 11879686289)) (node (lf 14966989007) (lf 8486457142587358347328) (lf 14966989007) (lf 14966989007)) (node (lf 2007267) (lf 8781541966586139164680) (lf 2007267) (lf 2007267))) (node (node (lf 14698127515) (lf 85767678558219) (lf 14698127515) (lf 14698127515)) (node (lf 16711622839) (lf 139653681234026) (lf 16711622839) (lf 16711622839)) (node (lf 16711950537) (lf 1117018059967332428) (lf 16711950537) (lf 16711950537)) (node (lf 1153061708849987774) (lf 7674755338759085572108) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 11476983971) (lf 1008911876090232843) (lf 11476983971) (lf 11476983971)) (node (lf 141300197695665) (lf 900814488574951468) (lf 141300197695665) (lf 141300197695665)) (node (lf 17248821471) (lf 1103464381204840456) (lf 17248821471) (lf 17248821471)) (node (lf 3244321) (lf 792716004769005590) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 286725) (lf 3162407) (lf 7305766419586253045782) (lf 286725)) (node (lf 8338730055520019054755) (lf 1144019866924613643) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1153027620231119024) (lf 981879282807177260) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1859683) (lf 134699302060040) (lf 1859683) (lf 1859683))) (node (node (lf 1138699) (lf 3359063) (lf 891813893100847152) (lf 1138699)) (node (lf 11745452195) (lf 1117018060974129252) (lf 11745452195) (lf 11745452195)) (node (lf 57729259986953) (lf 9150566944242804670516) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076604459) (lf 8781325793804024987656) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14026940553) (lf 10470088732) (lf 999910174930747466) (lf 14026940553)) (node (lf 3691421747) (lf 116561118134336) (lf 3691421747) (lf 3691421747)) (node (lf 14966972615) (lf 1008911876090413120) (lf 14966972615) (lf 14966972615)) (node (lf 2023603) (lf 936823496263729160) (lf 2023603) (lf 2023603))) (node (node (lf 8043492070650799079562) (lf 1035913685262712860) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819341491) (lf 8412490002516081475612) (lf 12819341491) (lf 12819341491)) (node (lf 16644833480) (lf 1117021358502264908) (lf 16644833480) (lf 16644833480)) (node (lf 17249067201) (lf 999876090070286348) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1335431) (lf 3309873) (lf 7453340374375221149722) (lf 1335431)) (node (lf 15369347237) (lf 125351037075467) (lf 15369347237) (lf 15369347237)) (node (lf 8338874188302428700867) (lf 1053936877918928940) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 1103492969715548186) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017453136398098442) (lf 3514795) (lf 891820490707484740) (lf 81000834017453136398098442)) (node (lf 846773498580123812) (lf 109961632350236) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14027399305) (lf 954863182198439990) (lf 14027399305) (lf 14027399305)) (node (lf 630829) (lf 6494001586253917896712) (lf 630829) (lf 630829))) (node (node (lf 14161207443) (lf 13422911560) (lf 14161207443) (lf 14161207443)) (node (lf 1387137825643986964) (lf 139651399532616) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101206673) (lf 1053952271081635912) (lf 15101206673) (lf 15101206673)) (node (lf 8523800631) (lf 8781316788803793485836) (lf 8523800631) (lf 8523800631))) (node (node (lf 990895282651873428) (lf 94567060389932) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548469) (lf 1035913683047907356) (lf 1548469) (lf 1548469)) (node (lf 999920078253867162) (lf 9371999948313946046548) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3350935) (lf 7674584206371291693076) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3408193) (lf 999889284209819684) (lf 4630618117)) (node (lf 10847144912193109417990) (lf 1053958868151468043) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125907571875973) (lf 9372062976718496792620) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029942616103) (lf 7010393326728413020168) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 647215) (lf 3285391) (lf 130854232637544) (lf 647215)) (node (lf 11879702699) (lf 116559775957036) (lf 11879702699) (lf 11879702699)) (node (lf 1053962173398212746) (lf 1144014369366655030) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16040943791) (lf 765686710423339016) (lf 16040943791) (lf 16040943791))) (node (node (lf 810733704834072708) (lf 15301640199) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11437512784544503578646) (lf 136353669906516) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1744981) (lf 9371972920119112007752) (lf 1744981) (lf 1744981)) (node (lf 16712130745) (lf 7453232280287582666764) (lf 16712130745) (lf 16712130745))) (node (node (lf 12819095707) (lf 98965106901044) (lf 12819095707) (lf 12819095707)) (node (lf 11732696719620923834398) (lf 9371972895929856196636) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 69825498701855) (lf 1117021358502264918) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326221) (lf 7305766418486741418004) (lf 3326221) (lf 3326221)))) (node (node (node (lf 188423) (lf 3195211) (lf 7674737338654227218470) (lf 188423)) (node (lf 11879620745) (lf 1026940568519524359) (lf 11879620745) (lf 11879620745)) (node (lf 98531217821735768226848774) (lf 981883680853688372) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108016365720846502) (lf 8191020976244990836744) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 7600842271574581133446) (lf 3539321) (lf 909834883848290372) (lf 7600842271574581133446)) (node (lf 11215908654132681342992) (lf 123157382692916) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5436465223) (lf 981890277923455040) (lf 5436465223) (lf 5436465223)) (node (lf 17181819056) (lf 855758702970912776) (lf 17181819056) (lf 17181819056))) (node (node (lf 100066162565254) (lf 819740903148535836) (lf 100066162565254) (lf 100066162565254)) (node (lf 135801968320663) (lf 126458870415456) (lf 135801968320663) (lf 135801968320663)) (node (lf 65427317907527) (lf 1008926169741606988) (lf 65427317907527) (lf 65427317907527)) (node (lf 141304358953199) (lf 7453340366678639755276) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1335331) (lf 981884780365135883) (lf 1335331) (lf 1335331)) (node (lf 140200551833759) (lf 7822239236948668891180) (lf 140200551833759) (lf 140200551833759)) (node (lf 1008928926708908190) (lf 9371999954911015813216) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162395) (lf 936830093333495828) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 286731) (lf 3309863) (lf 882787997316579350) (lf 286731)) (node (lf 55528894341157) (lf 1026930675263766600) (lf 55528894341157) (lf 55528894341157)) (node (lf 5033730115) (lf 1053936877918847020) (lf 5033730115) (lf 5033730115)) (node (lf 6913024067) (lf 1103490769752735756) (lf 6913024067) (lf 6913024067))) (node (node (lf 614411) (lf 3391835) (lf 7674728336952530599984) (lf 614411)) (node (lf 1417261) (lf 1144039659006836836) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 8486529193584326639668) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407411765419) (lf 6493947543058389352456) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1543675923) (lf 11543085067) (lf 1071978764487688286) (lf 1543675923)) (node (lf 12282405043) (lf 125357211287616) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412365) (lf 8412697187890150195264) (lf 53331750412365) (lf 53331750412365)) (node (lf 1108019663920054450) (lf 6051198665889813790732) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 15944730714125) (lf 1053928084040663068) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685041819) (lf 819740899189112860) (lf 12685041819) (lf 12685041819)) (node (lf 1558297154224275530) (lf 1117009263874195540) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 2105569) (lf 675621314945531924) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1597579) (lf 3424565) (lf 7674737332057157451802) (lf 1597579)) (node (lf 99517413499013) (lf 136348502523980) (lf 99517413499013) (lf 99517413499013)) (node (lf 55530505183301) (lf 8634058105779951190060) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047258181) (lf 134703463465030) (lf 7047258181) (lf 7047258181))) (node (node (lf 702640716170477700) (lf 3178857) (lf 909835988728627270) (lf 702640716170477700)) (node (lf 846773498580074636) (lf 119857237147676) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 58829979623499) (lf 1026920777310109750) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324303) (lf 7305658325498614562824) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1220629) (lf 14228185172) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 15033172044) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107603027) (lf 9150539933640156676168) (lf 6107603027) (lf 6107603027)) (node (lf 17114800375) (lf 6125012663782550487052) (lf 17114800375) (lf 17114800375))) (node (node (lf 1302559) (lf 1026915282369413164) (lf 1302559) (lf 1302559)) (node (lf 12953559213) (lf 954848888681562140) (lf 12953559213) (lf 12953559213)) (node (lf 15101305051) (lf 1117012562409111638) (lf 15101305051) (lf 15101305051)) (node (lf 3383707) (lf 7305676346494193844244) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 882806693175001126) (lf 9463472261)) (node (lf 15503581351) (lf 119856096297046) (lf 15503581351) (lf 15503581351)) (node (lf 1026930679425286276) (lf 9371765743541136310324) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 56631493189671) (lf 8190984947447971807240) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1302673) (lf 3359091) (lf 8191246185913173721150) (lf 1302673)) (node (lf 11745452199) (lf 125355869110316) (lf 11745452199) (lf 11745452199)) (node (lf 5436448843) (lf 8486511180285328752694) (lf 5436448843) (lf 5436448843)) (node (lf 17114718415) (lf 882806691161735176) (lf 17114718415) (lf 17114718415))) (node (node (lf 7822230220957683957892) (lf 15436144742) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107957911) (lf 15301640278) (lf 101717107957911) (lf 101717107957911)) (node (lf 1531270608053633044) (lf 1008922871206674508) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2105565) (lf 7010528436916257636364) (lf 2105565) (lf 2105565))) (node (node (lf 14966841503) (lf 1116991671687872523) (lf 14966841503) (lf 14966841503)) (node (lf 12953575583) (lf 7379508371979579588652) (lf 12953575583) (lf 12953575583)) (node (lf 69825364418591) (lf 8634085152666482901082) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260687) (lf 7674728321559367811092) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1237127) (lf 3342667) (lf 8781559997477323096102) (lf 1237127)) (node (lf 96768164659336) (lf 1117012562409111563) (lf 96768164659336) (lf 96768164659336)) (node (lf 127007486173379) (lf 1053941275965358132) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076870067985174806694) (lf 6051207670890045292552) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473613) (lf 3359103) (lf 7674755370644922777670) (lf 3288473613)) (node (lf 1450159) (lf 136351522422836) (lf 1450159) (lf 1450159)) (node (lf 6375989323) (lf 1053947873035124800) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 7674728314962298044424) (lf 974931) (lf 974931))) (node (node (lf 85232590831888008332066826) (lf 85770967285788) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076626847213796245654) (lf 128658162139236) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104422856248672326) (lf 1026943867054456908) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141304358887615) (lf 7674728317161321299980) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2886000675) (lf 1116992772475125814) (lf 2886000675) (lf 2886000675)) (node (lf 175926223028272) (lf 8633895976193365557292) (lf 175926223028272) (lf 175926223028272)) (node (lf 1144036915530023070) (lf 9371981942711529554020) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3326235) (lf 828747003898052630) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 548899) (lf 3244331) (lf 891795196571336726) (lf 548899)) (node (lf 11611185315) (lf 1117002668079775816) (lf 11611185315) (lf 11611185315)) (node (lf 13624713411) (lf 8265096202707324796972) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 1103486372243030036) (lf 15369789635) (lf 15369789635))) (node (node (lf 1663115) (lf 3244383) (lf 891809490222497840) (lf 1663115)) (node (lf 26941055082509) (lf 1117021358502264843) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512069) (lf 9371981916323250487348) (lf 13490512069) (lf 13490512069)) (node (lf 130857655943338) (lf 7674539163777948139528) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1812127763) (lf 12214919222) (lf 1812127763) (lf 1812127763)) (node (lf 1499315) (lf 13422395464) (lf 1499315) (lf 1499315)) (node (lf 12396644407632502292496) (lf 8634103152771341254720) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007221) (lf 828743704692031500) (lf 2007221) (lf 2007221))) (node (node (lf 103914386186389) (lf 819749693805658123) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819194011) (lf 8633941003393546321948) (lf 12819194011) (lf 12819194011)) (node (lf 12765570287405265141786) (lf 8634085149367948017748) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3187075) (lf 7231817312605183361044) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3408183) (lf 7305793448880598712356) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 139647305891916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 8486529189186280128556) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13134550210374361710628) (lf 134703462809670) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 139275) (lf 3391851) (lf 1071965575314260038) (lf 139275)) (node (lf 4228259887) (lf 128653330300956) (lf 4228259887) (lf 4228259887)) (node (lf 99740291233317385855918090) (lf 1144014369366573110) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13503584176538450182190) (lf 747672311913824264) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10182981046450943836164) (lf 704523) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9002857885867424759972) (lf 16643981388) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839151123) (lf 1144024264971305032) (lf 5839151123) (lf 5839151123)) (node (lf 17114783927) (lf 7305604284502109274124) (lf 17114783927) (lf 17114783927))) (node (node (lf 778271) (lf 1116987273641295883) (lf 778271) (lf 778271)) (node (lf 12684992669) (lf 981870486714236956) (lf 12684992669) (lf 12684992669)) (node (lf 15101304989) (lf 1117015860944044118) (lf 15101304989) (lf 15101304989)) (node (lf 3260681) (lf 855785094202769428) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000375941) (lf 3211591) (lf 999900283486847014) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 125353386082390) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 8633941016587685855284) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 6051198663690790535176) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433739) (lf 3539315) (lf 999903577860980798) (lf 1433739)) (node (lf 16040452263) (lf 139649520484396) (lf 16040452263) (lf 16040452263)) (node (lf 5167996941) (lf 9371972910223507357750) (lf 5167996941) (lf 5167996941)) (node (lf 140203773485231) (lf 999900281473581064) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 47832447049751) (lf 15704612970) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107859607) (lf 17046683734) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916693) (lf 1117009263874179148) (lf 14295916693) (lf 14295916693)) (node (lf 1810621) (lf 8191120057635816423436) (lf 1810621) (lf 1810621))) (node (node (lf 4362313745) (lf 864791188308672523) (lf 4362313745) (lf 4362313745)) (node (lf 140200686117039) (lf 8043591158634331406380) (lf 140200686117039) (lf 140200686117039)) (node (lf 123710025195727) (lf 9150612001129799385178) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195157) (lf 7453376399873705295892) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1188959098322862084) (lf 3244369) (lf 7305703380186586021930) (lf 1188959098322862084)) (node (lf 1400875) (lf 1035951068658057312) (lf 1400875) (lf 1400875)) (node (lf 1035941177416278150) (lf 981883680853770292) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66527500738633) (lf 828744803935240200) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5435957257) (lf 3473791) (lf 8191291226307494019142) (lf 5435957257)) (node (lf 1450157) (lf 116560447045686) (lf 1450157) (lf 1450157)) (node (lf 7449862223) (lf 8043735284817523802176) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 7674737322161552801800) (lf 679987) (lf 679987))) (node (node (lf 120407194837147) (lf 954848888546885643) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416639157) (lf 136354877866086) (lf 12416639157) (lf 12416639157)) (node (lf 15101239497) (lf 1144037459110920268) (lf 15101239497) (lf 15101239497)) (node (lf 140203773386943) (lf 8191246158425383026700) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11476967587) (lf 105558217064459) (lf 11476967587) (lf 11476967587)) (node (lf 141300197744825) (lf 8265006130714777223212) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321437) (lf 9372063008604333998182) (lf 15101321437) (lf 15101321437)) (node (lf 3522845) (lf 738672809240461334) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 828753601236353050) (lf 1204357)) (node (lf 125905692565667) (lf 116557561364556) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161600707) (lf 981879282807259180) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 1103489670912180246) (lf 15504007331) (lf 15504007331))) (node (node (lf 42334217805837) (lf 3375457) (lf 936853188446388286) (lf 42334217805837)) (node (lf 103915460059301) (lf 94568469331996) (lf 103915460059301) (lf 103915460059301)) (node (lf 13490512009) (lf 8412580088802280210486) (lf 13490512009) (lf 13490512009)) (node (lf 876621) (lf 7453223270889304653832) (lf 876621) (lf 876621))) (node (node (lf 12013707411) (lf 12885426187) (lf 12013707411) (lf 12013707411)) (node (lf 1466515) (lf 125357748158536) (lf 1466515) (lf 1466515)) (node (lf 15101206735) (lf 954873077803089992) (lf 15101206735) (lf 15101206735)) (node (lf 8121147479) (lf 7453151215494289850380) (lf 8121147479) (lf 8121147479))) (node (node (lf 103914386137229) (lf 94563100622855) (lf 103914386137229) (lf 103914386137229)) (node (lf 104466222497946) (lf 954848888547278876) (lf 104466222497946) (lf 104466222497946)) (node (lf 122610245066955) (lf 8634103163766457532500) (lf 122610245066955) (lf 122610245066955)) (node (lf 3252619) (lf 693635713455046676) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483101701) (lf 3162431) (lf 7674737337554715590692) (lf 2483101701)) (node (lf 56628540203047) (lf 981901273039798283) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907571876035) (lf 8634112148975479734316) (lf 125907571876035) (lf 125907571876035)) (node (lf 1099004218327990436) (lf 6051162634893771505672) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 253963) (lf 3539307) (lf 114361558171728) (lf 253963)) (node (lf 7449468971) (lf 100067101294636) (lf 7449468971) (lf 7449468971)) (node (lf 129207314800843) (lf 9150539923744552026166) (lf 129207314800843) (lf 129207314800843)) (node (lf 110621361574202983892762670) (lf 7231889363602151653384) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 99516339626117) (lf 14630871130) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424645268) (lf 123159530176596) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916691) (lf 9371954905720602493000) (lf 14295916691) (lf 14295916691)) (node (lf 206716307161192) (lf 7305649320498383061004) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 4228112407) (lf 864790093830291508) (lf 4228112407) (lf 4228112407)) (node (lf 69823350956087) (lf 8412697168098940895260) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690034775) (lf 1117018059967332438) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195149) (lf 936849887495585812) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221666949) (lf 3342663) (lf 855775195645329446) (lf 13221666949)) (node (lf 12416589991) (lf 136348770959446) (lf 12416589991) (lf 12416589991)) (node (lf 56630687883331) (lf 8412616116499787612212) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805726941351) (lf 7231790284410349322248) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695879) (lf 3424633) (lf 8191246189211708604484) (lf 1695879)) (node (lf 35737416622125) (lf 12080218164) (lf 35737416622125) (lf 35737416622125)) (node (lf 5167947789) (lf 900825483691229248) (lf 5167947789) (lf 5167947789)) (node (lf 17248936113) (lf 7305766411889671651336) (lf 17248936113) (lf 17248936113))) (node (node (lf 100615985488019) (lf 17046757502) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642841239) (lf 128657491050586) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002017000365523092) (lf 126450683002956) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826438225983) (lf 855785093665898508) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1297071879068286992) (lf 954863185621057590) (lf 1297071879068286992) (lf 1297071879068286992)) (node (lf 17114325175) (lf 9150395803058917769260) (lf 17114325175) (lf 17114325175)) (node (lf 140202833862815) (lf 8634103170363527299168) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227927) (lf 7674755343157132083220) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1188989885118226438) (lf 3391829) (lf 7674737340853250474026) (lf 1188989885118226438)) (node (lf 11745468587) (lf 1035953267949748324) (lf 11745468587) (lf 11745468587)) (node (lf 57729259987013) (lf 1144013269855027252) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621361843598295112) (lf 7453160220494521352200) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 9731940489) (lf 100064618266635) (lf 8781650087062056714310) (lf 9731940489)) (node (lf 1581233) (lf 126456051843126) (lf 1581233) (lf 1581233)) (node (lf 16040730831) (lf 8634031095177303195712) (lf 16040730831) (lf 16040730831)) (node (lf 2007251) (lf 7674755336560062316552) (lf 2007251) (lf 2007251))) (node (node (lf 10671579283) (lf 981870486713761803) (lf 10671579283) (lf 10671579283)) (node (lf 12953526453) (lf 6715389547731715719196) (lf 12953526453) (lf 12953526453)) (node (lf 136354475966664) (lf 1144039658134208588) (lf 136354475966664) (lf 136354475966664)) (node (lf 1153061708313116862) (lf 8191264172823892541452) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 12013854883) (lf 1026926274868150283) (lf 12013854883) (lf 12013854883)) (node (lf 869299194305118384) (lf 8043681230626878980140) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 141302345490641) (lf 134702523547656) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277089) (lf 891813891356016662) (lf 3277089) (lf 3277089)))))))
set_option maxRecDepth 524288 in
private def p39658 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f22945c2ef01cd4a263f48856a4cb104493251e1a3c203228dfc2bb237d4a1e0849282a50b215c433c8eb10cd4a0e04a82c701cd131e04b84c680f7019406487c911d21ec403d800724b50bf617e80e6a3c703248f1815aa50317ec37644cb812e132a93fc0710592039a93ec48b0a2549d60dd808b24e949ee2f88518a4f313f42f752778686473293ac1170686480a3e8c0c90fa2226c46486bc902f1ed440b527381ea13b492f526f89ca0194208926ea4e30194937c48508c949b607a84f30c92497a3e9c7d3019149ae06487c911d21ec403d52698aba1622933c06502b5499634384b8a4c717cc89b52618f6a21da92fc48710b3019442c525d8f92032292dd1c10485234647688d10df149662ae844ca28701748a1525380ca494a92bc7b510454956079807f80ca01fa929c03f00ed494607982b52399493e03291baa49b0194020848d00f1492e1f682e8a49317cc28c51cd80ca47a444d880f0482004c00391cca3d301943dc87e323d147868f08246a48f06240f052458fbe1faa8e8c019019247443cc481b9136206a921c11b247d490616686daa47f01bc0e6816290a72364429485f908a217a3e5c7cb0191474e06491d302d944de0648519226e1f2291ec2cd0dc948ee90281dea473019407580a100f248de3da87c0a46b045c0ac52338a6616fc2c852318b7e378213cc08d04f148be4638818a45b21ec42287c6a3ef024408082a523ed48ae5768b4502662ada914c89b0f45489e29791b68f571eac44152258e361d02911c8f3111f23b444748df91c2237a910c7d1019121fe476887ea43f0b4c373521da3520c8a90dc7250b861d9290cc2ff0809485e4739118a42b0bfc200521386464846419884d11ce1d0a477c8f111de46aa614cc310b9230a2907c4ff01cd483628585eaa41713cc8f547a781fe1e9a0b0c06f03960d4c0b052098192474440a481391d2204a903c1ef0ca20922405c8d9101548163fe87b591b21ed28fdc06923f5480e03380c923c605723cfc80b0f3e230c35c5201864647fe8d48740a3fb20548f382e4a3f700f403b51f981f247aa3dfc8eb0f7d47de02c80aca3df23ac40a51e1a3c2202a8eec06923dd201e0d8818d0192028c3e488e90f791e9e048804f01591e9642f80c90f4e1f4a3cbc807101e1e5c3d287b110ba47723e6c7cd0191216606487c90f9a1e5c3cf87b110b247768ee807aa3eb032423287cd23e7236442c51f1904e0b928f7c1ef048547b6208856908d147ae06487c90f2e207c17251e980ee00140ac51e791d620828f2c09709f2039a8efd1df01911f7e46c87dea3c71f7c8f0c8d90f99477e3e7914d02b1209e3d28826a3bb002423247db91d21f6a3cdc0670f35476e033803f01e646ee03b80c923761ec28ecc8c70fd947268e48806a3af06e40ac51d591d2201a3f4c8eb0fd121564748854a3a71fa48e8c8eb0f95473e3f688c710d520363fc81e08f37045c06487c90f961f343cb879b0f3e1fe43f487df03c205bc2df815a8fc31f84463880ca39b056403b91cb8fb6472647487b0a38f1fec3ebc8eb0fad471617f8408a28b025c8a251c38f4a203a45bc8ed116d470640780c90f4a1f428dfc1ef048146f617180c9103e46ee47487c8a24b448439f483d8e3644923d6c7830d921dea100c7ad107907fe0ff82010e1d46e611c8344a36f152c8dac8830e861eae3d588e4a3671c6c8d587af8f5e23ba8d8c2ff235f1e4437651ad8e3a19d439f51ab8e361d928d4c8dd105b23b441651a791ba1d0a8cdc71723351ea646f87a910920fba443c8870f5f1ebc46d8742a34b0b741f751a38f2e21cc28a51a18a5a152a8cfc3b50eb14676394845d0add466e1878338a33304bc19251978e221e243a551958dee0c928c9c71b0e8546460fc8036a31f22042a5518d8a5e16428c5c7270ec920d64788834a31314cc2c8518791de23c44155185860e0c92469c8d30df122064708880a3071cbc3bd5181825604a4387517f90fa2236478888ca2fb1ea441c8346a2f715bc43e917991e2221a8bbc39d073e0c7414651758c4a1c3a417c8e1105d45ce18182f101cd189601880330c4945c610282d3051945be1d88758a2db0b3c146516b8e7e45a62fa916791be2384451463b8e2618ea8b2c7810e95458e39383bf068945862968548a2bf007c019844ca2bb0e741d0809503ee0b44146515b87a20e72196c32d023e051a2ffc41d0bfd456604b8501083a132a8abc11b028d4556172880711d2207a8a9c3a907410b9e15b82e7078e207c41fc8e9107d45461d7875888e301cc238514f90b6453646387e0a2970e9c1888336a293036406f803683f307e40fd870ea28f01cc2808470a28b140c26551438666051a8a0c4a7010944fe37286ed059a44f628580e6a277139428b513980da1294042513791d221ca2ffc0970a02130a2fcc5ff0bf21d6289ac71704561902897c097082e44ba2f4c4fb00e6125420a84728bcb17a407185e4a26701b427d849d08e544c6036810709460212897c4f9098544b627d849d08e144ae11a8221006d44a61db8758915723b44555127895e1652291c6612225146e28d852301cd44963a091238ec6448646d911f91e223ba88ec71f0e85446e0958186a2331c843a151178a7a14fc01b51158de20c8a889c1fd059e095a888c5bf0a66163a248c45d0921) (ReplayFast.packedGroup 6 0x12049b4c4652347468c03c534781e64d1a9b3c5af030e007c05753658b42446a9b1c6450d714bf605092fd03c148ee1f681b524754d860df834302b14d7e20a92f0a6bb072c0b1535b807e01e2959c62325654d662c585e6a20713f42f650f1a1e213a427990eea1e3440c27390f0a6af195c32e870ea6ab1c5c3ac53538b721d629a8c421083e1c3a8e9c08d057a474a9a7c3b5066d482604682bd24114d368e48242a46b0d0c91a87e104814d2e1a1810f237e1f840ac5349a4da11329a3c0ed1c994d160a685b903514d0e24d8476a683072c08d8162a67f126c238533d8bba1e1499dc6cf0ef14ce6297858ea4e7072c939533783d2494c8e48240a66b0c3c19b5333893e0212998c50708f14cbe27488a6a65b105497543fb87f61d62995c03b0916136c03c9237a46e028a994c6df0eb120363ed880ca64f185431d53258d861a5a3cfc79f23b94c461f483ab26214c8e02780aea6431b8c3ac531f81d600ec03b531d857e1f3298dc0e50a514c662c58172a62f045c0b65315857a1f9c4099315002609f298ac1bb02d94c4e1f49311862e0e82987c3b705594c361e780e6a6170b2c0e79292a613073c89e53078c361a62982c40d08c54c0e36280e6a56f072c03792b6a603058c0198470a5ff078405192fd8f7e1fea97dc2b50c8e1ae289ec2d922794be62838476a5ef185434c52f58fb21f02979d20503c14bc62838470a5df136c05152ed9ee619247c052eb89f611c2974c323105a211c1f747a182b645343d052e789f614a2972c103034202ba971c41508994b8601a844ea5bf1d443765141809e03fc8a05155856a191c8aa8242a5bb15a40ae52db914e203296cc031046d4b5e0ad924502dd4b5620a8478a5a7190c23c52d18eee17ba0fcc1f9046d4b3e3da8078a59b142420a8472a5971c5c3888384a593103423252c78a421bb2962c2d92587142407352c180ae02ba95fc77705b20fa295ec031024a0ce411b488b9116233a95dc7db23ad4a8e3da807ea52f1ed403b527d820602c293ac057016947c68f887b8a4e70d4c0b35271a39601da936c41b08321c3a933c1bd114d499603b91cb23ad497627585148edf0b643b783e8a4b720d441551fd85660a440f591fd04f5494645285f486e311ec2c3436986d21c1c1b85249868207bc8df880923de09f23cdc1bd0f3548e6034925aa3c301a48f0480781da201a903c08f24e547b615a926c8f2f01ac3cb51db8366476a3f6c2bd0fd923c607b927c91db13a492448eb856e492a474c08f24c92386160927491b301ac90348d789de47b246ac0892471234e0d992a2919b01cc94b48cb8366499a464c1b324a1231e273927080ef019403b407d80ca01f203cc06500f105b6045816c848301a412040a58112029213dc08d04f505be045816e82e7022c0b9446580d61192050c089014112d604784b488c701ac231446980d611a2233c06b08cd05c60458170848b01a4122424980d20922123c069048d0576033815c82b7019c0ad415980ce0562259c08f096512de04784b68147022405140a78112029a13ec08d04f912e604784b891832384469488991c2222241cc8e1107121c647688708fe723b43f9479d91b21e72458c8d91161201646c88048fb323643ec48a791d249723cac8e90f29219647488c0909b23a4432484b909a212a419c84d10651fde42687f6914b229c4524893914e224a445c8a71115220e45388829177233445d48ad919a22b2431c8cd10c51e8e47887a2908b211446548b5908a22d244ec845113921ee422887a9137226c46448b3913622ca44cc8c711311ffe46387fe8f3323ac3cc485191d62142401c8eb10051be646b86f8919f235437c47a3919e1be200cc7a300311e863d080188f3b1e7400c47998f3200623cac795003148ee0798065247546fe03491bea3af045c03391d6a56b06c495a5171812a45c28b6c09522d945963889164865b0174196512d80e644b2261c097098502d604880b481630244058463d8e2618f219dc71706750cf638b833c8a4701c429144c5812e1312264c0970991095e0388256851b0254146447380e611ca0b4c06f02d102160368084815b024405640b3812202ca0b1c06f02c5190638986408c7f1c4c31f455f8e2a157a19cc71706710cfe38b833e866f1c5c19b474b8e221d2a88dc0932235061e049818688eb01cc23a447780e611da8a5c7172295451e20e9146a22701c488952b98f0a1d6295bc2d9241d48ee91d8076a56b022c088818b02d94ace3108036a563046c0b2c06f02c9059e0378166a3f703d48fd41a58f1e1bb2057c091015d068e0d2875703454abe0c6818b1e3d4ab607c92ab856e0b928f3c12507451fb604681bb0fda05b240ad1e7102948d60dd8069068648d2954c7030d3111e60398478a54f1f7c42047ed8fda09f23aec75d0e854a961d4839ea45f1b0c421c7830efd1fb691787ec880f226c42143ff880e1d441ff52298b86307a437c84510dd1f9e47487e6a3834704124480f803248a440752a3821e0562950c03308a54a7e04981c9252545060369140a3eb120c8fa5209a41209f2898c05522614a7614891eaa5370b4c36d424380d2090a94cc4fd0dd51f3e1f691bc81931f3c064529782124a5627d80e6a5270424948c4fd01cd4a3e1f681dea51b0c0493f51a390aa1ec23e4c0c92346)) (q (ReplayFast.packedGroup 6 0x257c48e83bf29cf462c928d25111f15396038806f0e66538e18b836ea9c322a44af87472999537e1df918b29b30fbc42588faa99b01c4036838128f20df4489891d122e0c1c1df87270eca23cc47d882d10960c8ca6c83ee91531cbc3c09165070251e41be8941123a245c48981db120e53342dc85f5060e037c06d807100da2284454882d10960c94191812f041209bc16e83ef07721df42f383ab29b553364898307004a006c0a6892f0bea228441683230756533449d94dd8b66536e0be81a6a99b082443f852f0a9218d421494cca9b3082416e826ea9af0eac0d654d580e601c4364866ca9a7121c80d54d1874a1012a67c5b30eb153363208948a99701c403783df29930c5c1b954c7929e248c22e8934a98b01cc03894c38c2619aa8b2c72f22c95306343827c90b71edc42d848508c6002403c54bf8d1e1a4433243c5836a0f12a5ec2b524711e5e3cb8242a9771c243868206a9730a34a5bc317296b0ea41ce54b3838a058aa58c1e9295f0b0c12152cfa59e21daa56c04f01fe0212a55c85310d152a62848472a94f186c34d533b8f064ceaa52c0d301a21ddc36d54a3882e130aa50c111031e05baa4fc7370ef5527625a86b9113621b2a4dc58d02e552660dc811702b9525e03381c124415256212870ea927168c2ff549185760922a47c12702d14b5e0dc811703164b5aa29d4530d715236282868b084a1312a45c16306e552261d2839ca7d30e949f4548795d22acc0998b40a90b241c49781331225520e57f867115f952061d28758a8ff1b2439a8778a8fb1c7439f51518f264542a23c6ef0de2511aa3dc5b70c0951e61c19464a8ef184c31d53d38c7a18ec03093d2a8eb0c5409e833ca8e717042c75471887e111c01b52a1803e4a82a37c05b01694c1e04b8095260d51b6754904f09024142a35d04920a61a1c82d54698122025411882aca69b088c15452a9a69a01e2531c097012a4aa252ac6a113711eb639a87ac949f293c52a85c114c5519e04b80930b6616a2a32c78d0e95518e06c80d5012e024c382872f0bda16b2a30c8cf110615229d6c5b907624eb2a2fc2ff0dd928a63538a28a8bb1b04373545b845618f27cacf95031a3c5aa28c5af28a1268ea2c89a2a75b1c549d65459812e0254a2c5211a4220c92a2cc6a30d3e26bc97b89b2a8af089c154544f87620244049944ea8ab13c43e8545391364882a28c097012617642d44f939f2606347c98091012a062c789544f8b6e06a2514c097012a1a843528a28a89b14bc2a5544b812e024c2d8943ea893242c48a81331265511e2a59445864a510e4198884a68b0244015801d01264d140d1544181220254155543f8a7616aaa1ec091012a0ab2516c3af14593e4e048809501263cc40c88f92a8770bdc155543780764dd62769374945b024404a9436945328b497b8a28a873025c04a9324a86f0bcc15554358e4250d28bed17d11e950cea198346a86b0d1c3a194338402239aa18c5c10b213cee0c8818b1e7550be46088f4a7c30ebc9f0542da3960562a15c05b016150a610182050e1d509e04682b32441509693e83b7015d508e03481e90f29508608b91e2a83f023c27788a6a83b0b040e187cca837040414e80b0a8331c8c3b154178a1211daa0ac053010923be47788daa8274ffc07380930741504626884cd1e354e762db87110f164e728d1d1a308c5503e27384852346119aa06c68723f9502e01d84d1014550262c684b2903b211440e540780ba0532a02c66104ad500e3c58758a80347643e180a2a62f06e498b46bb8d0e1aea9ffc09505a2039a922c10f022e3c328f1c06723c505b60dc816d248a056a40bc81704f14ff60f78278a7f7018401b53f983d60a5413c53f78f0a1de29fac61d27e71ce4387481585660b8c40a8278a7e313d43228464a7df07140918168a7af14049eb53ed861e0ed419c53eb820202c29f4c3cb27cf0c5c1cd53e58a5a486c2a593e3910223d29f0c2f308114f7e1118336a7bb1e343ac53db8b6a1d620a8c733232d052e0a8801f02954f6616883e8a7ab1c449ea53d7883a11ca22ac2272725112e225802308a94f563c48758a7a7105c22653d186220e822cbc5c90b2d4f3e29693cd90fe15229e5c53b0abd4f26118833ca78f05f40d553c58f220bfc37353c3860e0efc1a344198e1218f431d8061083211329e0c28522a54efe1d593bd8f1e1d629ddc6150d254ee61dc839ca76f185c31d53b5914217d28b3d1670e854ece30a93b1888618ea9d7c7510dc9164e2e08592a31f14bc8c78890a74716cc9d151c58f2247129d6c7910eb14eae30c8617006d4ea629d85a4a74f1c4c3ac42fd85da0bf29d2c3a90eb14e8e0be85a6a7431b4436780e70a4e18129cfc6d101cd4e761d58758a737050c19e53998266064a9cbc6c3272b0a1434a53938c2a18f29c8c28507354e3e0fb828ca71b237c45c440185e610029c5c77507394e26919938791224e1646f8742a70713f429380e6a70314bc2ca537f80d221748f991c30f9a003c121537d811e13c4453537b882a125c238537980b602ba814d02903724de2814d37b1fe20704814537b837e06ec0e18ff4a6f306f40dd9008a6ef1efc42b53758822121c9b4537380ce15a446b914f02b90f1615b83ed07894dc602080f5091a01e29b7c61b0d254db615b83ed2442101c1e2536b8082) (q (ReplayFast.packedGroup 6 0x9400d86010b6a16dc0a489c694af120ca96432f94b60cd44d38a77065e4ef24e3c06d29f239924d3c06d004a006c38b8715029a37ea198c2bb1d750cbe037806d06620cbca818e52866301b423f8a7a865f01b4198832f2a0239a2198c56900da39a47518641066249644d389c7041e295a53dd5031cbd0cd67e58041091a29ec53b80732a92552c2f886010c0606dc71b8fbb1c5e1d64aa6954f066a452aaa7c0250036051aaa6c0f32a9938de07986030c0217c40398025003638dc7ee87590662051caa6c18925e5552ea9895499f9612342458a7b00e643e2aa3c34311914bce9798076aa8b1ec403b552f852e02927e5ca7b14b63f2ca9755438f1e1812a97c073221f437424790e09f9711ec06f80cd0a5201cc52d8a7b214e3f2c012801b2a5e55044ac8579221d550633a8677129e51dc4a4552f94b629ec03990e0aa43174444e87e4aa0b0d048f04a7b890e120453b8a5b00de51948074a5b94ee11ec03780290036541453d844d0aba296c2438f8f28cb15a449a4a5b80da11ec014801b089a15742ac844f1c06037c066807100de394c72c94651cd215a473286490a5215e43018a5b0eb2531430983a50e7218f4115838487fb21fc2a643fb87fa0fea53dc07300da5484a978a7b1fb154be23d952eaa7f1eac3a2552188f654c4a90952f8aba54f2a90c60100e6380c3018759019a006ca128f1d12520eac483809f07522432a8ec3ab030d541623d802900365414226550d910a20cc194550580da01cc2ae95211cb953de07a82b5114e478c3d8800500ed4966012801b07660edc0a351dd83de48e286fc2bb27f13bbe15d91dc9c6b549483548ef91de4892719c7211c0b47fc8c24e038052006c38a871308a129dea838a7700da38cc70185fb0c02180c76b806d1c0a53da701ce3314ee01b471a8eef1e1229dca838e331c6a11ec2fb85fd1c0611f403680290036437c92c8ecea9ef540c3ac4e03aa0e17f42fb8a771c6601b4012801b1c06541476a54ed82fa0c5c1ce4eef88f601b4014801b090611fc92c8eee9c6b38cc53b847b00e601b4014801b1dee38d424492591dd5532e39b94ca9c6b38cc03680731df538cea838a772a5e01cc038806f1c66122c24684811c6a1c542bc85b529da43dc833901301e606cc4ac89350e3e1cfc46d911f22f215bc299893b0bb2257ca928764a9db01cc2fd860321662564a8689349c6b1204245842900e653b42fd86010c0638d4a9f54ed80e601bc012801b2a3a404c0a681490666062407981b32a7640fa719d5072a5e29dc71985fb08f601cc014801b29da4964a7b90a8a9db29dca83952f1c6617f42fb90df804a006c86f87152a09437e012801b29da4d540a64e3380e601bc012801b01e638cc86f90b3202a15740d9814d02920ccc0c4953b208138ce23d8485090e442c30086031c6615748764e33aa7a38cca9fd4ed0eb154f6014801b089954ee9799252aa733b6423f8eceaa6f2374416918494ef54dc0398a771fb201cc0368a7b9cc2123c7ee4a77aa5e54dc0398fdb01be036c7ee85fb080629ec33a8a7729aa17b2a9bc47b01be0334a9b8485090e3f9c7f485fb0a5154de0368e6700da54e403695312a6d54e62fd9537a8ca3992a9ac1f303e21e8aa99c73f0f46236aa98c47b29d154be2f89506aa07009400d9502aa5b11fc777552b8c2618f2a94c06d04dd5406012801b2a01201e0458806aa4f219c4045525858249da336c82d065119a633687030cd1548e01d91baaa433eec2438fc2aa3f547c24684812169547e85384872159547685884812151421e0088468a0f341e41499086aa371e0c9d252f583224bd2a8cc3a901593cde0c8818b1e6d545e3a295158f564582a89c7830eb154463c193a6aa1f1f6c0ac550d8e3e1d143ac88dd11b60cc4416917912260c9437b856eaa171c6c3b0550983d252f2a83c40306e1535639a94d4a50b4a1425955058eb2540e19895018756051aa7fc411096550860dc9420a9fb20b419154f5837247aaa77c71529013956a778e39031a3952a77c191031638f2a70c79129014bd605192f5026d5336039806d1da2120c76c546580e601b473484831cc14da600b800726d11d26039806f00da3a142418e7c88075334a3287490806143437686e50d86255417b86a112195336a32840329c253d4a7794cd12bd5386a709465a2ca539406d946501ba0fa406f891d0bda257c48b83bf214153863a3874928ca100c28680df01b601cc038806d004a006c4a0891d124615ec2548935125e10a42968549110a212c41981db120e0e041be94cd1226053448b895f060e0c8c104826f05ba0fbc1dc877d0bce53761d594dca8cb0e0c3c6874b0e6253bc4a794e100e2519482b54fb90a21ecaa7cc07329f212142458fcaa9f301cc0368e6108fa397aa7bc4850916429aa32c64921850dee399837b28c953d6039806d29e643f42478ef8a9e712142418f08a9e3494c3d8823f114d4ba618392e8a6d710349b554ef81be036ca77443790a210daa77c72f0bd953b6012801b02920ed40a654eb84921f840ae54e981be0334294510f8702053283ad0ff20e641a43229074a1ff443c87e864721fd443e3248651221d539e3989196a9c301cc85948a9a4a21d92201c8a91282257ca7094e5122e53a43c684030772539a201c3a5080553a648b89411152) (ReplayFast.packedGroup 6 0x1c2c335536186461bdc2a4535981ea1e5a9a5c70d06dd4c8e18883a707394bd608180b2a55b0a449564797a6d21e5a979c50b039e1ddc2f5516d83de524289ec7850ef930566a686a7182937de394871f0e4a37da89bc4851025449639c86130cc940261d0829b22b93fd609993e49fe701b407f913c9fdf07a416082409f4303fc9914e6f8a76169a30fc61f006d388638d91250ec1387e3c886ea9c1f103c26684b29c070fa41d283a09bfb1a3c26249c783fa45b24d3c04d091218cc21c475d8a06168c2f547498b6e0edc9de46f983960fa22fcc1f504ad159e14282a68ac33ed472e82671f410dc615b80fd226d0cd630486712a650cbe32894ae861b06d447741f383e601bc0368371066a11ec06f80cd061a0cbc2948e80865f0dc43a4430d80de12142439531203507ce1b88335065e11ec4d381f309020c3453d806f1c06387a186c5fb00de0c340d881b5036e3fd41c59008861b121c240847b00de0c34807806f0eba3cb2186c0f3007a17c40c892f283e7269c037806d06e237f453d8fef1fe638ec037806d06e2269c2fd8e83036e17c419780ed03223a14036837100de01c473883350c9213cc0f98e6f03d2542491c8e7505861b8474341f380da0dc403780711ce20cd432484f30bf2018c1328e75138e0ad4a5e85670ac203248f0830d03e61be43ff820103c60fb41a349a786e2269c037806d0e923a02402c7c1100a084a4d3c33506e201bc24294d286e30cd44d38481090a121c1b890eb08f6037c0668529065e269c19a8487090200f41b8810f08f617c42fd80f31c42383a4d3c33508f6269c97a8586934f0dc419a806d134e24d42fd85691de211fc78452718a5e15221b8d271269617c41b8534ba4e217c419a92f5a8ca100a938d271128149de29793cca4e30cd423d807300e200a400d844d089e15e449a94c712b215a42b68669298a1aa439a895f0f5f1ebc3b0456b808615aa92cc411284547ee3d48744a21f200443d8516a117470c12150778bf64d62803c6c10cd140062d181869fe7022c044808d00da3fbc71e83911c853fbe066801b28493ca613c881b284d383e0d9810f1c1e1f7c3fe81e103223dc2710c0f30eba49c4707cfcb21d91d76701875c8f33120487545f980da17e43cc94cd1da908ee0218089021e06cc71b80ed0f821ef43ef879d114e08ec0ac479988f6037c066852900da01bc2fc8e77066a24d42b485fb1dad1d7606f80cd003614a4a12878f0eba1d622fcc0f3065e00f403b80732a3e17e4197806f11fa1ec43ed87b3066a121401e807100c6400482a88d30366043c0ad845908b6383c3cc45f988f6380c06f80cd0a521edc3ff832f00de17c430186010bf61d647109003036e07840c8818b1e5217e47f74e2191fa38827e5c1c11d4715a40ad4e21865e043c3d887db0f6600f419a807100c6232c46981b308b215a422d879920ae383e11d88a6902f07040ac4813a21e122c24690f88ba3099431e4493837e549219ac5d1102e0cd42478493065e03cc01e8e0f1025205e2f88ea2902701cc03790168ba3124c2e88335065e01bc03990130366043c079803d08f601dc97987b30be21f5c09b85470b01124e2e88335065e03cc066807300e201bc00d81890322062c249906720263dd481781b3015a0a3c40991f7053a40fc83f925303d20aec40b481380de01cc809807120ce424c71091fb24ee1ec48668813072e4ff483f4493865e062419a848f032201cc2498f789c4301cc15a82c10576422c1cb90769c1f06cc97948878e3e221c2b74e01836603cc97945f9819a006c0cd95188ba301cc03785d1036606c40da8ff3200e0e2c2e881b300de01cc0db90151c4217e4a9845d188f6037c06685d10a51218603895288ba30cd419780f3007a21842e84a7b8c0229ea430d2970ff917462f88335065e03cc039807100de07840c885d11e8a3cdc795886107160e447b2934b1ea1218606d8189004a01cc19785d11e6e061c2d7819100e6383c53d45d18312124e066801b015d0cd6039806d065e033400d8e0109260cd42e88ef70c0221840768e4b284a29ea430c6010be201b40398e0110c229ea2e8c5f100da01cc0378e7d0366043c0ad87df0ffa1f9444e8e0101b6033401280fb03c221840c481910316392c74a818726ce162c3ac85fd1df213a42e84ea38be6541a71bc19101da028a6fdc1370fb31f643f5475d8052006c2da844c89270cd43ae85b50f1e0cbc0368073066a17c42498ef701f62184700875890c301b4039806f1cfa06cc08780711d5e21840f087fd0ff61f7c3f493611dbe0e2c95a8e9490c301cc03681911c96033400d81892a3115ae0c892fe89270cd4036807300de39f42fd8ef90ad601b403985fb1df2143424989590af21d76497847b00e601b4014801b125211342168eea892701cc0368efb00e2550433a8429129e124c33494d510c2218c354895f223e238c3ae876294ef010c07692f494b71c242af433580da01cc23d8587080653a477b85f312810cbe23d80df019a0cbc2948334938f192415a80f926fe11a4008801729790cd652d833500e601b44d38eeb1dee122477d49a794ae3bcc23e8f06865f0cd452d807300da0cbca9c8ed0865f0cd452d8a7700e601b44d389c7065e3984a8185bd2a8629ee3018758865f296c19a89c7065d0cc615a8330938f)))) (q (q (ReplayFast.packedGroup 6 0x76c65655659aee076c67948bf8d3e0a043a78a832a921e443898e1704ee575c255956505ee22faab2cbab1b16360c0999573117222048d08d62aa93184c31e863b0466105c8a484c4917f22fc9c6cbad271a2e9a45fc8bf237b35c40ed8cec917f04cc1d4871d237a1aacab988b9117e22ec41787f711ee1d8c1dc95e102d64e6404c9565055d46f6099874311ba21fc8d08d649c331a7c5408e190f22387617d8e1b9c26565c2624e1995021c4c70b8c692bae2e2c0ed8c509c2f1e3c2d793a49c2713e428286ea9507150c0c285a695032a0cafe8a8095070ea4aed957705f61e4454194912c092a0e54083a92bae576c17d95772bce1a7435187911b122ea46c381330e365834b078cb295030ea4aed95772bce0bec3c895e32bae385c5418d9f1be62f145428a810266384c66991851062220c8d08dbc9c2f580c1d495db2aee0bec3c8828104fe12ac70b93dd0b3a5664a48869f1afe32bc6bc87272c15385e1d495db2aee579c17d95d70d3e5842709c3eb050209fc1478097079652e42ce93a50296521c70d8e191c2e384c70e84f303860adc8de850501d25522b08c7911afa2e946bf871b02665834657960f860e4842b06c3cb0809582e13b86ab2ae622ec47b876307721012abbc79107a255dc3be859d2c131c1c8ad560789f21312b02c6ed0dce13e494d56038d3e3542b00c3df0e6e1df28cacc6b0d3e32422a7d1950a9d576eaed95ffabf257f634e86a31aa957e66a8869f1b3d576eaeb83a92bb64f542d795efabde1a74af595f92bf71a8c67755f98d3a1a8cafa55f785ee1bb2afac1db1ae557beaf78d172be7377c0ed8bc4abdf57bcaee869f03b635baaedd5e72bae576caefc69d2bd604ccaef95ed8d46361aaefd4470e86237441691952bbd57ae3518ba8abb7579caeb95f32bd604ccaed55ebabda57aaaf9cdf12be336f48db8bc4abdf1a7c67555eda88e1d0c34f88dd1aba14b4aef55eb8d3e35f2af4c43322c14fd618b93f4abcf5764af2cc910d4631baaf1c41d0a021312af0c5a70e1a52d2aefc87f0a96152409995dd178a10cc5d455dd8d3a576e34f8ba4abb31a7c34e8c6aabaf0ea42d9817d0b4e54042a18423050213148a480ab0351575611382a6aabf105caaf5313830e4c4aae9c31707ba0e6aac1c5052b0557468a9839b038e061a90ec3072439573e46e888f222157360ed8b64aa6f0ebca9b55cbab161d0a8d4d1a90e8957260ed8d1aaa5b025c01b81472a59571e07183e8ab8b2f2c68d81db1bc9570e28286e8ab83076c55b55bf8b8636aaadec4250c7556ee01184172b714e1638d9384ab73157c08e8146ab6f1e04aa64a1583e62852509c1f314254ed644793b4ab6b0c1c19355ab805256aaa01c711280556ce17b82aeab631c9c1df8762ab5f094433455ad8066008c0a655ab81be132aad4c78f0dc9569e17e86ea8cdf1cd43375597884a105c31d4205840a07dc31e556d8e364e1e9c3958899b70ee41df94b919b522f639186ab2ae622f445d83b92ad922f6297860d0e4655cc45c88bd1182224c1829597270156961b695a3838a048c0c355a18e86567e46e882d10fe5502aced4430a95566e90e8744ab330f2ca5c559782d652d28c7d18f2b11565634e8c94ab2709cc14d8270ab231cc4332558f8e221c3ca5a873307d156360998abaab1719b446e55898a5e51caac3c5c929bd5616397933aab070bdc37455818a5e4e048bf85489b6717246d9557f877223ba552c133154955f62e088eeaaf703f43e451b78a5a46daabcc69d1a2155de3c1877d0df61d62abac2f9055d4f7638893dc8ca7117432955738c1a1aac344557183ee18faab7c133234154de17982aea36f04cc38f91b69feb54dc88c4dc797963fd46e3556d91ee1d8aab5c1db18ad55a6119863e9c3b386c70b875f1c39559e17d8e1eaacb082419455638c923882ab0cb0908ba2c42aafc2270c7d4e3638d86ab0c1a4e3434449c183e62702aaec2270c81556e113863caab3237439f5557844e0abaaaac2d30dd1554e099950daa1a1542aa8c69d19fd553e24d8668aa9b1cbc3be554b823a053aaa4c27f0306039aaa0d1950a955276278949ca5fb03b497e51d38376474a904c1bb24114af608d92bc9bfb14146fe456b81da15aa42dc0f710b55076034941ca81f03dca07537383824dca9b1c4f526c548d61609234a7fb1c2c9fe51378a1a44da7f9c0911fe554be022952e94af121c52b549b837a526a977c0f125dd05b608b816c8b2f14cc2cb52c78f1e4b1a995c0f1265554e615e827891db03ec47648eb81f223aa474c4ed11d1236615f88d891af01ac46b48d580762352a63c5b1298d383e2728e0e8ebb07243ae55338392400271bc0431c6d4f863c893e0a967048ca59540585ae5012a98c3bf23154afe0e792bea84b040ca1248d380ce234a8adc3a522b551963c39464a8d30ecca3454598d4e5162a3fc78328fd4d960e49364a5cb015c97251718d1a45c28c1c781230553e6057805b29f153a6a74951f016154b620b855eaa5309ac374551f8042008ca8cc28d01ca1312a83c6510f2d540e0be95018b4e1c341d054f98046015c9e584c8a9d30344069828d006a1312a69c50b05a6039aa66c50726f5531e0be8e6ea95f0c5c1b554918e6251e2a32c3d5293d4ff61ce83a3075245c29c6d38d0e854da69b48244a6cf) (q (ReplayFast.packedGroup 6 0x3f46a1d84c69f8b55ac66dcc430d4a37c2669cdf311ef1a9462246e389c256ac26480350066109437184e103120ea42648033098e039407184f90a0a559c98988bd0046053c0c38417084a108cb1b95e50266577cae2878f1c260b7466d958f11ee0e4c669958708663f547e8875f1f89561e6598cef1ad6561c6b04cd39baa345c6de958719a557162dd93d52b89577e45e81892bca1cf4aef95f0ac6f37cc3518d88aba7565c43884caa31f0a341cd4d8b862e0e84ae98186917b138426488bd2b2e4e3245ec4e10992105c2128033098e141427c80e301ca58dc0c4915909560ea4ab3931304ee1a74ab58d8b1c260a6c31f8b9d2b2258e434f8d69117a35e26c5c13309561e3c3c4869f1b1635b48c78d74ac731a7434f8d7eac6f1384b1b95e18f2257842635313830e4c4ab1bc4e10312456425584c70992039407184f90a0a00cc0c3869f2bb256646388c672baa0ea463688bd04ee4c4e989839eac6b15a47915445a88a154242ec8b310b958ce2e18760ac63060c1f185a70e0a1df2b17c2650dd958b6183872b0f4558ae18086ec8ca718343558652ac531a845fa51a587724692b13c8b10f9948f691e86eca48349043765625ab860a641f756238e720dbaacec52d2b3a4612abbc6130e7255dab10cdf1178a587e1d593d4ac3b487488c5213860e484ab0dc30101cd1bfe1d5817d0dfd58663c49612ac230bfc70f4c91ac222f765ee86a51921585e38683a2a5170c04945561583b62b9ab09c73306fa1d2ab08c69d0d422f6ab06c72f0ef13076af58c1cac171434b02c6a90dc9379eacb88ba89c3379c270960518361a9c6aa56059bce1384b01c6a10d3e300aafec50d0d521baaafdc0590169568616e86e89bcf379ca8184e12b42547c2708de72a06568435095f58d3e2e02af5c20f2b870c1c19155038b660eaca8155a189c2568463795c32b2e131427c85052bae55ac6c355c389c25684607549588465252ad0c4e12b42570cacb84c509f21414aeb956b2bb71a7caed55e185fe384aaedc6a11821575e3c486e4abab54ac33482590dd15726104952aab8713849c655a189c25666350869f17a138763a5825f0dcd1bfe2d386ff0eb12eae34f8baa9bcf138470e8de71af74e346074c398e7252ba607cc390d4a1a8c6074c3998721a9c6bd4c0b8d421a7c605551f971254663538ba89b0f310c3538d86a8771e24438538d8d3e1a743508c0aa37b377c886c6a51869387601880332a31379ea8f9597098a08148a44c6f97ba1a9c6374a8180b202ba270c3a9012e575c27091bd15021e249ea859d073e0e8418b8de7221a5614262802905fa039c70e82aaa21b46f488683e89bcf033c07184c5004602bca1d4bb5860e379a540ca810752575c270910d271a35545da8cff0d46367c0ed87131c2e365a9c6ca8109c20ea46fc8de58d3e1a746a84c8b8d3e2e525e0c67128f92a06aeb938d1502322c5d48bc11c2e1c4c3518bc49917322c70b87132bca04ccab28cda99173794645956b82665592540d38d2bae2a04ab5557784a219aaab5d56b1c2e1c4caee556b8d3e2e8a540ca811c2e1c4caec8133173a5596a2395a095030ea4aeb84e1221a2a029c6c3a92bae138488685f1150337e454051bd81a2039417684c50556008c057510d8f220bec5cb4e1d82061bb26fcc2f72ba92a065408dc798ae346e6ef86a31ae5315e34f869d1add2a06aeb8a8118ad336eaf68df098af2f245e5d5eb17892f260ed95fb1a2d2e7634f869d1af92a06aeb8a812bb92e5e15382ab0dda08945c6c103015d2a060ed898b8d3e1a7467548f7850209fc18b94b907ba563a270ca8109c20bdc3c182811c2613140148033084a1b8e70d93d289c32a0414084e10dc522ee262887189f2141437244e185022a0443884e10e26385c13b95d70e9e1e445419549117633fc5da81db1b2d22ee45d869f1aad22ee34f84ab1ab2354c50d95731c3622e468f88df235921c63c486e391ee581414d863d084a523426284f90dc9138654087131c2e0a0413f95d711762e342708bcb0dc64e9447b859d10e2387468d48719bca37e466d8dc68dc71c4c70b8de50f225722270ca8111762e34389828104fe575c27093a511ee16743718e1d179a1c6c5cb874311ce212cb0282dd07de0ee41df94b917251b8e17b8e13098a109420b863f04121b7e09994472b95138654088bb171a1c4c70b82812bae0ea4255874f0f222a0caa48c57172e262c5e68ba917822f2438d874311ba239c416887110fe212c70d8b9d09c219d428882dd0dc61b7c886910b0ebe0fba70dc09728e218ec3208425046600da270cbc1173a10b428884e10a92026437b82af1bcf08241914c578e9e1e443898e1718ae386c14d863d0e12379c2d34e1b8e26385c62b8e1b1bcf05ac0998de71a3a1c6c8de4de79bce1c6c09991bd8e8623743f9887f0326137c2a84de783b6379a70dc5a70846131427c95c298af57d46774b8d8e26385c14095d719162e3470d88f703b6315c70ec2fb2c09386e3898e1719162e343c8956a9c3309d445fcfa1055d22ee54087131c2e575c70c88bf274a167434f88ba91ef5524a9580330536384c26248bb850209fc70e82770956386c14d952b11764e345d548bb917633c40ed8d74917746f409982770e3a55943559573117222ec41788f7230a1d8c1dc94b91932) (ReplayFast.packedGroup 6 0x17b2891d1230e8559de38f9388aceb038c29456738a16179a3bfc7870bce1dfab38c12702c9443645088f322194ed69da858eacdf140c263566d827e08d419e566b87021d2ab34c891110249c2886c7250b8644320d5c05b0355599eb3196658d3e1a845625663966a1a9c56956618b664f52b2fd4710c754f661d093d907395976223863eab7f0f44adf565b8a061312b2cc42d22c1595e367851d0dc92fbeb2b86a70d3e2fbab2bccb30d422f92accc42d236a49c28b4d1690e85306eacc86a70d3e306aacccd550d42300a637d59918dd552636785e6a4ef49dcaa453f38e26184c9f95549aa921a7c3508c06a86314bca184d979a9e1a7c6cb5655845a1902b29c3070e420d12b28c1f31245593eb06839aac9b1c6c390871d19b1592e281958eac93131cb23c5030a0a1382b22c22b0679587e28185ec98ff16e4b0f4c7798ee32242df8c7e98ef170c2e08c76ac870eac0d35641873a0e7c04a960cac7b024c04a839eac73034c2f3560d863a0c7c01b5609812602440d54c9d8e861c8438f8c9cab7f0e7c1ce80950e0e56faaf0d6092b55576e5a984af16555766163828cab7f1e1c1e89177073e0b4c3bd55bb873645c438751c7826e471c0f055ab8f0e0f443be558f882e1312ac5c713063a18643874c45988a1a7c3508c12988b31143538d88ab07096c3a54d87abb6361aaa4cc2f0d4e35aa8ccc52b0dee4662a96c5c31a095366a6c8762a9170f2c18b948aaa3f1724a854c35986a1a8434f8c08a9f319ac333850908e1531ead883bf29b150ee2e18e20a35b110ca3b5199a332157a8d4c20924013f4618b83df0739386e18b83df0735362e14c95c29793105c26444e18f02583213bd1a9065100a613b80292b0509de01484c904ee565c607402989c216c45e4853b1506531c0144d1b8d521b9a5e4c4e10b621c54a70827709c2531c2d88a831b16531c5e58bc91a35362e2d880971b16105c2218449098a284c01b80d329f2386c1d4958e9c3730d470d8cef0d4e2fea70dc1db2a3d30d66b986a71869362e04b9597098a037c6c5960b0c81379e36d86e89b17322c01b42779b163f4413b4db78b8256fa6c5c4e10b62531c13b853b0b4e56eca1d84c493170efc90d4277931609dc2649597173922f62e485c11b6d09de4c58277117a57626b8c9c70735322e30c863a98af1a845f04b99862e362c08e83a090e30e841ce82d1051909de4c595e11316131c13b878310e109de4c584c709c2562c34e898b2a5a13845cc8276981714442fa4b998992105c21185b90abe04bc01a8425006612ac34f8b991816315c38d96432a9235fa62bc69f0e86572c46e8209105a223c31f83252c7235a437b947298171a7c6bb8c570e3635c431f4b99ab2e302a13bcc8b099200cc01a84c70a0a13e4ad591591bce0ea4255869f2bba2eb4aea8e1b174e2e6413b91acaa5b262cad584e1098e54b4264558b8b6a58f2a96c0330846008c01a850509f254b43a786e4aa5b0624a964de7899200d426380e5051a00cc07193130ea2379c9c654198b9236c26bac70b073533c61d48df89317138438a85b129c2262a5d5c05f089d262e270853b0b622a0ca63898b00522eac6ba81db0d3e33c26bac69f1ae94f9e30c821b0c7935c63a182092b15262e4c58d7109c216c4a638a830e2a12ac34f86a1172a2e041d493a52c821e0c5d39643175a1d0c13bc6ab11ba236c45b911f2ae65064ad8827707724f9c5c74d719ae2262aac7c21f05020ab26b8c4e10a7616c4a638a8300521c5434f86a11ae233a45f993a52c821e0cb218cf30e8633b446d911f2b0e170c6724d718d421a7c270853b0b62531c54180291ae2076c6044d718d3e13842d88a830e2a12ac1d493a52c821e0cb2181db1aee35c43a186ab0d3e237446d88b7223e55ccad8941904ee563c65656438e361c746c25641aa56087caa4563f8c32087c31e498b93164e32014d63d098a00d401480232a5958f627c95429c2f0c5c1ed839a9317262c27087151c2e315ca6381db2bb958ee34f8d5cac1716c429d95df80c24ee602e855e99b7170444888f50b261b8e8d5816b2771138627086e319b635542648417084a1a8c31d8d9eaba71c4418b87330e1d334e669828c8f531ea43a04cdb89c222f466d55cf87d20e6aae2d1692449562618b83a2aae3083c974c3bf25d1336e6f286e389c21b8c3c195d319b555b638383a299b7336c27086e30f06571460751bd8f061b927eac52d1b5d336e66d84e10dc61e0cae94ddf8866560266dc4e10dc61e0c2638cdb1c2508ee034823a99b70bdc9c648f7ab9e1cfa371c4e11fa21384371878f2ba63f5460795df0dc73f5437184e12c7622f447b4cd38c3255c247bc4ab11ee334c6ef8cdb237a1c6cac485c11126223c47c88a1221b1d84b0585f49bbf30bc3528dd491ef377c47b963d221a1a94ab68c42ac7b1a94617563b89c2560e26384f92b0558863518d6a9bbf1d3c6ea8df32c4255b46ef55f1886215227eacfd509c23f427eac4e11faa1e3cae995f1271958de27c84c6abe33f54aefc4e12bbd579617b92c6abbf1e3cae2c4c705ee384a7eac4e1117a3f52ac7c3b927cd561e35587230ec14e1e18388d1234d30e61288c389fab1384b1c84ab173a315c38d93871f8b1a745eec69f1ad11b8e27086e3117b565c26446e3917a13843718bdd1f8a))) (q (ReplayFast.packedGroup 6 0x5eb64f185c313e15eae3c882fb0dd95ea62e096aaaf4f01cc03890510ad2415abd2c07100da0bfc13957a38b621d62bd0c56910b55e7e3c1949eaf3b1b0c9dd579b8f220bec3735799815e0ababcbc07300e201bc39c97010e160dca9c8c3a927215bc6309807300e25bc2bcac07300e219a252dca5b0c7d5e4e9ca82851ae95e46a7092beaf1f0b4ca1494b8af1b07a44078feea1e316f487856c38f065b0ab6ac3ad2da95b9e2d996e6acdb0ed4b364ff3839e3fca2b3c3a90acd54be077952eaa9b1e04aa6417b8b6605eab9ac3a72e6953c603494f0a8ab023ca2a51df80ce477a9b6c1b526d91e6e045879aaa7703cca9d578b83665cba8d1c48b008201e242dc85b090a45344658015000a468abc4c05323215dd63c285af2ee95e1e02f915f02915e1633486672f071874238554d8e5e1de416c954caf03014404253df87664f7abbfc63b27ce51c2bbec3b30eb15dee02f844caef3177c302539f8d9e4e7abbbc3d907ae039abbac5d90c09490692086e4a8b7184ca2d5575815255d2934c05b00be068a4cec713133a0ed489a822b0c7a1c2cb7d926906795dce049809103515dc604980970b555dbe1b6825b06e55db61aa870eaed70994bad5769812602440d157678e0a1c1c0964de785de1b1c374499da7ce1c4c4ce83b7044e0bdc6fc952b0c8218f415780950e161c0c30b861500b602a4b7d93491bce00946e857658e720944a7c576381fe02c2bb0c617088218eabafc6410c7a185c226543781d650daba5c4492ca92feeba58bfaaebb097c1b9575b86d2096431e97598e161c0c1b657578fd21ecabaac65f0e1d49de46e927718355c0639c866a933b0eacb3386150c7618f4116821b2e0211049a28dd1133a07cc3538a08ae031c4cba7858897d32fa43538caaac871124b804dd18b72590c01b4daf80be053245ec8bd1b5e3742ba9c6190c79557e01b81792c8137de6fb955eaea31704371571f846a5c7a5fdcbfb0d3e2fcaba7c3ab2df5325e64b867518c15d363608694ae971a9c3508ceeae93024c04a83a0ae8f5c343745733812e5ccaba2c1cf07395d0e3a886e6ad7b451c334417b82f65af2ba0c5ed0b515cfe0978276ae7b0b1c1668694aceb033cb3a573bae1a1b9ab9cd70d2e155cde030863aa5df011c977573586220ce2b99c417006d5cc620b8e1309855cbe087815aa1e313bc878572d8846130a9aec36f26ba0daab70c70d0e165b82b95c7090b555b1e06796c6ae3f0ed4b8f5729ac3e16aab93c2d90db55c9639393c2a84315a4a104de7a29200dc29480dd1bcd5c8e2d9854302f65afcb77d65b0b555afe2d996ef0b4e13140bd91489fab5afc7ea8d92a4b7570c92d93c2a98b1c1ca62960cac8704ec0bc9642ae171bb4b8586e6a8671c6ca199192ae3f44acb88971eae431ce4b84870eae3f04e419c571d807a01e2b8dc1270e1d5c6687e94f322155c5e241848f1da15c5631e870b0c2e186419e9713827200dab88c313062a00dab80c3b508825c02b84c3192e115c3e02d927cae1b034406986daae1713fc2945709863600dab83c4fd0a515c1674285691df53ff67fe8569212d448e38d91228f5f1c6c3d754f780d253dab81c6ef0a915c060a196fe9b5f170c6d756ffa8ea0cf41898036a18343043af909eadfb14cc2e4919cadf716dc9de568fad1e2d642e48b4cadf32d8c2df8b56adef1cec38741778b6605dc2d556f5907223d2b79c11f02421c3ab78c7310cd55bbe2d985a4addb07bc90456bd8a86169aaafc71d1b8954061db8615050a1a54b5e955f02fa16cca80839f05b21ddc0e79310a4470efc91156eb8a661652b5ec7132d7a557e14286150d321a54282955f09854c361e6930cadd316dc8a842f9876e02a417c82aa933b07cc4ce56e782fa16aab72c0d1019e0fa2b71c5b707564ae2b70c4272c195b7e20a8474adbb147c2939412adb709cca0a826cadb316dc38a93beadaf593439f56d586fe4712b69c2cb07d15b461ef87aca6ab1e3c1d585b726a95b3ea3f87ad2d9e0f849c156cfa8fe1b243d685dd0dd20f84b0d56cdad4a0cdab65c3bf07dd3416297852d1a0934a62198d28ad9323d4ad856c781a617bab62c3ab07c605d41ce4d29886234a2b61c3e10da21dea9d0c7850b6e4e843bc56c18b6e500a5efc6a517bd5afe29785331b1d5af62d994e0ad771a8c60356b98d46319ab5bc6a318255ad63c89173081150d61dc9434ad6702c40d456b18a7a53e230fc61d0c3d5abe29796ad8b921b8ab55c52f0dc7237446d888f223e1b8c2c853898e3e4e248ad56a981f61f22b53c87f22194e260b59388a42b0de43c89214a70b486c9c288f4ad4b08641148036ad470fa416c82d50cd150c618387271181488e2e094312446462ab50cc3b0d4237c2b4fd22d0a255a763c186c928fe1b9c98586e4ad3721343de4c438d4a1a746214f2985663ca29c3c721270d5a6618085250dd1233e3968307119d35c618b8d71295d5a5e2e48d5aad171e04aa6968b0bcd5a560b581a6ad270c7c43852298b8248a2b48d531230e570ab47c5c10b862d2aa96c5c12a595a361699182ad171e048c1850b2a995a2628185e6a58701cc9615687806a1512b34d669231950fe2dc817d287d5a161c09164ad071bb4b40c267095159fe9a88478acfb58bc3a5567b84ce18f2b17c63b0c7a1284b17567981a6) (q (ReplayFast.packedGroup 6 0x1e2837c4fb08ed41b61bc825104d94196832906d21e619448845065a1ea4194322906ea1eb192432390f49e6b062c0c88f349f333e6478e4f919f223c427cbc18d1f2d3e660c68f989f2306347c84f3383163cca7cfcf25031a3e7abfdca8b1372083c4e849af930a26bc14a8f92900b011414b88052a5d5fe61d896c0afeb1854bfa57f7822e05babfad73d25255fce28185a329455fc63fd87e925695fbe77c858d1de95fb628194a2afd73fa42b48fdcafd3162c0c352578836113a171d25705c53fc60da8ff0a65b125499657e7882213b423257e589f2563abedc01f2fb553be3c985b529dd5f8e0e68166afc3018401b84412f615f7e046808b1e615f7631c97b0902b07ac1488814afb700cc22757d9820a1bb289cc05522715f5e5738ae30b862bc2beac05102995f4e0b38165019e007c04257d18a02107423c57cfa6fe1194be6c0112f97005c91c57c98b865f1e58481db15595f1658a8b6b03b62aeabe1c6a10d71592ebca85ab0b4e592c31f57bd89ee1afa1a4c06700d20d223cec3af05e60a9a29ac7df0f3a14d4b9757b98b5e17642d357b78396059abdac2d70bf118a629693870c525872bd9c4e50a295ec60308236ab531484ad457ad874e0cf29f6c14327d95e5638485a70b561094b2d542fa85e1d92babc5030985384e30d8666875b384c362869286eb0eb41ba561189821692af0c6a92acd56761bf8223229555be17f87912a561bb4373863d0c8213fc30a86db2e1a0b5c137805509460212204c2ff074a0e0c3c6840886eb0dd499a5563875e0bec3c88404aa6b0184b995515aa2a464aa78c06f2c82048c01b525b8e4e496aa71c6510c8e42d29acc2b526b145f6393917d2315532e144827f2ccd522e07e8514a4d701949355489807a04440c580f302de5d5c03c53dd899a269a948c10700da073c948538b812a0b3c073538989da1044231535f892a4d7a96ec111036205ba909c1c125b947062538107231b17ecb8350ff820613e4057802309853fee30a8694947b1b0c3734a398d861a524efc5b11cdd27561d8892281bf037c49a49238e2a4d4a47fc72113be484a06fc9d501be100c4a085bf03e6248c49d8a3d0af623fc51c83b127b928e64978913290a567247fc9410b7e24ec48e94dd03a7076c48340df93aa0d044898959223a237441680df070a570c104807100da09c206fc58301be16c451c40df91fe074c06f80db0bce56aa51cc8ff0e2a1e1ca4049f181ea01e24f1c7830ef9275647f94cb122d23fe51c893503a623fc4f189410e7a037c06d85ed12be170c4ea87af070a1aa49e249e39282257c2e187af0d525e544a749d5a23a236c88f871f00e601c403785c324361ebc1dc86a906e60c1487f807300e201bc8348ffb0c9615943d148ff9282447446d911f01be036c2f689e311fe250406f80db0bda01c401289d5291627c24ead11d11b6447c039807100de170c90d87af2166415c1dc86a92ac60da433489ec91ff250488e88db0e3e037c06d85ed00e601c40378063231a4e24bd688ff13e227543d791b3200642cc82b81dd058a13d41e185652ac654d48e053899282447446d911f13c7257c03885c313c6486a8c6c07100de538a522c61b272928f6012801b0af6053251cc94112b2286ebd9840293c75ee482b49038e0e1c140be93a307564e2a0e9c1d31206100c4ac490383a62564bda894083a7074c48e890312825f0c48187050b7a25040ed93a3120d277e104826e92ab043c29b85709207240c3ad894103a61c1406f80db123a46cc1df891703b61ce4483894f126a17b44aa93a31275240e49a89030e6e257a481c9030e3225040e98913123a245c0ed8307120e48444c3c12f29b925be0be896787560e72481c1d301b61cf406f85e712be1cd439b8385122601cc038806f200642cc82b8565129e55bc48b41d383a6257c481896712825ec449a870712de24ea4aac7190e061d0c3d788dd0d521aac447895512f744444bac4ab0d2525be8d99677077205aca444903af6e16c437d94e08a1f1cf42c141d392ce5ec44a081d30ee21c643a188e5114a17d4286961083a71e1c4b397b10e321bec383894101b60094af0816b03a6061c28794810b7228f49c48a3892034e94b33450f8e862374447918d1275074eaf087870e6e259c48989412f621c6437d87050b16240c9d185b10b3a1d0c46e88e5105a21fc45289870bea074c48089e32f5e25ea0e9c97503a6143a480c01b019a02bc8d09161026625bc26d84cd1efd143e2fa80fb00360334057807100da24044ba89df143646140c8850f2c3a3d24a788e4e92cf244c4a097b112ce5ef24c3c7370e6a27b43828903274616c44c38a452f5f04cc8c249038f0e1beca40490192065ebc48057c18b6645ba4b3c5bd0e321c143a188dd105a21fcbe097c5126a259c00d8025028e07cc4919185290a16c42af892908861a8c4a457c58e0e036c012818722b55f063c383b12f825f0e49a85bf12755f0637d94ceaf7f16c4a7057bdaf662502ab7c64f270d259e3c387370df61c141d293a312ce1d642d8956f13bd5eee296856eaac71944ab157b980de0d0c801520581e6077c9028078af635ec4bdbc5831282100cbdac72f2f654f762d993dc941b07cc50657b392be170c49a57b1928207cc4ac84030e5e15ec506ca0d0b862862bd7c5b12901) (ReplayFast.packedGroup 6 0x293406b80d5012e02540498e47153a16b2723ca4d01364a9406b80d5012e025404985af0b562a7638287090e1a19ac502c2511c0521b652686430f36036406a8097012200bc00e886d140a38ec73f8a4f0b16512c2f68a9d1cf6615c2284a9d882213b423f84d5250a1192527ca4d30b1281604d8a4d1409282e0c681e0940b036406a80970056024c0b485ed0bde0d842d7972b2e0121b604d8097012a024c4368e8d1d8639cc762858d141521b6502886c941703540158169012e024c39c835306c25c0438485ad232e29c2502c0d50056058a436c6430f36025c048802f003a024c7368e3b1d0639fc2c684f3037a104443682bf05663a1c73a8a05096621a443591f323b21194a50847b08fe394c73d855d08a1281604b8e7f012238ec26886e11d0121b604b8e7f0822024c73684f30b1a024471d8087140a12e425984d510da616c73d4a05837a13cc035886f01da1f4a436c0971cfe024471d802f003a135473d844f0af6114a04dca4d0c861e6c03580970122021c017801d012a024c5028a9d1c8e282c7279029149e39b471d8e731d0639fc2c682bd09e6104473c8e81013612cc26a8e7b0942113a04dc2bd0b1a21b4435886f103647643e9949b02e2026c00995389cf301ac07891f49c9f616406c80d50bda025c04a80930b5e585c2d54a4f953a539c7238a0b0c86024401580950126293c7278e991d8a0af473c885723de1fa49fc93171d4206240c791431ccd39e604b8f01082213b4017801d08ca11ec23f844f1de1293e0df8643012e00bc00e809509e615a473c8ec3057a3a442348467081a11ec7768451289615e45274e91812e025476180911c9a13cc035808710ae47cc8f787cd27f203bc74f82651d9539e632180910126235c42b87e91d2239e471e811729353a4604a80931d1a045c9444e798c86235c8f984f3037e01ac0438093057a3b4c3e680ef01e23a3c74b825f0dc219a2505c643012e024c7708e91141639e47698ee49c8f035401581689417025c77080911c8e00bc00e92a50afa15e422885fb14154a9606c80d50bd9282e7718a5709a2282a769c11724692a76398837d2549281604a80932b1228147698a9d07095fbe17b82a8953b024c9914a05949a2a745028739254928164f797ef1da62812bf7c3bf1d9910061d78400a54b0944335870b06d53b6e04a809325493b4e04a80931d7b0e941cf4a4d942e29348b28a99012e025475e8ed30d921a1c76d53d1812a024c1d393d0a51302540498e8d1ce63b1491ac8d721bf4a24a4d4a7d812203b407c8e44949b285c52686c90cd12936048809504b6097c1548d7a942f1cd430d98208f37025c04a80931dea3b0474a879b21be2a2c76892350eae4c1cb1e8a990d0e285c77e87772fde29c4a258a7d149948d6c2987350d9248d2c29d85330aa5dc4c2cc0d901aa17bac2ac0d701aa025404987050e121c3491a866b30b21ddcc2a5859812602541d1585586a2380ac29c0931d2a025cc2a5235812a3b0404b8ef51dfa1994343861b153129f6519985b30b1285e04b8ef5151629f4c2b8a3330b6285c2178eeaa1bf1cc48cb8731012a3b04048838121be097c12d8ec905523a741488910a1bf190c04980951d8200740168eaf0cd63bbc385880923de437c74e9153046d437e04a8ec10122437c725479b81ae00b44a9985f30a62534339838306fa095c75786471dfa025476081ef0576035401581691cfa024c74a80911c96025c77a8927246a2484c2b8edf128a4afc77c81dd031a13bc3cd585f951619cc50b985714fa6176a1c8a990d3a2a2ac2dc02f003a28cc22984af289629c2c2bc02f003a1484c0c84a894fb2a7454580d901aa00bc00e8a7d30ae17aca258a3308a62934c2cc4331dd5615e77c85c314bd61562d497ef14e1614e8b2919701b2035c0168a630e661b6c12b98519dfa191c757584f8ea257dac26c3a9053a0b2c1d081c701cd612e01b81852c81612630a8033050a0c7c9ca92f722a614140c284c2b08f025404b92f6aad31124ab45845850a0ea42b382ad020202bac21c3b304460a9ac20c29d0f4d2b6656c8af702662a8ac1fc7110e2a1612c1ec74d0dd953f645594fd0dea18da0f8c1e903e20c8a122c1e9048947fe39091ff2b8560ee3518b3699f30bfc67c58398f7e38da8d1c0f7234560de01485a492e71a7c4b94da58d3a3692c1ac6a31b0560ce3518cb4b0631b44373582f8a4a58aac16c7010eaa5d22c15c2ef049a09cab7cc5250dd92cee5718aad02662ceab47d68f2df22daac14c73906e5609e36198258f02575cc0986e6a147416480283432145608e05482aea6a71c541db9352a85350a414658218da61992970c02125c1607e1c2826cb03b142c281936eae8b0724ba2581b8e6a1b4c333581988a615dc227581780ca019c0358e7c83c717cc0f1581580ca03d415980c885c70b8c92957a38e2a5e8ac09c4e12616460ac08c5c12a1545ae38f85bf22d5603e0c8804301da02843538e36a38f043c0d991c6b01b16bc2db8186a957103c25a94ab08715d8e0279762a4fb016493e517ba2c214b48bd580b80ba0cb40a3818507395d3630d974cb013208c172580780ae49f2c02c5b90abd4cd61bb9334b0071b049b74f3383223ccac00d09d0c924132bffc2c1048d5ff632497ceaa0f13d4a835109852a135456250f581d6))))) (q (q (q (ReplayFast.packedGroup 6 0x24c1cf83a30eae1c342d5409b81364f4448a409b864200ac00e8979289624840c4814712e6026c04a893f125a12bc4ab984712a525ce04b809101264abc54e81911e7124860488093130a611c49081a312e6263a490c321005600744908146930b0c844908095130a2624ba6869d131d254e4a6974d0ce2254a4bcc97906420244049801d005605340d194490136025c04a8a49264a5d34547871b2aca572c3188a42951f026c54a8671151d2926049832101220074015814d034651244bc809b2aca3794524497981360c840488093003a00ac0a681a3289225e4049832101220074015814d03465124c238e3b2aca292271dc321003a00ac0a680910126068ca248a9d0d0a3e4a54ec0970122024c9578f9a92f355944bc4a938b6e4ae2545c091012a4c3a500c01d005a2802514c3b72881268e51489a29313026c4c486711309257651994590d4651a4545409b81362572500c2f7046d1e6e06c80d5012e024cba0409b81360364017879b08f126be3a787512ee51e6e06c802f01361e6c2384911891e12347e7479b8f36026c24d8a0112211e6e9e8809b01b20244015801d005a024c1478a930cae126c2bd937b029a068ca24863b046e26bc3cd892c9527026c24d95d694fb0bdc3734a638f1e036401786c90dca14842384a5594661a7c54c4a0185ee613ca2049ef85fe4b1a04dd3d1013526c604b8095294d2516383870b0cc924e601d867f21ea221645a87ba8137026c4ae888512430eac9a2491b890e204a442c01d0056051c44294490122024c2bd890b1362249a442c01d0056051c04880931216266c2438915124e15ec2be8939126625148d088851066246c1bd81db1241246e8c2891a93b329ec37649b1890e266a436c0d901aa512c2bc85e684f30c5cba4409b813621b4c2389b104f2274606c80950126562418b80ef2e4e5d0c1d049bf8c923bf2436c09b04f2586417b886c93670254049831722a526c613c9577013509e604d8279308e599a436d847136509e617b809b308e035c06a8095012639b4727886d04f226c41e88e030e0e51e44d9ca55153126c643693d10772035c06a83e9153a035c0168257012202544f789d113722a4c3958307303e082413495c3105620d41a2864920f23d824cdcf371f3121b60488095152109e604d8a631c9e21b406b802d04ae611c06a8097010e00ac04a809302d229f44cd89b1136609e47648ecb1d763a3c7538e7509da0aec0f781b9247109e6c0b809b308e189c04b8087012a024c16f829304f23a347618e730cf206e427696269367025c0488087012a024c7218e4d1c9638f47228e411c7607bc27681b92979266e04889b31336392c3248e4093673b243248ea69337605c04b8087012a024c13c86491d4a3ac47458e7105260acc27694f484f3605c04b809501263bd47608e951d5e39f415d81ef052606e408b89b304f23ca440c84b123b205ca436c0d7005a393c12b8e6d0772026c048809527a221b41e889d9137e2804183872b14c609bc4cd8209064620ac41a83450c923b0472582931d9121b67278e6d01ae035404a809307d2380c436870728f22a4a727c09b14c6393c4dc86a7146539b604d98471db6599a436c0d70136611c06c86db005a095c43698509c9f1e24723486d8c9221b2723c6130e6219acac1952a9c7f09bca958256953b4594065801d04d20214252864094c7024404a94568137026c531895c95230ea41554a7f8e0e4d9a531c78901b2035c065801d010a29fc1c096850e961c1c3988a63094e1b6c9d786e904ce0cda53fc01d019602143c480d914fe45943a5873114c6129c9204a7f803a032c042802b14fe5da42bd97d494ff098c00e80cb010a11ec53f857b289129fe00e802b028e242c04880931f263e447cc86491dde19f445a8810935f024404981a3012e3e947e68633135e3c7a3cdc09128221e6a52fcf0f0c663c6a3cdc091012a1e6a527c09701261c1444b9462949b17b444bc5af0b551e6e7d38fb11e4244247e740ef812a024c1ef9588813703bc04d985d0f02584a077c09b01ae035404a80932b124f449f4831726225d248a98751003a00b411b809b0122024cb0989932ff63a240c68e3e8137026c3cd80ef10da192453f8a4d112e025c04a8696949b035c06c80d5012a024c526486d81ae036406a8095012621b4526c6db140a1c2c70183a290db035c0168257012e3ac404a886d1d72191434b8a9081df035c0168257012e02540778a4d1d6221b475c8645264a2a42526c64912a503be077864914fe1924a1c88978d3a2a42077c0d7005a095c06a802b01de05a473840ef81ae00b412b80971d6213b40488e4101263a2c04a8ea50eb601ac06c80d5010e045c0dc88971d6a1ddc75582bd149a179c2c5817323b2032407780f11d4e1b847594a4d8bf63acc078818d23a5225e0498e8b0372025c758841109da00bc00e85690b1a175444b91f308c611ec23f844f1d59281604b80950d3121b675286871d71026e06b80d5012a024c526809b10da1c1c39c8e0290db2a74527886d013629343cd80d701aa02540498a050e16380cb0c861b012e29c454c8a5f0ad23c042578a32940b2a74527886d013629343cd80d5003a00b43358a0506ba5a8c51693d129225fec11b8a5f0ad23a82502c0950cd6026c52680d701aa024c5024a9d8136) (q (ReplayFast.packedGroup 6 0x1a04af14ebb84d23c5a753cf210c860ad4759809b00ea0b74704807b09ce13ac2748f1d1e4e3c8c039810b26123c64aa38f0b039a3a9c8a34eb38006003c9544eab811e139403d4ea788d6026c32b864300e63a9c1a097ff23aa1ec403c803902c6049cb904ea782d2523c092935690530ae407e882905ca19142738ea711865f0a753c2b901fa20a41728645090622c4352867a9053191424182b901fa139c411881f105247cc432887b27e2119c9b186bd0a32102c20885c30d023c7cb2d8f229d3f3c5415c80fd090a541c7888e9f1d4b096c78b4e9f9e2a3c9424282b909ce03f4787803f00f21ec43dd886510f64d8c34f948a9d3313d4a468f269d2b06bc0b34e91876e02a40d64e8f8f06039c9cf9299267535c639b878307be0e9c3bd86c31ae13a363518c709d173a04744cacf1d0f1a9c5984e858d4a5ada740c6a51cf71a8c5624e759cea393a73cc2f7308539d635294869ce73ccc7ca4e718bf209d2736d11919ad2afe1d48abe98231a8c6084a6394c62d22727cac7153e04cc55e4e45a8223f3a721ce431fbe13547904e4389b6133478f4e4181ee4b3c7094e3d881a4fc20a7c057029d38ee28a887510ce12d271ac05f029d384e26697b29bf70b0c03d42ad94020ab26f2c1c7025933869168514997b5d1401446bb857e1aea651c731189b1b047094bfd802a118a55fd153038e0e6a54ec28505552a5654f86a515652a3e243893894c756345784a498e161a347014a438412159a506cbf70d4a3442504c1072f010fee0b889850bf60fea470cab30d462aa2409caf50d4e2afa407d73d0d8e1b9a1fdc4fd2cea17b20b8c3fb264e05c43f6cb1f0ec31a8c58b44038d4a1a8c5fe43fb8f121b94362923d0dda100c53183fb0392586a1fdc7890dca298c21481710d821aa42de898507f615e45218b2116322c9c58d8b1d0e521d821fdc98507f617923b0c76127c649c21fdc7890dca1b1437681710b7a26144078a0d0d1e1fb454780cf039e0fecab6874a87f7157416e89850e220fecb0c826505ee4e4ca1581a32f8a204ca6f8ca30d4a2f8a409ccdf0d463382407c5590b0115b6296854dad4e15220b8c7890dda204c0b8810503e3015404241718f121b9436092f902e2204c4c28a9511c2121c2418a9d03923a5c0f885790ab215742f293d51cca162c0c592d708ba0eac55a41f18f121b9436092f902e226145248a9d039e2a54470848709063b8c376923d1026072474b8a091d6619241a18de508b215b42b28117011610a403586a90b7a586466c8cbd05821d844799323105a21fc62681f10a9a04d440782489bcb331439994c8953b1e2437286ed1026298c362923d0806586a54aca490f121b9436092f902e22a5424384831d012a5652487890dca1b0497c8171152a12147424a498f121b944098a630d8a48f42018985039a292407348e188061e2437286ed0d824be40b8881314c62a5424288e11dce0c0498448e18f121b9436092f902e22a5424286ed11c20d0c75b825f1db123863c486e50d824be40b88a95090a3b6420187890dca1bb436092f902e2204c5318a95090a06cc07d84e70602097c89f8eb703923a6c160808b11c211748f04a9588061e2437286ed1026298c78380f3217e2a5489f9309039a072486a901b20622a741329045007e499254ec6ed0686097c8384a958f1258aa524d6c7148617b2409c7890dca1b0497c81711026295c4c790eb09023c1a4c7c48508fa3bca409c7890dda1b9436092f902e209ac40990bf08fa42b2409c47f090642a20b8c17108061e2437286c5247a1bb44c78efb1026298c524961a951f15e42f64a63803a00bcc23886d08a129260b890f9131e3bec07b87890dda06bc0e681cf202e434485a825f1c69263e0b887890dda09ac85a41718f121bb40b88105010a09ac02a90a7091242c20b8c7890dda026c4c2898f1dee122477581710bca15e476882652726112a0b8c789130a1bb4372923d0d8a1b042c58a4302e23abc12c8a091d3a151c2ae85ed1cc206bc0e681c9009239f474a8117031637ec0b74a438f121bb420185db14851fb6a468a2882e31e244c286ed0dca1b1477b840302e21fb40e48a43860244fa3f6c6811d2a2834a46868f1d8207bc514855d0bda39840e7811103161fb476f4a29a7a6112a506c5ab0aaa16020b8c6810ab217dc5068ef509ca17942c585b30b36112c74a9393036201848fb844d1c96102c0c684b9239e05c24c7c7890dca1b1491e86ed0d8226143888813091e03cc4c787590ab217dc5049067145217ac97981af039a4334a929012945303cc2c585b30b36112c8179393036247dc7ba803b031a05c494b87ea941b1664bf6498f8f121b94362848f102626143408757131e28342a3855d0aaa17b42f28fd9039a073c0e4803d202643342d5902f021e1a3c0c5907f026e4c543ea4a0d88961e24376939304ca42c24c7c7890dca48f4376848f10261b042bc898f20ce282612c93932c26095c010803508a1263e24787890dca1c44b0980f32fc65e44809849321992626782848721ed100e201857903e654f450493270d46283a201c985080628344a049858f1250e4361982709c21b942de85fb080525e630986c90e6a298c3324495892a18ea4a9c14312a525ce128827292a70ed42dc9608924300740168237140228a248ac097012a) (ReplayFast.packedGroup 6 0x139c07d885b14bd3a8e00a90791e21092610a8f2109ce03ec00a8f11058241e41244215842a3c547518a5f9f9e38e210acea31c72129c7518e391e4a3aec10a913114be190458f42159d4638e48988f2514be00547888f0f03d20b741368ea31c7203e415a8f25019e3c6c026847f1e3a021401191330c86090c40488111016200c45a8823042a19e447582e906421cf478c83eb07ba0e127f7cfef1e1d3a8e79280f3280a005478881af25f63c7432484872f9e0b0478c8ea3239601fa97dd6171e3e023c00a8f112aee3c8ca0281af01c64bec793961b249a53aab0dc0151e2201a40d787b1283e0ad43708f149bf70b0c6fd5405817a55dc79184f3280a3c72abbc0151e2206bc0e681cf1e1655b6a928f18a80b13bcb0d467b89364f5a0adc48f2c69005678b82632ada5c6c3ed9577035e072c0e38ea31e16491478e867b02b63c9c00a94049d4706bc0e581c7039e3c2c9228ea31e455c6e3d8971b2c115cae15c82e8ae373c94a7a80e301ea4dc403f8f1b090e5ade9bd8f1caaef3a9478794f528b238e401f834101ea01dc3d887db2ada072c0e395771e155a9e7cc8f18ac6b13a4935562b8b6a157ab13c4f509d613c478e8f212c373c7cb0bc49b228d560e2b484668cf719ecac15609a8b238e2ac1d4592ad953d6a9e8f148cf751640e78f2309ee071c786808b035e038c71c80f329ea19ec7925577a3ae3c32171ce391e320fb415b80f31d4a3c3c01f82e3051e0a4478981fd0a46444c1468f1d0c861a3c9ba8f1eaadb38e40798f192a7a3c5447588231d4a1ed4aa2d2531e1d54f612f8f16a497492c78a54f5a84253d478e467b81c6038471c80bb057e0b1415c8f131e323c540fe81cb038e073c7858f0d248a3c8c12c8f0f007e01dc93287b10f720d043ed88b304ae3f2c3218f1d26f63c6c52f848d0cf553d6045924f008253ae9bd8f1aa5f701941618647258b48e4817c8a7000e5512761c0730136039c9ff82b105aa0b2c7898f111e2a07bc96282431022211497d86871d863c7a2e3c2c309c6141c27d85010d7a3c8c7908f1f091e03dc75585c70a310d7607b926a802b07f478981f51e1e00b4013835d0cc200548178f1c86bb07f478981f51e1e00d40168027297a3c742b48f232612073c1ae92890215532633094bd8a1211e2a53c2bf1e4e0acc78a801506b94b3e24380c701760ac4038809b08224b3c321911304ae17e478980311e1e0acc01f8f1500f21ec442a846329423c2c2b4835d26123c8aa50c1cb02d14b3e05d9375007e4b3aa4cc2b7058a3c54793810909fe49fa9b4c4870c924da240ecf1b081a2072a31c2611f4e3c52a2cc2631e2d515e23d848d08e6105478d5441881e4f72962c09b0c92191c78e92c51e4d503e1678f13011a0b2478a82d71e4e019c15880e501c203f427587d30f9621143f486b90d7a1a1c3ad875f1e3e3c8c2f7858b0b463c349228172849306fc0338343281e1f34901880b00260922a07c00d001e53aa9fdc08d03de52f29f4c2490fc2526299bc1b3036a49ee78583611e31005604686611e3a01ac07480d3019e034406580151c72041c9548f211e2a139c1598291239e47aa00ac6611e3a3c94074803f090e01e43d887b9002a209c78a82e585660b9200ac1091e42005427384eb1e3a1984793401582123c8407480d3019e1f6c42a803f0c860234704927b1e3a1214a0788c7205200543db87ff266e030c15e82bf1e323c9c32c865f27d23c2c2b481591e460d043bb92bf0bda0fac9fcc5f103c94fa61b08169024a5c6a99bc06523b6229c78581b1036a3c3478c836127dd49ee0848f2101a600fc792848f2052190c10487b911663c94247867b26f6297a8e4d1c900f10d760848f2127d203a40828e3902123c8499b8f11011a034c0688e0924f63c749fc825723b60af478c835d06c659fa93dc1051c7206cc046806502123c8407480d3019e121442d856926b63c8c3d887bb0f6a229c43d9291057e3c64793877724f617b29fcc03501a611e29f4c4e509ce4f8e78f97d11e394cde04681b305764cdc8ed9525068213a42758f171e323c8c793936787ea4afa9b1c56920cd498e2749262a62b126c790531189d63c82987c1cf0eee1a3c96bca4d0bdd4b3e78b825b1e1d4abe75d8f0ea55301b408280e6a53306d415b88a6a523023415e87cca50f0ad415d8f15250e3c4a944c4ff0eee17ec2f65285883a44b28fbd26d27f547d60388e0924a601dc787803903ea010401b926d1e35477678b83571e15473e0d781b303623c2c786812302c544262418f24a0ff119483cc6491e49419e0b48f0aa05f4c24b1a4f2989e63ca4791502981ee01e2804c2b71e313f7e78a8fcf84d63c5a7d8c0fd0a313e9e4148f249f4b0b4c282868f0db613142638783006a16749d2828c85cb0a44172485d86ae3c5a40ec6451e36297c23f93f110ba19ea13dc2bf04f6207435c4f9bacfe3c727ccc3511e2d3e5603487d3247221bc00b84b88d6f0e4c3ad838920121a0436a86b71e4d3e4e04691dc9f23005c1974f33afca3c6a794c4ed09ce3c7c790809725213bce2d191589dc3191c7628edb811a022c7898ed3872e3c32765c6810d713b1615a8069247248848f581e703de226c1478f130d720e241cb8681072621c26fdc6471d6637ea761c50100e6191c15a93ff1e263bbc40888450d72))) (q (ReplayFast.packedGroup 6 0x215c78684c5113301a4340868f10d75bb47894825904a3c8c27994bd1e39209600a94bd1e3a139c790882509da3c7a412c5272cb61b0c2f648198a36174c0918f0d037612dc78880690116049c09283611c12032440c84e709ca3c7478f93572fa120660198125024e146c0918f0d0376022c1b084b71e2201a42e980c90056009400a88191e46209479092932495206670484e909e63c749ab93152951174e012802b002a03a407d80e709fe3c8228dc1231e1a06ec1dc84b71e2204941b0810d004a00ac01880151e4e146c07480fb01ce3c8427d84fd09f23c747918f1f0ca21d7c2c685d3118a21acbde88e90d02217478945d381f63c8427e8f2309f23c7c2c680bd23b222640b781d90ba5146e793851b1031437ebe584689033048c786808b06c206ec25b8f1100d21afc910889b21be3c8c40c914f8c8e3c9240cc75f06c25ef43408818a1bf1afc01993311e3a5f8c25b8f110ca2048c786808b06c206eca8246bf89ea13c49f1451b9e4e12dc7888069024600cc012802b002a190c86f873510321afc27184f709d613d47918f211e3a17b428d92ea8d7f1a043218f271e1a06ec04583612442032444d91d90d7e1d7c791981d0376043400a93190bdd20660918f0d03760ee425b8f1100d204941b080311031437e3218f2702463c340dd83b9096e3c440348127024a0d840188e090e1e186c40cc85d1e2607bc40c827d0d0e3c7c7c9803309c6131240cc08b06c2043440c91ef23b21f2c0b984f509e2162c78e91591e3d2176a5a828c896f217425b485989ea518c71c848510b2198e3228f24896f049c09280311c12095c25b8f1d0cb7196c331870e896f382409381250062095c9688f270c86048c7868361229e516471c84b709ea043407d8f2109f213f478f8f231e4a104424390df08c912dea2c84b71c71453e7048127024a00c412b92d11e4e0094015801501ce453c71c9463020e3c828a7c02b004a005407380e9024e0494018825702463c341b084b79c124b4479384f50c86022c79284871d2a21621b0c2b106c2453c7938031096e5a9c3608256aeab00547e58f230bda17eca9e810aae7b3c840838e39090e01fab53c4b72a7a3c5415b96a6a99300cca64514fa29e12da94ac0250056041c94a4361896e0d84793914f857253d2804cf2310af526c78f415da29e05721b0c4b705620434018900909fe142428585051e423c747918f1f10ae095c1a0910906c23c2c2b49213229f453c9c44361806212dc158885704ae3824091812706ce0d8478c978f2e7941fe18d812306c2271a42bd0090a123c742828f1f0822142c79184ff1e4212dc063810d0066007c012802b1c12190c792848308ca215c3f4960d29364b440958f0ca01300ac1588025002a039c25b8033003e00c4704960d20fe4b4412b86db06020f7c8048f14a5a31964baa507f806600ac012801f2c1a12dc158810d00620054093854302563c2c2658f0d1e3e41fc32186611e3a271c91a92d11e45271ea5a89c7074541fe12b86db07be52e4ac444b7856200940158031002a3c4415a82bb1e2a3c4c83f84b705fa0a3225bcf1105763c4c1608f19072e41fc1618f27002a12dcba0cf23261f1ddc98785430bdd12de78882bb1e260b0c793868f1e3e1a041608f19072e3c3483f8025250e3c84063810d0b1a526c3f7886f097212dc20896b7282141fe78882c31e4e141478f85091e3a10442858f23004a4a1c79082bb1e260b0478c80c7021a0e5c786949b0fd647cc884907ea50f0b0c793801509fe4a1aaa2c7790e061a4a931c68b098921160e18e9506a63c62408c1b724c5171e32382c30486204443d88450b8d5266018801520ce190ca4c824b1e2152660d980fb03ce00b400a82c3293202340478f131e3e0b1c0fb85011e1e4aa471c824323aa1ec49295499858613ac07d81e724714fa616185690ca24fa21e4c4eb09ea13c47908f1d1e3e025c46643518eb606cc1a080e901963c5400a807502163c5c1a88f1929320fb41e488410f6a096caa2573d857a3c4ab8dc1bf00ce03ec3d8800d114e0b0415b94f51e2158d601f949784b23c3a9eec8ed1e45269e15a80f90a1206cc034849f27ba190c23993d725f2102c20a8f1f1e463c6ca0f9411109e269c79253dd856a03e40f482431012470c42893dd1e4613a4a4b808f2c37451c78f53dd8a12451ca6684711e3e3c6c20593dd1e494bee166920ea53b023494e42159e4a4bc420e84151e3647047908e4309122c5a00ac01525f608547909577891e3c92a75c49f228d4bee97d80159c72005478e80e3019e501624f824908e14bee10a8f2101f655dc791913380fe3fbe3dd8ea390f623b252fc87b0a2509260118084802b085479082491e1603ec0e28f0d011606bc00a8f1100d2072c78c82c1039a3c8c52f8e39090a498a52fc0151e2201a410a8f2104923c2c07d84e7038a3c3404581af03963c6416087cd10163a8c52f83412fa53f3e23e93049d47085479082491e160714786808b035e0054788806901f6072c78c82c1039a3c8c23d92628493085479084e7002a3c440d780fb049215a479181cf03923c64786924505820d0c04591de94bf005478880cf282a3fba124c2151e4203ec27380151e2201a40d782491e32071c786808b1d46297c3e691f32212119a52fc0151e220ad478a82151e42) (q (ReplayFast.packedGroup 6 0xb2c12782d11e2a3c4478980f927f508564f88e390fc606ec78582151d973c641a18ec3a8b23c4210ac9f11c72138c01980250056005410a80e705b23c9c8969310842b020c08382151e4213a479149f193e202f427180331d2b01fc23d847093e301d427187e3068206ec78587b123aa3b0c79084eb09d23c9c79189f11e220d0c74a8f191e2e4d9c0854ec38066138c99f4e958d7e190c3f181bb1e16009400a83431dde37ee78c93ff1e2529360dd8f0b004a00ac00a930b02123c6493f83431e211afe01986bf08f129263db807e90d70e5c789482186c2444c789808d24d51afe3f1834103763c2c019803101ca138c28384fb0a12095c7918f211e4e3c440e080fb08ea11ec24f86bf1c711f8e0dd8f0b00ce0d8401987e309c6141c28084fb1e463c7c79081c1011e03ec3e9887b104211d423d84971c263c6a410c7e30a0e3c8c0dd8f0b09c6070427d8f2101f604341b085011e3e023c90180670fa621ec910889b0a123c9c069801f0c8611b40428e391e4a123c28c85c30d791f8e0198471149245343db849f1c721f8c788886b1e2a125c4108f1a93e313aca648f2690d700ac00a928c8fc7127c71c8a49229a1edc3f191c308f60d844f88a4d1e2a02f44354a4d88f60d84526807893e327c4526c007048129260dd8f0b036629221a9c3531e4d29260dd8f0b021a0562462ceb323c121ae0dd8f0b00ce0d8401988c505920b2c1638f111e323c4c0df808d10d61f3407d933f1e4123160dd8f0b06c20434012802b002a039c46692a901d23c8471c81b302b2477c8a680030f6e55dc03c4899aa7a3c42435c80b25a645b2412c5070a023c8c2c68f1e90434dc4792451b8fd6202c0f784b7868609020ddc1bb096e3c9c16982d90246479a25bc1bb096e3c5409182cb058e479a25bc4b71e3a146c78881bb01ca00cc1278478896f146c78888211c7201940918f0d03760b5478c80f9096e022c1b084f52442209c1f680f92e5520860dd851b1e220b541678f131e320fb407c881504ba3c3a28dc0f9096e048c786808b0a363c8c27b88211c72453c07c882490bb03e43288825aa124aba35fcdfb1e49146e1b080150a3613ac27a84f10d7e3c8478e8f1f0c864d7c9428f1b1c723c949b887b123aa2094123451b80d203e425b81231e1a022c1b09221104e146c4758f18904312dc0918f0d01160d840dd80e5006600544108f1d0ca24784412c34102cd208623c84710c861a3623d807a8a3703e47708f24896f048c0d88f0c86a73b0c79241bb83763c7428d8f270056009400a835301ce00cc25b84eb1e42149497544b782463c340d884b71e22146c793914f096e3c4403481231e1a022c1b0802b004a00541a980e701d2488444d80c923b21a3478f851b1e4e043401981730b163b2c26541bb8a363c9c0158025002a0d4c07380e903763c6425b8f1102463c341b0865109ea21aa346c51b1e4e00ac012801506a6039c07481bb1e3212dc78881231e1a0d84278868d1e3a1944435468d8d1a1d6c28d8f270056009400a835301ce03a425b8f1100d2048c7868361006611e432181b128a91a3628d8f2709e212ac0158025002a0d4c07380e9096e3c440918f0d024e0d84086882525ae3c8a28dc01503763c6425b8f110246049c09283611c12217444c86810a361c3c3468a4924923c4a28dc85d06a6382400a8123024a049c0dd8f191132231478f802b004a039c0748f0d06c204341b2851b07d20fac8b98f1505d220843f4949b2e812316345868f0a361c3a44cc85d06a606ec78c8127024a00cc70497270c864d5c78e8899098a3c7a44cc02b004a00541a980e701d206ec78c84b71e22048c786836109da21ae0d8808b23c20d04bdb482580d2022c0de882490bb00ac012801506a6039c07481bb1e3212dc788806902463c340458127024a0d8408680331c121dcc3bb870f1e4606f49318f1f09de209606491d92935146e3b983651c050d4e1a984b70246049c07d85d31e4213f427c85ad0a3520660798e388a373c3407d8f2109f23c7c27e8f230b1a13ec79386691e2203ec79084fb1e3a19445ae435383763c6428d8f1706a63a5228dc4e3096e3c4403481231e1a022c1b0801f019248843e691d9238647cc28d8f27104a140427c8f1d1e4219447c884e301a611944638818904b048c786808b06c2138c25b8f1100d203248ec851b1e4e1f348f980d3021a007c78f949b1e46141c27e8f1d1e421944208926f08ca206671c847b0109146e08688248377048c786810d0a3620648ec81bb104b142c2829008837720648ec851b0ba6048c78681bb077212dc788808b024e04941b08031002a3824412864326ae3c7444c8f1310ba21ac340868f1e463c7c279858d1f2922660dd8361021a00cc0f78f931dde05cc27688090b163c7c8f7827d89961a0413e486b90ba1a3434786d30e1e293492548258056009400a80e71032476428d85d302463c340dd84b71e2204340198825118a21ac78f889926324512435c0330a362314a5e8f1d0ba6048c786808b06c206ec25b8f1100d20494093802b004a005407388250fa621bc910881b077200c4208886b10ba3c4c0f795390d424822435c069002a382434084b90b16492c387868d10d5492e3b885ee918b146c2e981231e1a12dc78880330056009400a80e7104a20648ec810d1e46) (ReplayFast.packedGroup 6 0x7042b481728ba7174c13ec0b91e1a00cc13e45d387e23c5416685d30d1b06ec78581c100f63c742b48361021a478a32bc26b1c71175632881728a374a9c1e243f181f206ec78581c100f63c742b4836120f205ca13ec08d011e3c4c78f85050d1e06142654173a6fe5f3423440b980f63c740dd8f0b00ce0d8404581b901723c442ea8f1504fa03e432181731e4615a427987d310be437a0b9c5d504fa02e40dd816b2ece01ec78e817309da3c7c74c866a82e71a3479386571e321ddc01585d51e2a146c012801501f20fc407381bb1e1606e4045806706c204343e587e902e6162cb6346578baa3c5405c8f1103763c2c1a186568bab1a3479380b91e2206ec78581b9011601ec78e8361021a00940158015059a174c1f880e702123c842738f172842477c791834106864d9c78c43f18d1a3c9c0dd8f0b0372022c03d8f1d00ce0d8427185050a1613fc3e98f1f1e463c8442f83f084fb1a3479381bb1e1606e4045807b1e3a019c1b08f1501f220243e9885f04fa141428584ff1e3e3c8c79083f1882215a4884846284fb3c5407c81bb1e1606e41b0808b00ce20243e9889d0f9647bc05c8f110d7e3c5c1a18f190682146c3468f2702d600cc00f8025005600541f88f23104a3c4c3f180b91e2207bc03d8f1d03763c2c2b481b906c200cc3ad85d50b16163413e8f1e904b01ec78e81bb1e1600540b5868d1e4e3c5428d86bf068202e478883431e323c5c1f88f230ad200ac01280e701f206e41b0808b00ce20243e9889d0f961fa40868033104a1d6c2ea858b0b1a3c7c34784ca904b5c34347885687e300ac01280e70066007ca5292bf07e2583498783a0901306ec78580b91e221afc1a18f1906823c5428d868d1e4e05ac03d8f1d0066007c012802b002a138c27984ed01ce3c8c78f8777294a1a3c3f1d60d1c051afe78a851b01723c4403d8f1d03763c2c32b8f190d7e3ca44648e388d7f3c5432b8f1901f21a3479381bb1e1606e4045807b1e3a0d840868015240615a4791850b0eee4a242f685fd0dd9195e28d80f901723c4432b807b1e3a06ec78580250056005427184e701ce3c8408395471c71146e07c868d1e4e02e478881bb1e1606e403d8f1d06c20434019801501ca0b641698f191e260d0c28d865702e613cc27684e70b163c8c78f8f2109961b5c2fd920c8d1b02e478881bb1e1606e403d8f1d06c2194427a86bf0fc63c5407c868d068627c478c47e38d7e039403d8f1d01723c440dd8f0b0372043400a82c705963c4c78c81ef06864fa446c868d1e46202407d87e91e4241dc0b946bf80f63c7405c8f110ca206ec785810d004a00ac00a86bf01d203ec0738f2109fa13e479192351e3d1afe03d8f1d09ea02e478881bb1e1606e4045806706c248848e186bf1e2a2174197902f1c711afe0dd8f0b01723c4478b807b1e3a13d40dc83610116019c91091c30ca20994a588f0e8d1b01ec78e84f503763c2c0dc8361011602e4788865123c10ba603d8f1d03763c2c08680250056005407480fb01ce3c8427e84f91e464dcc78f40b980f63c740dd8f0b021a00940158031002a02e417480e901f603e47908f15059249fc97d929304ae13e47938f2306823c7c792864526e50ba60b580b905d206ec78581b9011601ec78e83610d1a3c9c78b82631e4a38e4322925e8d6f13f42fd85e68d1b022c0dd8f0b03720d84033816b01720ba4064914d021a00c416b825706820562174c07b1e3a06ec7858025005600c400a84e309ea13cc2738f271e463c8416b929304ae039c18d8107025a38e42a183512d8d08563bb96c6817305ac0dd807b01720ba4790816b042a0b5434681bb1e1606e4045807b1e3a019c1b0810d004a00ac00a84ff1e4a039cb9e81070f621f6c45384f32eaa1ddc79142e984a254f478a816b042a0b54346864303763c2c0dc808b00f63c74033836109ce216491087d31e4e209c42f8f250906560c1748f2307d64afa346c07b0376174c05c4215842a3c9232bc1bb1e16022c033936c842b05ac03d8f1d03763c2c012802b002a02e416b85d3042a138c27380e71e425cf408481070f623c543ed91d706820b8a10ac1bb00f605ac05c82d70ba6190c0dd8f0b0372022c03d8f1d06c23c5c131925f1c7102e6bb389450cca1c24096407b83763c2c03382151c121afc03d8f1101723c340dc83610116195c910889b0f961fa43308f270c860434019801f004a00ac00a960d0cb6150c0b986bd0d72209434091590eb617bc80446578d7e01ec788824f004a00ac00a80e901f6039c27d8f20817304a4095865a80f7195c71c86bf0c861f8c0dd8f0b00660d0c03d8f19017207040dc8f231e1a141c1cb8f131dde47543d88e9480f700cc01581bb1e161f8c1a18f1906c21afc32182150cae38e44f88341002a3c5c3468f1507ea233479080fb07d2019c7c98f13072e3c34045923900f648840f4847b11363c3c35b84708d1b1afc765850906c203e410a86430cae38e47c98f1303763c2c3f183431e3200cc1cb8f0d08e2022c3464ecb86c203e410a86bf0c863e4c78981bb1e161f8c1a18f191e4e3b140458ed293e30b2c1688f151e2603e47c946578fc606ec7858ecb1d86005435f821503763c2c0d989f1252a3c8407d86431c123c5c13582691e2a3c3c79295091dc2022c7938f0d0cba195c8c049f18c86)))) (q (q (ReplayFast.packedGroup 6 0x6f494180e71e262064165808d1dde3c64405846703763c2c0df83432c4e2312233c2911c72123478d94cd2c4e507479142538b8e198c793809b052238e400a927f04a63c7412c8f0f01e6119a129c4e30592026c0048015119a11bc2368f210cde00e48a48253293119be1488e390592026c00a88cd1e42123c07d90290f721eec459887b0cfa146439e85f10b0d171e2e3889888cf0a4471c8487007e138c004801526ea01e478f87b10a06215479184672b0647749b145c78cc63c9c1488e39002a0b0c0de92831e26206477791d50f62171c78e84f50d19171e1488e3928ae0a4471c807900824b5478d41bd8586026c1488e39002a0394271866f0d1a3c7446685070a023c847918f1f091e3aac2e381bd038607bc786886b1e311a3624387968cdf0a4440c466381360a4471c801500f60b3479080e701f6123c28485051e3a3c7c937885f0f760a4403f8e388caf00dc20a841d1e363c7c2e9c4891c25132e15c87cc85233f7c75d8f250cae3c9c04d806d09963c8408380150ba613ec0738f0f1d863c9415880f90c8e07a4121915510160a444118f1311d60b4478c46579e4a026c03684cb1e42041c00a85d309f6039c07c82d305b23c4c78c83ed1d76205478745d389963c840838f25013601b400a8f1d0ba6195c79384ff01ce0b5c16982d91e223c4c78c8eef1016208c95692ae8caf3c742658f211e4a3aec898881c8ba7041c792809b00da005432486451e223c9c16b920e89973b0c00480150996058c78544cb856a03e479281b309963c7427384832ff9132e0d982b500d23c9407c84cb093e174c910882711d63c6478b8ee104d23c9c4d38f0e8ba71394b0d44cb811e53ac78f4469872e3c62203c4e708fa4b221e2cf270a163c8c03580fb09c607d40fe8f0f1e260acc0db929c86c33c5407c85090a023c9c78f836103ea07f4787940d1e250d862808f1f0a0e3c8c2848f2701f2002412b83512c120cbe247832e86a307040e1927a865f019404782b909c655ec9359411007210548a442e9a99a55dc78d97d10082390478f42e39e2a3e6478c82e301265622171d337068203e40048317078a210420387b523d247d41b38f0a802f475442a832f002e4fc213ec50d056a03e43218eab1e3e3a9c79242478c2a18fa0ddc009002a058a0b9c01500e24e2c78987b9104e1ec443280650136039c93f82d705aa3c547938f1901f213c49be972b07861aea05ec1b7283d01ee08492fa802338e405e80c5018e0044038807b1e223c5478b81731e324d9c1a091cc82e702f406280710257549478840118172005400882cd252502e604d8f2480f702f4062801500e23c44464954703e60d0478c807f257e1edc1f587ff03ca17c403d40119c723c5400884e3002a039c05c8f11025605cc1a8938309c600542f641739c7200441718f24825738e4271801500221ddc2f68015270502e600880152a8e3c649c1807b8eee138c2f6401185ae0b6478895471e310026704803300f63c7405c8f0d025204ac00484e309ea13cc27684e71e4e3c8c78f8f210b46132c345870f0ee217ec3ae400980123c440088f2300f63c7400a81bb01f603e40b98f211e2a03942fd8a4d059a0b1c2f38f271e2619448b6952705d106ee0dd8f0b0366002478882471e3201ec78e907900123c4405c8f0d06c23e4c435424780f63c740dd8f0b00123c441a182471e4e09f483c8361001247847884247848e0024788807b1e3a0d8432891e100f63c740048f110ca21aa40088f2301723c34019802500560054046808f12a23c4c78f85030b46132c07396c70d2219ba123c0091e22004479180b91e1a01ec78e8033002a0394123808d011e3c4c78f82d30b46132c79385ef0d2219443378950848f002478881bb1e16019c1b087cd1016091c79382d3237e3c4a123c07b1e3a0d843288246801300447918009059e3c4c16b8f27011a0d841648f1501f206ec785806705aa3c640df87d310de0ba445387f901ca00541f681bf27f2179a174c0b91e1a01ec78e858b0b4623a478f400985d20044791817301723c34095812903763c2c1b0810d006238240048e39036611a479392d104fa095c1a091de88d301eca318f1c801301ec78e81bb1e160ba40088f2302e60d84086803108d206cc004446980223c8c05c8f0d0066023c78f83f18a06168c261400980ce477c3e9924f0682217c00482570c86231a174c0111e4605cc05c8f0d00f63c740dd8f0b00ce0d84012802b002a3c8427e80e7036617ec2f385a31e3e023c45387b12e7a3c920b9c0250056005407480fb01ce13f4790401182e63c4400880f929e9004605c8f0d00220e5c789808d0d1900460b98f1100f63c74012802b002a174c00880e901f603e47908f1525f60b24793866305d1004678c83f100f63c7408681bb1e16174c90987e510be1f7c0b98f11038215a405c8f0d0252019c1b0803124064a440088f1308d20b3c321827d04ae3c9c1b687370ebe29821f8c5d300f63c7408681bb1e16484c3f2885f02e63c440e0856906c2097c1f88f1508c603e400892028ba705cc78881bb1e16070403d8f1d0ad20d841a0953d1e2a3c5c07c826304b60fc471c8f0f007e01e43dd882124d6217c321908687e3098c79284871c7105ce1f88f1500f63c742e98f270ca206ec78583611e2e05cc079865682e7) (q (ReplayFast.packedGroup 6 0x34406680cb052238e400482570c8600dcb9984151e3e3c749038f2482b706ec7858f19037e0a4471c8065002203a400691ba801f0a4471c804102b5003678c81bb1e16000c007800d1e1e056c3d891d5096e3a94788415b802203a414880771c71003678c82911c72022c786808f1e3e003400181bb1e1606fc00880e900120fb491d925303121ec43db9533107e1f6c3ff8f23119607942e183c6802f06ec7858f19037e004407480cd052238e40048341002e3c440ad808d011e00347898f1f03fa05a478d95351e1e05660ac91cb24a505a60ad800d00060d040dd8f0b037e004407482911c7205a478a81091e42122ca16807882d3056c006834103763c2c0df851b02b1056e1a081bb1e1606fc00880e9052238e403288a70f6205a40ad91a31e3505a600880e9052238e40328f2102124db478a415b83763c2c0df82911c72004407480cd019600247048f17069a0d640ad8f0f007e55dc935415b83ea47da00bc1bb1e163c640df801101d20a44a928e388023056c78e80170022141c0de8f228023056c78e801703763c2c0df8f19002200540dc8f0d012601cc0e08f2326120d4a05cc41508e1005e0b48f210022056c78e8073002e02e478882b5052238e407c8009002a094c78981731e36010424591a324d61ec4047800f23aa3c7c120850106824ffc13e8f1882e7094c78980950022056c78e8073002e02e478882b5052238e407c8065002a10540b987cd011e3c7c28080e705a63c9c16786431d6611ec8a342cf81723c448a7895082e7056c78e817308e205cc008815b1e3a005c05c8f1101f214242808f271e3e023c23a8643059e3b1478c425382d23c84008815b1e3a005c05c8f11056a0a4471c80f900ca02340f78f93284e1f34321881b0f6a468c78d841502e64f5ca548f1f29823c9a0b9c2911c7205a479087b523463c6c0ad84971e3905a6008815b1e3a01cc00b80b91e220ad41488e3901f2019400a84fb02d23c9404d80e705a63c4c04681730f9a3e4c3da864326e217a478d417382d2056c78e807309f60054792809b01ce0b64129416982e6056c78e82e502d23c7c793815b1e3a13ec00a8073065e094c9ff8f130d0e02e47888011002e0ad43cf432f82d23c7c047815b1e3a13ec0088073002e02e478882b501f200541978f93059e37ea197c15b1e3a05cc172c64320dd0b3e008801701723c4415a80f9001200548f0834104fb0d0c8334253836a3c620b9c15b09363c720b4c15b1e3a19ec05c954f02b6451c78e401182b63c7403980152c4e3c9c0088f2309d213bc7908f1f0936479436693d68023589c79381bb1e16056c78e8291299a3c6c0b480111e4105a61488e39018a056c78e801701723c44272848b1e3e09f4be8415b801200540b480c502b505a605c8f1120f20a4471c8017056a03e43468f2482b7058c0ad8f21002e02e478882b5052238e407c8f0b02d2190c0b98f271e4a1a34279815c82e705a432182911c72005c05c8f111e16056c79082b501f20054a8384f50baa07cc7c985691e263c8c2fd84fd0bda4ffc3d64169802e02e478882b5052238e407c806502d23c9c32884f512a24b120b4cf0b02b63c8400b80b91e220a4471c8f250c92121c4a8935923da05760088f2282b7005c05c8f11056a0a4471c80f9090a139c83c87968173005c16e82911c7202e416b8f2702e63c840ad8e9f1e39056e0ad80b9002e05cc79082cf1e2603e41488e391e4a123c129824f1e1e4f5c0ae415b81720b5c793801702e63c8427582cf1e26023416a8f190562035c03880f9052238e4004801508f6094c78781f51f4e3c74792815b1e460ba4321825502d23c2c0df940e82b70a4471c80650012070c0ad88a7007221cc32b4253807e01e43dc882705c905ce05c82cf1e260b5c793801701f20a4471c8f251d4a3c3c8fe82e50d021a1c4118f1f0f6a5f949b88f1a82bb07d400b82911c7202e41678f1305ae3c9c15880e501ae01c40048f1f0d0e05cc9b88f1b00c200dc20a841b1e3a1a6c2438645049e352205cc071002a057479091e51e3e02e41298f1c817305747908071002a13ec05c425382ba3c84038801504a63c8c27e80b98172039a129c15d1e4201c47928017052238e400a809b01ce13fc79386450572481c0dec4671e2d0576038801705ba0a4471c80151e4a026c24780e704a60d8478e88291e4e0f14285850504ae3c8c78f834106a247742b4815d2712001442f87bb0379094e1488e391e4a005c07c8009002a11bc78e86610a0e14047938f231e3e0944125816904a60cba237c643052238e4247801710523c9c28585051e463c7c93791f310ee23b213dc68704f5119e422825383823c2a00bc0171e2906f62429028802f3c9444c80170136005432386491e4e3c7416692c2802f0a4471c81bd00de01c40398f0b01e63c4478e848704a6119c4f683431e323c5c1328f0f03d200fc03c87b110aa475400b82431e4e031c9b395831e45119e0de82911c7201cc78e848700e23c44079834108ce3c3c1328f1684a70a4471c81bd00e63c7424380711e2201bc0798a7f04a60d0439c836f04ca3c3c233c245007e4722129cf17037a094c03980710cd2037400a936707ea51fc1f44253852238e40388f1100de03cc78584931e3106f63318f2701360a4471c80150b8e094c78886690586) (ReplayFast.packedGroup 6 0x1a3669086a717fd1a1e71e84f50f4919f602380ed031a50040b7467b8bca19be0e787ac8cc70a14bf74657b01a4ae22eac4250991172e3c793da8b8f4e4c030932686c304fc1b04523844a56ca28dc6c30ef5142629e976489c71e0c177983089975dfc9f393ab28e2595225bd5c3230e56c2237c6c7260511a6309965c88cf36ac3528c1e87ef0edc0d343c986ee452a1e3c3b304464cd21e2c3a9055d0d86117800886a754741cd43518f0a58021a6c0330046051a1a5cdad0b863732167c1c92d110aee9dd92570d25094e15d8f9283eb0ecc18a8139279107b638b977c837b1c1438381bd03ea07b41a8873503761a9c6b341ed83ea1c143838735037606f41a681ed069630aa0fec32f232507b60fe830703ea1c1c1d582cf0a8e06f40c487192326237446d882d111e20d48bc834904a614cc2e493870ae246cc2b781550772104c1918325073a07b4024813702d61f542cb808f0f29094e0de87050e0e0b3c39a81bb03ea464c473884b11b620d488f88dd105a0eac12981fd060e16e438c86fb0c8629946e794e11a1a56c4ae193c322c65b2c07c86af02ae54221a6c34d03ea06f438287070e6a06ec64083518b9214cc1d586e323250d360fa87050e0e1cd40dd82cf037a0ba41a5822318550d2e8c9870707560cbe29996ac83eb1c14383873503760b3c0fe81bd0c8636a40fa8c7905d20cbc1118c20865f464c473884b11b6447c1d581430672294c528828f2cce1a041bf8d072a6256c4b6584f70b960ae407c945283eb1c1c1d581fd0e320c1c3a188dd105a0cbc1dc839b06963084af581f51b610d2e1428db50d3e356a197c1fd060e0b3c0de87192c1e1cc409785870e321c14c0284972326448c46d86a9106a46e433442e9876a4e6a172c4c10d250b3e39a87070e0a06ec16742e3a726592a167c2e3059e06f438382e923260eac17242e9837a464c46d9179223e0b8c0fe89410e3204ac17485330b92542c8d5856f0d520ee422b866904961c0c38383ab2cce0e749c9869302f208b4b99863a85d3237441696672726082411595c3190106ee1d581ba85cb3654b578dca85c70b3c6d882e31b6a04ac3508c2085c70b3c6d89393041207f4115961d18f10b3e38c91a70e6a1a9459f887f0e0e1c1416782e52bd2302439a87070e0a0b8a172cc2105c70edc0dd42cf969a06f48c987352d1e14b43838acd16b20edc3714291a3260efc13ec8e72246212c35495a107dd094e52282850d520e6c1dc9122848b0a14ba64241885254520fec7390e6a1cc438c87030e0a07f41208ccd133a110cc02863f025e050c10495cb1895090e250980484831ce43518cac83fb1ce466081bd0e0632e48c988dd10fe32b42968549085210cc31d8ccc837b1cd40fe8c8d076a06f46dc87190e0e1d0c46e887f2c8a04bc0a191a11b3507f639a873919a20c1c38c81bd0e86237441681f5ab920c8a0ddd3a303765b9a0dec7351bc21cd43518d7683775d14b0f41b9839e17b20b9c2850d3105a61aa83f70ed60fa20aec22f028a0cf20adc3ab12450566385870306d504ae113952a819b03e426540c7821e0d0cbc640c58686234c3f097fe81870ec4202401780a24cca00ac1c70345004607d932e801f016cb99400d81e65e82003c007001e3c440068f19056e53d2006c00f1e2254f400a8341001e3c441488e39000e031c00880e91e2a042c15c82b3001a3c9c7898f1d1e4a444c96786430cbe3c7c9b594bf1e6500560dd8f0b052238e4003801101d2005478a82b3056e00347898f191e3a3c94243807f072e1ec495d8f0c802b003c788800703763c2c00880151e26529ca4b4015802a3c640078f1103763c2c1488e39002203a41cb8f0d2c6a499200ac01102123c840078f1103763c2c1488e39000e031c06180e92c6a01dc3d8971b2a1d003e78b800705823c641618f27002203349438f21056a3c541488e3901d2003c78792530f7621ec792848f002a4d9c9ee4015800e3c941488e39002203a40078f0f24a61ec48ea82c11e32031c0698e0906820d541a5824526d2190c7cd400f800e0ad41328f14801b001c15b8f1905663c4c15c8f27056a3c447cc8522800f001c14880150022042c0068f1f001e585c78e400d83763c2c14884f109de003200ac12b000e03140dd8f0b002203a406882911c72005408483c91e423c9c27480171e463c4478b93672ad904ae00380c503763c2c00880e9052238e41a0812b239a3c42095c341018a06ec785801101d20a4471c8ea51e1e005c790810902b247a41719245104e004400b8f2102123c544758468802f003c78e82911c7213a42758f231e4e1984174400f83763c2c14884e709ea13cc790800d82ba3c9a004c3112f59001e8e7800d000e3c4476d800f1e2a06ec785801101d20a4471c8065237600e40028041007e477c78d8f0f06820022003c00d03763c2c76d81b3002e3c540dd8f0b002203a406982911c72019445387cd237653dc3d8880b000e01fc121847b08ba190c23b8f1c802f003476d800f83763c2c00881b302123c8407480d3052238e403288a723761ec4020807f1e361214b5b400d83763c2c00880e9052238e478c81bf025653d400880e9052238e40dd8f0b1e3206fc095801703763c2c78c81bf052238e4032801101d2003445387b1001e3c6c0ad8039007e3c3c004c1f50022))) (q (ReplayFast.packedGroup 6 0x1c4037802522da2504489871700c60ee41b48917077e257c1d386572645018e2a380250036018c0a4973480c7250449a911d11b6447c46e888f10fe23f4038806f00c606242db83b50b2228644af91ab2246104c2e785cd01e64b6c161917e8b2316dc2de91b312be17642c8893aa2db17c42a380dd0b0506feb2880dd123a45b40df832101bd06fe0988135026611ec2f88959126a14b40df841301e645da8bfd7a71ff145de03c87b71cef1ffc469c1b703c1104e039806f00da39dc2b48ed0837f4474473884b11b645e438f88fd0be201c4036856f0ae206fc1f781b301f207843fe87f90f6a1f7c03c88d31d5258749c38413284506fe47e85f100e201bc0368063077206fc8bb83691d525e9c48b85fb0776415407984e725b545de038806f07720d0c1b48916a2db0374ab28958a14715dc06f4a1badf6160a50cc71725711eae3a187ab234128462be80de81bb53948b280dd0afa286c4a040dd81ba036c8b283e9123a4594039807103e6276c50c83bf0f12428c3a5873130022842851c07100de428a8acc70d224244de14583a08357017c0d54f07850a4f041cf87010e160c5c0e787590ede4e524c7c3990e1d1e664c78f070f3243e24c7d137131e3bea8aad7e32f6e56da8a7c3df0a35003686190b509e642d485f9005001a3b62640c18d0316001a63ccc7718f23202877c7910dcd3ce67ba90ef09aa437235ec089011e3ce22cfc59f0a065cb2275c4eb05721af28a2c3a90735331e38f8cc6814b13942688513245a0292896d1170abd373e0458dce99ef14cc67b5109a212179a895c70f2243150c2a08036a21317bc3c2877aa1eb13ac28c50df82e614149ca4a4385ba290a863c5270dd5421e2ae814a8ed317f406980cf0ed217b283cd7051e113fb60d881b31fd90a0e31182830d293fc60d981b11fe141de03c8e41007a001a833c3a915390d4e1a983a2a05f06142a1812c8ba703f42e95029812a534a804c08b24cd3f7e07a91f126e13236075950698f332342e48c789f9f50646f04d378b8216fc69b4fa787a20e941cd4f9ba2324484ad84f99a18e538c82c4f95ac1a4f627c9d7092ed91a6e06c84bf0b5216ac98487090d3501de01e80f300ed3e4604682b30f993d4604680891ea13cce3c383d1018528f63c18a3c9e233c44b1f94709e530a147fd4f278e1a14f429f96a505d130ee383870b0ccd30466088d7d0d4e30ea608c6a51821310e62196a09e4b1c8c2e087649e471a8c6b64f1785ee0edc3a882271e2d3c860c8818b1e793c7e33b953f2be13c760958cfa9e3714142614f19844e0bdc78bc6410dda37ec1e24f1581220aa2788cf110c753c4e34e8aec9e234eac11986409e1f085c11280369c6b457c71a4b47967a04cc5724ab9968e2ae40998aee9e1b1a746c44cfd99fa1aac67f4f0b975a55ac6ac4d1d9a321a7468e4d13aaf2344a160c2c1057a4122625cc4b16d13bbe889825705ae3fea193d443064d3b8609294a09db714cc2e4856e998f1c8438d8cc69bbb22f46ee4ed3ac7a45da505c1b114153b2e0d894889d8b073c9444ec38e4a58ca4c7c483131d3aee046981480ff03d403f4eb389d6522a6e6c0311b993aae1d895749d4f254c9a24ea58c4e35ea6dccdb90f593a7e27694fe8f4b1bf43d247e18f221f8274cc4e71f9d146e3c1851a82bb0ecc0ae4e958c36606a738c1fb2fb9390601d90f49c7b062c96e4db18e7a36c2420c785108138e62d893a89c13129c5044e0381125f7a6fdc10326f137de03697889be70ed4b8a4de98756557a6e7c4f328410cd638e83349b9b007cb914db9a9aa5a726dac01f257936c638d8df69b530e94adf4d678f06595a69ec5e32c6134e620a841f0abd34c66988d3d0b8634e26add5212e5d35267388272859f168c1674d2180ba4642505c0ed14150fe602d8417089d0fce1f983f90eb10b4e169868f271d343634796069a0f11fc71e4cd18e0a4d2a3e8c1c30ebe1f42660c51d0d9611b4aea47a58e061c2c3d24cb9828204ec30f4c4bab822c4a618c6711a9124062d989009153170c45449238b62248a615c839068930863c88c1f86065be237fc5b30dfd2ffe3649464971b0f44ab14a6587621e4490c4a538bc24cea528c7312a56096ca614a4d876e4f524f8c7371fa20c5c1ef95a48b2314bca268591025e5a524f6c73d0b09269e38a85ca924700a49d448e985aa444c1cd417182e2490246cc08900ca03aca91430d836e0c32465c5830a421612464c7570e9e0e043a58707067108e611c82dd04d9231e11c9162918b017c2ae915f02990b5616a8256916714cc26784d90b1e45fc8b0489d89ce1452343c06b0d0d05660ac8666913316e4a6b485da5661a6242cc1cf0eee216442e850b02fa17ba42dc4e710b521ae0d981e090bb0eac0d448598b6616dc97948578e160c6c18c965e908b1e2453e48418e6a177436c8778907f4d442384829804200c40a44825afb20212411cab5168604cc5754821ae061d0a21dc63300fa53ec21d481d89f2130a40dc2c106b920662779408902b019415a91ba90170ea414298492a025742404d29b2e4e0e6a3f1c6a30d3e37ca3f0c3af2f451f5608e81868fa7015c5c647a5a6a211d23cfcb7d0d3e2ce23cbc74f28bd1dc62a1854122551dae35386a318591afe6b686a718611aee34c86af8a0a528a348c8bd1bd1) (q (ReplayFast.packedGroup 6 0x344c128927a9a3b49bc39c8251189a3472937c73d24de161a93dd19311b645e488f871b270a3b0c2e183b924f549fe5b98677164d49be937919311ce212c93f83b922460fbc35482dd2b5e126c374527f9b6a49fc941d7c7169949fe8c988db22f2447c38d873904a231346e382511d86170c93dc6a92b5e30ec22b982902a615d2937cb730e720944626924b8d3a2df26dac73904a2492a1e9c53b1b690c66018831906d60f4c1b7526b8d4a2b22933c1cf01cd0ff63a195cb2422237431986f707f9499688e88dd10fe18bc8b052638b921c7c88f91792a16191476d525f827a00da92bc785062e0f7cb0083730bbe52cc0b183a3006252e2929c31706e652cca5a45738e7214ac384870d2e020dcc22b81530ae5056639c82cb059a0562925c31712ce52cc1b9524987be195a1e9c3d302c549162529804a47704ec01b4db58e2a582c0fc4c3987960de461c40dfa29608a41e383a70e2e0c5c04d873904a20dbc6da80df0c3e4d44b8043278a5a04cc193854aa473170c3d7523587525e4a916c11d029146a618391a8a43304bcc02436186220d849e081791381484e36093c481870bfc0614d339a6217042e48d329e4f254c79351518b6a4542061c793018536a601f8e00950f0f4428d95ab150e0724ab18da8a41f0c5c0e681c9241b271c1b9486da8fe21b46dc40dd8d86146c91787070e0603741ce51279122449a201c403163d29163c18a44a4131b0c37245cf874e269a117c78302b508761d9855f0b9e14fc29e822f043a00da903c2b32091480e1888412a3fb092ca5d51f784e209b40828084a3eb4fbc0d345098e1214228d5c1c7034d28be5178aa6905320a419e4a8787a21e1c54395aaa25b51fc2ef91aa81670404059401b803644b2814c01b205144ae00d912aa243006c8904d2180363482793c01b1e4d3c3e00d8f0e9e23006c788469b80361a6a7c9c01b1f253e5600d8f949973006c65c51f180364a2a42ec01b10b9215e00d88568ee3006c3b8461f8036187a237c01b08dd479600d91e4801f006c00751ef803654d203dc01b00f53a3e00d8e8ea3db006cc2651e980365c828f3c01b3095478600d93aaa3bb006cc0951d7803660928eac01b2fe9473e00d97e0a39b006cb2751cb80365dda8e4c01b273d132e00d84ca9bd3006c6f451c380365b826f9c01b1be5374600d8dd0a37f006cb9951bb80365c7a8dcc01b261946ae00d96cea34f006c9d0519f80365c428c8c01b2c85461e00d96dca303006cb7f517f80365c228bbc01b2d6945ce00d96a4a2db006cb0651598036590289fc01b28e1445e00d9282a1cf006c9ff50a38036504a17ec01b05f93e3e00d93829e4b006c9844f0780364c2a6bac01b253d351600d91729a5f006c89f40e78036039a01bc01b006d34a600d9116948b1b0c1428a449a4f1b0c3c19395050a1c2c381932522a60b3c3bc4c8d8f061cdc1ef96010cae2a1eaa4877a948b01cc3bc4a2f82662b721b6d4b306d92706430939492b3256435189c092b325646914a198e2e467a345c6c30bb207cc345922f0e0a28e41cb97b8942b5fac7c74a13aad6317a508c6350c5e566a507c01b0f064cf49c195a693b704040d44073a64a01cc51c49c18d3a349a4daca3d129e1b924afc01b0d861e0c3728a3d28725514349930b0e06146a4acc69f1a85253e00d8737293e4c2c3bc494980625a1a4a0d0ed21ce1634816493b87523c1a49ac2851aea05ca497c0b528de016412349178b66006c1d3817d122e4e8c09f9158925334bc6948d44923b006c8909611006d245e1d394da8d1716bc2ec87090e06169434581f292270eac9e348ff863e0c440a3486180364aca1bfc6d3148907ce2ec93f681bf006cb6640dd859e1a4a039c6212ead01c600d950327460a048904027803604fcb89401b8036009c1c1892880db0b0c646402780360bfc03680df01ba1484013806d803601c4036837f04e5009e4898027003624741bc8916804f009c038806d11fd009e0398027150d01ce038806d04de089c51786a71369009e06e81f30c4e006c039806d004e12a443097ab2f6124a6bd2801a83e7006c1bf97a481bb247450a807100da09bc00d81f306f2276c1bf80dd13812476038806d04e5173e2e7833c920f050c174870d30091eae0a1980480df16bc9de40258b624f2a00dc06f0036009439e894f0e3a1d0c46e887f126a1eac2c1892f120e2524389974e920f57a449447ab8f5604bcb28890721451eae00d891d0f5624bc0a189068f5724d4012806f129e1c743d5491d804a594485189132aca24ba486c3b91e49241e00d83ab0622243419e4657875653b2031c11700c5118e27384628b23130c031c58b02dd00964ac96510b22018a00dc0250036195c0a49651120e25042be8959126a24bc88e88dd10fe4684a428009121b08ac11189490d4a2432483c0630be2037c47ec3810b05195e483891d2ca215dc0ed89408b9f1c342af41d38162068a037c1f300e601c40e985cf142a5bc43988a0f0cd6186c03745cf80c6074c4ac859187022842209c22305d1074ea6a807100e619a4354891d03a60ee4bcb895f1f36245a0e9c07100e619a4354912312bd06fe0d3942503450376104961c80df1a745094063aca2018c497857700c624bc06f806f01b7050cb9a406f9282074c48e406381ba25640df891d01b6) (ReplayFast.packedGroup 6 0x149c05782f71e2e555a126c9ed01be348c3c7830f0dca0934509c5b5112f142caa1424d8f1e16d413e976101364f9c01b86ed060248f40738b85049909f600f844904fa284a187c0df13da5d84691878f0136149c28f93e72e960c3c694917f006e2f3c6d88d51049a082431c907f101e039c0af925f02fe04b4ac4812f2ed61b9c3548d0d112e2eecae58c9697772eec33a95cb0f5e31f42e48c849777572c5dd507f81be27b4bb08bcf25ae19d41b9d665164509369f3976101365d2c01b917f1a5218f49c9870324be4834042824d20fe057c1e1424da4be04b41b9817f049a039a96bd6651b021a9c61f520d823604749064d51a7ce5d8404d974b006e45fc28f85270b6a18ec320801b0e06046c92f976e979f184cbb24bbb979e1a9c62c427daec21c4c04d863b0e121c0c13e434f869e4d221b7c15f06dd0cee19d8c44970b09940af925f2eb50cee19d8d5118de306c2968133170a1a845dd4d2381be026c69a93e70996007c28784431a52348c09d98049a4734d406f850f088644d4aae93270136132c00f93e71a52215c96b8d232966157c3ab8870a5af34d406f850f27621c0c22186410136132c8d6803310ae4b5c97d836f04d2099497952fb84b20974979c6e925bb52f425452d78a1e34d406f809b10ae110c9d887030c825dbc28e852524bd35466a888dd232631126a2cdfb1a894b4e67186a717e94b0e2509326a57b51dc39c8251092e530a163c28d058e5552931c09b1b3b44fc8f0863a9af31b14a514d5190fe154460d4d47a97a1b926a2d37902025d1a5e9cc630d4e2f4a632c32317ab31943538bd49a7746d42a442558e721b3412a86668677464c46e93cd18350c3e9f3809b06ee0c3c11591350c7a0cec30b8db52ef534d639e8586956b2ad40ed8b669a5b15543874d238236051c02e8a129a37596c0144c8f95020aaa62fcd4508090fd63c883b907ea346c8914a138136190431e844923c126d672786a124550d06ae58c7881bf0d0450989b501be57946bd4c3d8c4a5bca1f3c73707ce177c3be40df94261fb433b80df0cea26d49678dea983347c418c4c018b6a4efa509cc190682284c2da87150f1e037c2bb93a5258619d46004c198cee19c4509834101be15dc95e4b21987a1a9c6bf4a1396420d0450995e51d112e1e5d286a7170d2f0e60c86a71aa12c861a08a132bca3a02509c3410f1e2c845e186751a8e34b469a8a130b6e286433a8c5f223a236c9318d3b130e55925e1c0df164235046ce8dbb223a237443f96591af1284e5908bc30cea284c1e38c0198021a9c6914a138cea34b45098b9a9787037c5908bc31b3a55ac64783c725874b0c61b4b2181be19dc3388b20a57b1a8c6924341a57a0d044da8b6f257a1a7c59852cf8d3e35e2964c6a92f3d26d63c1809b0d8626d295ec3410cee1fb495e867101be4b16351869d1b014af639b878301361b0c28d928b0dc90d0695e834116c9477e9648c32910f13f437243c3a3e209ba1a0d2bd16e64b1495e888706820f0c5a74341910e4b1495e8341259e2d3a443d2bd242a2c3a2bac2f70acd14de34f8b6e8787170c38e8341223a4e1491c88db03ba0ee41e083c30d6219148bc92630cae221c2ba8a690a6e477a967c5c30e3a44749c2923911b607741e083c30d6219148bc88870aea076c29b898323bd4b263538d6e9abb1a9c6ae52c5a57a037c5b652c38d4e35e295ec67101be1a8c59952bb8d46361295cd1210b594ace3518d5ea55f16bc3ac52ad85fa1bb290ac3a5079648527e7c6751bdd372e7e78dcaa54f12842af529f841e393a94ec7090b494a5606780d30bd54a4e0679678a51b1b04372528b87ce0f9493f52898e2a14ec38752878e1232e412152858e2a34a48f4527f8a3a1494073527ba79e23ca929d2530dd13c2e7858c70a4df0a04153525f87b60f740735253b07a4b421b6c31706d941b678386e49b6b051492f4d1d8bda342e0e485aa938f0c5ca57836d86da271a648c6690cce141cbc14c618f1e18043724c5b8e3617048b445738e9e1b9a1fec0e70633149c376427d9a42157a06fcd1d0632324413e80df18b6447446d917918c2342c3c7825107fa1c6c62d8739189a1aa43669123077215cc18b9253305252cc76983a30eaa50a2648c27d1a3a0c64685878f04a249fc6da86a907fb32441fe4db59b6a2c6c33b8b4e9b6b1ebc2de919311b6447c1908739189a547c4f68db50cee248c58e4db592462d6a648c51f0dc90ff612887392f0909f613e8d1d0632342caf280df0e7209446268c9084fb09f468e83191a160ff42bb8b07154a55921fec27d1a3a0c64685926f162909f668e83191a16579412885210e7231341fe83b91b6a41b413e91929b6b0ee4290878f28f616f48d98ea516e50ff66da871b04a2347418c8d0b0e723134937857724f657fc5a78aad02660ff293dc7391a3a0c6468582511b6a49bc2bb8c4d2bfe46dc9328ab2a4df14843c7947b0b7a1ebc35495a89b6b347418c8d0b1b6a41b62bb8b570e3e2dcc5a4958d07f925ce23686688633094439c837905fe4f84836897300a60c64b6a82369a3b094439c809b0d9251fc3d683e707ca199c334861d0a0e11c4b4c80e698b7316c33b8c7a98c3318433b8c9481bf0ddc06f4d13ab2a2bb2685d26f0e7209446268d131a121a746854d139a3a49bc39c8251189a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa048fe407192b2026cb33933300e20ecc0ae821d8b72050c10e8445087a088c8c0415d81be599c0ae88bf00e10b9e23c968284f73c1c3bc424388861902038c9592cce057404d873d01be4ccc17b82432f56613c37686e9199e1e0c6628225042e09ec1c2964d04121aa4af28dd100e210f42f287430052332c63c90b9217a42ac3d784cd18e109ee694874f0496189438a831f2ded090e4ac966702ba149428e8243075e026c62f91cb2ac5090eb3382f702ba4ccc4ac80df0e7a026c13d83b72632331410b8d2904860e14253827322260b541558195073d09eeb3383a92cce037c4ac815d05ee14946479113264a129c139425d87da0b9a127c1c70edd081e278827a82bb599c17b82070dd21b2c376874f12b257944a7933302ba4c6412e9203049d097604d821719b23744694861f08d610f4254842704ba131c53f81ba849f037c4ac93332cce081cbd5815d129e331c98c82f70dd21aa439e984f235a1c5404d82a7303e0a0433086590cbe3744694870f087a0c14c0291c3025e00a42de87af2422344a0aec9592cce081cc2782f72666026c12782231cf20c440ae9475055e0a0401b8fa108d610f4254424facce0bdc10386e90d961aa4376874f12b2613cbd595e5129e4ccc06f873d013637e411282171a520e14125831f24a609cc041817f0772448cbe2424b828e00dc21e801a840f256428e85252cce026c10391b92ac5081eb3383a912b2149417b9333040e088c188815d055e104c0574207acce0ea44ac851d0a4a4ccc04d834126324a1c0ad824f0dba32f4140821704960c741034cbd81363744694846b087a109c4a28cbc8683037c04d89592666599c29282f707524c3c70c82250a3a323c8a9827f24fe073c1cb89df077234a44a78340a43b2abc2578ab68683579417b921d0ae60d0409792a6a43b1aa4891879e86830824be28cc7068246ca8a9c2251a520ea40bf8f0f0c3e11ac21e84272c6e602c0124e1985ee037c39e8df9870a38626e5d74f0b0536de6db8dca99b30edc0bc831f22a60a840d44ccf85ee04ac113955d1bf2331488997ab094609ba038c3b700e205f428592bf25360e7a665c8db223e487406f8cd9199e6044665867119914cce4ac9667265f57942874cc5b03e444c153424f85ee037c39e809b01ce1b34127827f198a30ecc0f846b22a605e478753258e7a037c1c25319876e02ac29148bf85ee0ecc45f8e789a8b04ac6a248bfa226088c45f531583064ae2988c1830b554c3e01082172f3105fe1d48033003e47348ac827f02fe039a62fc09b18be5e6a986d74527b14c2e3388b4ea5af0c7c1f1817f074530fe38e8c3e9b6759b41158df286970d2c2e08db2999f037c6674cd981be335c3388cd898bf1b6cb9380e118bd333e667867119994b3e0c29692a05f0c7c8174c5f8f22317a78bc445087a467a6f5c5db23e1350e12f86e89a830ed49a7833f027e467a662c09b0cd21ba4127927e9053516c6bd47d189ee1f42189c313105133066f9863d0e1659b252bc3b31cf2088c17b911314ae0aba61fc71f0e423312618c6a7163f1a7c61f49599bd627b439e8b1f0b723c5c1db92f312b12c7e6608f171a8a37ac6608b1f198230c46a14b1f9a8219c458f4f1786e637ae33a867713da330439e8f170b724b5c1db92f31bd619d433b873d0b720edc97992ce9e2f4b5c660930b1a8b0bdc78b955d044e3c6415787831a894c2e33a867716d94b5e660867525ad4c0e1db93029a831a746a04c8f991e0a9a984c13328894c0e15780ab2ebd4bee8dc8404a5e754444ce4ca5994a1a845f1523d994a1a7c6504221844234a2660c9ed0e2a330469a91f98b6a45de3c793a49dd745dc1e24a57a95a09ba48dc91b14ae3bac2448ef6a1635c5c76a8487216145de1c294ad04e945be0818a80998327b46bd94772a5634d43c78cc11a461b349c7822b01365d84a3b844901be1cf43c7952b1a461b2ca6286cd0b6a1c549f3827d1a524b441c28c19019e05fcb6d83a30dc24afcaa14c198f1e026c60c4cc1a2de33046bd516f8f2235ec4f6947708925d84a95809b1b72037c6a883a5298a348c36586cd271e0e6c1fa83cf22ed41fe5f586a719593306a958209045633026a8ccb70d4e2fc26a5c71b0ec5348e37382590dca4cb43344cc1ac3a31ba4a7c09b1b71093688c88e710963e6c27b96cb036e47e206fc0df049a348c66084430e6e026c6dc878307ca253c42b86412ec252f4b41928b24fe5dbc0e6877c9983093439e8cc10b0d34b638986391a59348e1268cc10a1d34361db93a699a349fc37648bf917e09ba660c78507ce1cdc04d8c9787ca4cf460ccc1901cd3216a5e93310ef131f67fd92f70daa130a5e7d6f302912eee02c805d03592e1630994c3082a53e24a7c78301361b944a786e687cb0f94368979e86df1a9c6a5433b8b6e1e4c8b7430fa242169213ed3e7045a00da126cd23049a579406f8d230f1e0934290923d2b524b1c04d885704fa0c3c1159393266a49043ab850b0c090c3e06f8d23049a4b1c18085212b52026c265803310ae1e3c91e827d297a0dbc21485770e260cec9c9846f04ca09640af8cd106d2071c0e7830f02590ceeba7833a86df5a04320430fa8f6052a13ec30109961ce4a958cc104a209941b780e6849b348c3c7824d2bee037c4f68d230b6a09f4126873d133a) (q (ReplayFast.packedGroup 6 0x9c219fc22b18210cde21684311af90b9e21784311aad052605a8c4280bf5b5402f833f066e452c11490a301c60c449ef914b04525cd4916915d1a620524115878f0a424a3495082e6a17716bc5414337867e0cdc111822b04520c44b9a812f245a0e7485cc3b921723a1e3528e86a17342e456b48bb917616b285ccac7159a4f9456450b7907a3a126e4cdc918810cde19f83370e0e465c2c1433f80be15dc19f48c98e122814694433fa2965b541158223034b3a046a0405f9192017c19f8105020e0692851c3112e6a48b49ec4ac39aca32a41df8ce480bf232485b878b21460c44b9a914b04564f7c38b85791a62017c23a87590c021e6456150b78b0a269c464c8c90b010a465878b7116e60a4457e48c98b0e4f542ad88c8a1631a8c5974f97830e4f6255acab516213cd65bd869f166d378e9188dd89bbb020c1394ddbae52169a6e4c6a71b0537161a58ddb0b7e371245ec34b1bc51a4645e86911bba16fc6e4433fa82a0214028833e9e07403c23e90169db310bc2188c0294333b543cc496792ce066450c4ed58aba5e1a722c58d1e05390e4cd8e5509023cd47cb80069a6f390c7228fcc988f34dc7544c299852311a19cd19f06713ae62f2968f2185373e6e786470c9242da6e7d0510c8a416a4dfc9bf1d5e191475c4d3f856a373a69bd051090a4152228c6950d2e025c430405f80be11424dfc647137d34ce240906a86874284801834320ad34c60198023029121c6188800910e2017c9164ac395861a9c58b491b9a6634c469b8d3e83cb03cc0f2479992361e62767ced51db2123c2448ece9db33b6424590aca15742c476c90bf090a42d219ccdb5067142a697c941709c13b5685f8ed5091a42a2851c7312cd542268f886eca0f716cc9d34f278a7637cc20b85aa93c71cdc4f14f0785ae1dea156c09501220ab41554eeb95160bf4c1180e689e3184c2784a579bd2295c01b43bda6325d7a1a3c5332c59055e1de8157068d341629a80cc920f34144834ee18fa60aba70cc03505ee3c3c1d4926e99c71a8c6714df38a765bbc4ef4dcd8d3e32b2660caa5160d2e4e0a0813b23c1295e0bc91ab1f2907d60fa8a5683db1e0c0f6423589023b6205ac0b50e7a08d42c24a5ba8d233024f6c7830dd50b2616482568acb1a7c59542358e7a02d42c195e52ccd0886b368df283a7059c9f792b1019e074a10ec6a5158107d66a2946903ea3c4205ac0b51b9a110caae9666816b02d45808b93016b373452d80b508860884aae823518dd02d66bd8edb14b616e46e680b5187e1cf41db89ed1d4e08741c28ee11c3201c439f869d11b62db430695e72c5a125c8028565216938662dc80710e7e1a74af38b6d0c1a3862770c69d2c751eae79387aa9db72dbc645c6a3166908761db821c94b7373452d84432aba322c76d86a115813b6e2bb8443226a1904104961d2c2a2a8252dcc8b14b64e32645cc4b0aee373252dca5b1916373252dc69d14b5322e2bb8d4094b73734af28c4a8c7f16e431f8a5b1916185c0a0923a844308ac1104e798e2a1cf4ba785869bf31e0c9a94dcd9b9a598c6fc86a1158537e673c8dcd1bf202d403896630d3e1cf41c2976108ea2ccc85a845d165539e66e68d7a9c33237441688db233258b26fcc5cf1a69373639e8c790b0d36ae34f8b329a832accae68b0e9a47037ca41417f805605fa0acc2c902b1344e1ee920e86c34f441b04917a8ce245a67bc78f218d03f607e90f490b71c9476d41e381f6078a414c0f310b5088641489530441244e2d98912926b0ea449a497992f236e240dc0331b990f9e3c283e68d7b022c35e435f86be3b8229ac1190a691aee35d8694902b00fc40d40c780d2031a21dc03f087503d607a881499b302448f64ccf81f24a62008c1b70021245648a91e685870b0ca8341e3836e078a665d63d29e1303ec2391d495a758f48e64685a376350205ac0b505021cf41c28685235a2b4c5808b938d3e1a746574ad3a35a599c14095e71fea58740978209076e3a9c17b931904ea057492249eda56247d2342c0b50e2a1cf42c387492ccd02d6140873d070a01c405a814b0d0a3f0c2c1922b2bca1a847274685816a27b2330d4870d3a48aa05ac0b50aee46b4af740b58e7a161c14086610e7a0e1403880b515a61e3ca9594770882348c68d86cd21764e3c342907a95a702d4330938c816b0a04330873d070a01c45768745181e2374a95974b105a082405a8ad32b863d8c5c9809f1965198639e8587051e1c54140873d070a01c417b878f0dda1b9c8448a7b0bf6149c775829f21865054b6d907b01f206dc76c8661011a0acc032920b216931e638a91f892b30ea4667482992a6464230fc42d2cb249c46d5428190521cf4140895913da0a0641482f71052088c38b8311001205149e883b328ea187c0ae870f0e6a332c0a18c79050236d421e846b055e3e843e984a8999720a417b8cca999f2afcae74ccba7a220a41118009028a05740a1831107660abca5687d324a609ba662d0ed21fa12047844cbda1a23b9c24090ca98f3567418883c707660e6c9a696e5015d317e02f845292b357942c1494f87c60f84851490799ee33d2278c735225508d67fa961d025e0824c0287090c7d08860a18907300a08d411042a5854a4faa0aec15d1a5111a61168468873f110caae434196e62bf41df8b0e82bb) (ReplayFast.packedGroup 6 0xe0419f413f84560f241c083b5067a0c542c18381027e161a1e4c22b076a0ddc0408717152508ae1158377117d0b5612b82d51e0d0f1e40e86e487671a7c5bd43398e0628e2189c99b090e3952115c381001230441c0800904564e4c6c341ed83da068415742818d8627b2111c4450049009e34a86970c42130a004d6d5004e0f1c05a822305020c4400493c1032a198a140c0272daa0f1c05a80810766088c14086c30f060bdc77086ea8513611402b86628503009c10cc2230011009e013822b07920862114c4a124810866013822b2daa04e69c980b4804f04e401382810d8226c46dc805f034b1ce41288c4c827b0c0418940279af6069411482190512009c09c873d067211449f688c927a20e9cb9a8db5134e04f42358b990b0e08646da86210e2e42fc25e82730c42127c25384270d1e1ba225ec2670ab64c8499484a92fa21a4a228c73d0b0a04e40d297350e7a1c5c2288c5f1b9634c2228c58311961e3c9aa95a92d0634c4a5e4339834a08a410c8289004e037c09c845111924f441d39735134e0ce409e8eb908d716c4172891d09824c4436285ec88a3069412c873d0b0a4b1c2c1441b88de1a52209c2590dcd0bae7428b2085d300dc260885c85cb114404a886105ca00da144c027027235c2013d6d50e2e020405a86c30f061b941d38a7b004d069609c914a8287512c14441398272173cb6a8377004e02d209fc9530f56050c1da843d1e2e45cc19e4139adaa0ddc05a8081004e4f44345912d027200240978c3f08261d0a013c3a701021c5c3c18759004e5cd42ad8081074e03741f193d107c21b0c3c186e524fe1602013c0810272009c004413984ca28f2013c081034a4f441d380dd07c61b0c09c813f10c21144349828b004e12f48f88a3c834b5b540d2414585d20512148c6a30d4a30220fac2dd0291057635286a3181902060ae808105d607d41484313ae1a33da148c0812daa0bac05a805f07020a44174cb9d2bd90a4605a8145973a37c2040c31127a202046d9966701025b5402f83a706224f441c08717122e5bec0a2815b0b720ba40a187ab043208a452b841b24da105c38c86930d521b74608874311b6447c14886a51d0a1a8c6049811180d051602f83810e2e02041d38a1a81030574b6a814506263b9c040431386220e9c40480e501c64174282850b219600c47cb831281033a0404043c38d4a2b12040d6d5074e02044d38d408103020400483c300be099496388fc81030f0c0a2815d00be34c404092c70a4209ac62f92dc85771dac6b4408180be0e0460896d500be0ccc1e1814502ba0c441d393d12c9a04bc363839b0d1e0a2c88986a905760b741378081010648b4237839d2e8a4c541dc91231d0a3762233c26513b1100e269856a8787017c1c08584828b0e9c0a283c3045619049c98243062621c21e1c1452daa56a40d242bbac9a35043a188e71096052674286a30d4a0874b658be4828b057418883a727a2017cb6a82bb028a08ac9c993e70785051602f83812daa05140a443c391d2417450683c2828b017c15d83a70e2e051463093bc857709a4a948a0900110516b6a805f074e0c4486a93d1070205141998219045209942b986e90806162400d912f0575100e11493d1205e45cc43082e4828b05741d393d1001211aca3a814508a22184889828b0d2609bc6da841d097a0c042948a190805104e46e887f08ce10ba144c8612511057602f831107021c5c0ae8beb0e92104c2c1415d80be0e0418883a727a21c5c1448beb04460bdcaf28009055e015c32c858302ba4b4432fcfa104dd1966b4c92c085130c449e887170fa60a2411182f7078a0024a56805704de197c968865902ba2f3a144d6d5074e0c443e986cd07360a2405a805f07024e3ca958c428fa70e9c5f5822305ee002415787d30dd12fae02f83812daa0a2406d4a0d81c20a34863446b80be0e042c4428980be0e04773974d30061b04122828921b211ac5f58a0d18212fae02f98030d825d3414490d908d656a4188838105d2160a235c311074e4f44132825b0ae61ba4334927f08d62074ba28a8322e5283636090d900be5b54ad498032e9a0a2c1228ee727a2002487a8db508d61304334825f0dd21434be28cc7141a1d0c46d911f1d0e331c5fb953122d22faa5fbcdb724521a8c6044a0d97ee45a45064bf79b6e54b43528bf6a1eb1b0486c95a911fa017a86cc05f07020e9c38b86c130065af412f8573277a161a48bc311074e05f498689169bb337649138da292b31a8c59c42eb86225b5411182850ace0bac4ac50d5a7de4f640e5839ca1974e3c1cd4f979c723e5a864c1911c010e6e1cd83e9218f0e6c0e383a0a17f10f46da50bda7ae4b3434950b98a1617ba851d14726dd41760728967231d3b76a0b906f0dc932f676e8cbc80bf0e9c02f4ee99c725a3a18cd41504ce0c6276ecee91dba121c8644ee9891a11fc76f482580aa44c44124ee784564e4a06dc0b51b0d017e02f935501b537163518b709afb05f42d98541098216aa4b3c0e52b8d036e02f831127be5cd4097914b0456036c6be87892172259a6bec05f01b6160a6abd0d921a6121c7744c2b8c8e191482e4bc38e4e1d8c61588f4917b371445e49899312123ca798ef888cf51348d08466885f2f0c35186a518050cde77390d5090a4342173c2e7066e3682164c2750592))) (q (ReplayFast.packedGroup 6 0x3494af295a9158a1aa410784b683eb1b0cad44149866602d42ba86a3029207d49838db912e907d61998009016a1a94363879d1d0a3034183868b066a301c2998c04829302d43c780090eb64894473884b029207d4a2e4149a44a239c42588db106a447c38d875b043a052435286c70f3a54c48ff89a1133e303418395b12e4a381427b821104160cd40d98d0486670c3c19983cb171a0f6204fc09f095e3e021ecc3a507a203746bd42f185e201c21e5c3cb01be01c41ec92130cbd0f2e54983cb061e35fc1758a450fc50f2e1e58a9306660c3c5e68d6f07b20c3c3f08d690b825714710850d2bc12f365e6869f05fe0c3c549856716dd2f361878a930d4e2b3a549ca930ce21a8c038921316652a4e4ac86a50d3a1a8c54982ff17d52a4e17f922511b6447c1e5833305221a8c3c8871529c216c45498c0688031a9c5f643cb88020f2c1bc80df00120c3c9f08bcc88030f2c1bc80df061e3044004814b08013046004885d8d462b7a1e5c009061e0f2c42e8071278a1b0432f8e81290e3fd4ab28cba90bb0f2c17f8009061e3044a438ff510ba32ea608c30f179a1a743518beb8ace2cd21e5c009061e2ba434e879d148a2bb21bac4312a2d0ccea77833306f2037c1ba830f02960f2c200d4871f850f2e199837507960de406f8401029640d494f8fc288030ccc1e583750f390f2e1bc8793079610025e6ce7510ba10ba3cec6a50d462f42199c793061e0bfc5f582ff06661e7451683af2f565e6c293851f0d9a039c1e78bcc8f3b0ccc3ce86c1061e35ea5e6c79308091e7617f87930dcd0cce18783d90f3a2e3460886a92c9a0ebc39f83330772558a199c8dd105a20f45b983330d3a269c1428cdd179a5ebc6d34c11875e28b417f956719ee147c3c992fa97f753bc2c24beb80e228f496386e70d521b045f58bf78fda19dc7e74beba2460ee4a684bcf8f0a5de25dbc02d1c31296e2d88df2846308c452d453580ce14d20fcc00903f11f4616287d08d0f11fc34340c78092031a408c0fb10212ec606a9314975f0c7c906491d8c7e2472454c72511511a6e069869a8877123421d467d836219f25ccc10119b1197e3ce911305fe197ca9b43d9861e3a2a199c0091d190c0e2d8871529c10bc63c3895f147a1b0c17883030dca47941ec877b245e1c1c6ba915a85130a14c2287ab0512007c011802517261c2c19993c0972705cc86f84c297131c548a84b21ae8a17b2549d8112bfa316a52bc3b90d5248d2522c2fb0acd25d63528c1292bb1484946479b97b61a9c6354653820e5c2a31fc093012e16a215dc2bb0d4a5aea1eac3b720f50ef6a25853b23d10c3ea95813883db46fc187413983da0ef409c83b707aa110c753863e87ab0f542874139877a090c32081390ca61cdc1de8447085207b42e793930c7a5d4c384870b12ea1c4c40d85b32ee20f22329c3d5077a111c21481ed0b9e18f49c997530e161c0c4ba8713103616cc3cd83c8877b194c0f6878312ba4d4c1de4a1b870240a24aec95d2ccd25d693b874492bb194c09c88978e6e453a329c1ed0e7a26721eac1ed07aa04e41f285b70f0a34341f3873713464cf43c291a71f1e4222271c3b905ba47ea052c0f101490f569c981ed0b6e1cf44ce85210f1e1b9444b924086db1aa44ba41ed86da07b41ea865314321a84271465383da0db41ea86a709c735145fd8a1b09c50db632981ed02720f9c1f287830e6e03bc1ef92572c020db47c7825f0dd907b609c86530e6e25743899847048e1854224844122fe1c3c9448d29051607b250dc1db186928666b98cef03b62ea2329c95d04861cf42c38653272625742da871322ee3112329d3931a8a4e4c2e78db112ba090c4d1863d0c821cfc46d917911c622b422491e10ca628262d88a0c8ca70dcc50c865314112866618869f0d4e309cb7e8c2e941b061479346538d4230143298c0c941336046b596fd1ac127b630a86991af23fea4aec95d272635124d8c55124e22d1c5574973803a47c24aed3930012173c60d8c6f10e2138c350951892a71c245c9980487ab0bfc09c89532ade0f541ff495386f204e24a4c1cd13bd24a6223843f1bd1245e0048c6e91fb0a2c6e848bf89fe4a6a438c13310bb511cacf873e89c757d45c444a38d863fea09cc13910ba190431e97532ade0bfc27191af0c2e38fc02a84a30899217609c86412a5655bc3c882ff09c6090c9f3825700bd209628593ba8d770a1435d47d38eae0aba3d5d84500b6198a3bac5552ded1dae40482fd0dd11b662a48c1a8daf1e4c95746c78d461a945f2465997da1a9c65745cfa72601c22b9c5af0b4d12f636095a885cf0b9c611446b8382356a228c0a9035107fe4a481fe8793478489543a78e9e5e521c0c0cf2c710dde36c8972867f1dd43bb8a0e86730a1419c8a4486672afc0c3432b8dae1b5407342a580b20a9218ac315175e14cc5d843158a5e14b45db42e78d4a3572110c1090a5102069938070801300241d3831101020ddc39c82512c46466c08d935c810302049e88db9001104fe0af8de52edd017e412826e801304fc004805f2d0a0026004813f044108ae065808480bf586402f422186224f7c19f914a84330b9c49441ed98fa105c97b413f845604fc19983b506ee020410c82f703d908661c0800918220e04004822b12ba04fc1958333044104fe10c813f0012) (q (ReplayFast.packedGroup 6 0x69473c80090c3628146dc86c130065d3425e828b050a257439e861b0b7205a433289450e0a06f422281bb11fa074c1c285e5087a401485a90c3003631dc2b4812f1fea1a8c6544169883a17fc11188fc80b334146db8dc080a705a413d805300c2008c69581f700b21e3c29082c7251a154202cc16904f6017402c889902d209ec02e8059122634acb3394cb0046014c03080950b061e241e398030aa249fc0ba81a28aa3351c25443638f060f1c4af42d180120e120b4cd2b2cce4c9c2508d2b2cce4c9c0fb80951252599c6958a93012a07dc993913f085218544a9871307720b441cb83891a721aa40b4874f0dda0b7415281a3025e5bcc38c879706c61d8c47988fb10fe212c2a883ef25a50d8e59c86a715ad05a6993913f00c21854389875929c2069c99496f302d2033cb5941698ede11bc0b483631bb934e637286e90e9e0a940d4406da09a3b3484e8f5f00da4292695cd2b0b6e1e3c1d593a7177609ea698d5d9243d34aeb338d2b075634c44ce92f30c2a257c2dc93d29a6334ac69885b90b110a4614891de9a6309ec1d58bba878f1a3c1e34d2b8f121c44ba7815b0b0109ee0fb8009046d037636187832872257c51e8a93021213e406e8d2b14721c0c13d851a9a57445c2f183e3245d03764af8a9309f228f408480090d86207401380350046565c88b823707c605241d580dc9a4b4f0438581729a230164a12916f0f06533a686c8dd11b6223c88f83349a13139426688f0913b11f444e4bfd8fb621542b484f317fa3f2a03ec04100f934166db8de295f72dac57d83bf1619336624784831dbd32c61c09706995b52542614c9981a24c6a64bc2cb2305313672a8c4d090a266a23ac47708ea034c1244b57964e2de422e8b5699031b848ee431b863645d263ec649286d0b0e76b9057218a42cc07982c298db16d43024c6b8062007c11b4c61a0a213cc82b4c29852a30a262fd6190b0d316606f883c864f2aa45958b29064e2b7a4a9c44312a618ea626cc811e763e72622c7092ad234a2621c7330f161d2a61fc78f0e6e0f9c64b4c338f16584a618c51f3056039a617d27f17f1309e3558aec98231ce4a3b8251170926264c49718981b08dcbd893b897f311bc3724bed876e59825f5c5f52f925f121a6c34d1a71106e18b82f720ce4e449e0828501520f7420d86218c4205e44308f0f0156198a5c5d495099106ae2dc814103566012222c141088a6012111c14104452526a59894917152f6e39b851b25162a4a5e6c44b0f312f1693d8ec297330c5c9c84a138a5a1ca4a3046eb8f1e147c50986ea971716c45c54b8d862e0f7c9c84b8b8a76376a4e3c73707be271a5c3c50b0dd12e0607080e30db52afe04a8f1495271e0c9044a6581da4bfa507c5b302f624724aec95d00e2026c0fa8e812f36283c23783cf2ac5291631995b494330be48dc436d86da37a24aec1f505fe3ccc4ae4a0f850a0be24aec1f512ba5e6c3548a65077220f44ac495d83ea4f143548a65077242da486cf4b0ca23de2438d0d10ca2417a1ecc28507350db61458ad2866b60441b6947283eb00240fa421d86220a149e08b93157e00cc0c341f582920824351821d10ba07d4b0e83d8843b2174351895d10ba087439091a9029108760fa885d0d4605246568b8f0d3a32cc909820919621c7434e8cb32ad648045e08ca70d8e0c1446d87e1223e32ac19c9391121a32da0fac6a302920cd450786770ce201c410e887103e9283e19a885d0d4625760a4867100e20824b0e921319610cd6351895d10ba052410491ff016a1b1c19a824519610cd60a482091782237441683a90652269c19a495d92ba2174351814904121a748ff8cb292bb484c42e86a3029208248ff8149041232c43638bc11712237419a866c90e31e3ca2e895d30061b0412c96bc89c7157c02e92d9028d0cce97097b082930c3c0a48b31001221c4353869f02920ccc1878a19148a2a4caf9831701be0c3c507856709c64e42549cd1717f2349c68c4a45861e0ccc0a480df062e291491288e710962a4c3ce95f2952705241878b8703b630ca522cd091a2e2fe468893910b8655fa50cc69f1432052418791951b7a35ec5e291b70752269c6cf4a1990e205241878a451d1121c6004887106660c3c05a82891d1521c6353833310e215d405a487182920c3c5c3842f17b646dc611463581be21c20a4c1490d460ccc34e8635143105260a485b50e2a0c3c31a91771af518d60a486a30d4a0a24562414980121a8c0a48a931e261a74ab58d5482931a8c0a4830f0c6a3c2c18b83df2722283a549c69d1751291618b8663308a4f049c885671732007c0e38187301a437c2eb84bf2539283e44b82ea92eb1e3c39b83e70d8650e44ba46358d46052406f830f0e36489435288dd105a21fc18b8635141d1e769c891a50acd18d63ce8575085e153e09983290c6a153a3cec5750f39283e1998b9517024e442b3899f87720b743d4497587ca283c3bc465f906e20b431895c287b332b464c81db171d05260a486a30d4a0f6419980b50d4a15d414881db17010f6619980b50aea2fca1e5cc6903b62e2a19acb8f0266329a0a4c333016a052404d86710cee1a8c10e81f5097a36e469541f59b0a07d4692421d8cee19c405a878f0012087425e974d28ba337c6508c59050a0b74ab88ac4843b00246768c6d1962) (ReplayFast.packedGroup 6 0x3f682d80fd209604147548a9d1276415459a88ec81fb0224035893b20aa13a454e80e9057203f443988a7201207045bed01f083b52cc7fc400b820203fc1394003a0ae000c0059053083a31047a1810116f9310682b80030016414c20e8b451d5204145bed04b05720acc82d8dfd20912d1649d905509d22a740418b3590ee02963da8e4080ff063480f400b927641542748a9d001621dc43a87b510ce01fc8258101020a3d0c7208ea880ff2a7449d9055056e0acc826904900fe3d0c59a904f1c8202947544b359c1e1634589c397203d02960698415093211c203fca9d01fe01fc754400b953a24ec82a80e90a2613447a181011f62412a001c93b20aa415c274800b1e8603fc0418ea91276415454e80e900ca21dc43987b50022000c03c4083953a24ec82a80e90a31002e044893b20aa415c2748a9d01a22c4c426801100ca00040058ea9020a412c041905309a2029425a828f052e0a4c3409033271e4122041c0651d52020c8a34b13953a24ec82a80e901a621cc28984db16252c667d58a2f20a52a7649d905501a62a7482c848916274dec827480d83222034bc54a9d92764154828848320b128be0c4818d203e0474800493b820e042413948b38f661efcc0748a3836e06d482b8ec5209916460be82850b21228606f88ee8793087c11983c8913f1cc42c24525945e2c62230d0e7205244221eccd8308c2372411383d91b06372414485248b2324eca81457193da4c9a1eccd830a4a60d46f68d832a020f62292c69f1be913d61e882fb075e5eacbcd84ff23725c9c0818a9c85d3061417444d38b72254c979433b8e260cea230c6a31bd90f663538c4086c30f649c882d906c1117e07992da874f170c9288ec282a715ec5a283a70852054c8cb87030c7611820a9c38302a62c4a1d3c57b168a2d4c27a852516fa117c1c18b1282a7117c5be8525085215f45b48b530b861c942bd8b450a5a1e24269850d115217d459a83b9077e228c44f84331602222488f8b6f0ae23b0c31d81530d520e9c37345258af62d142be8b6916a61e242b644d388be2df42bd8b450afa2da45a987892bae170c39286a91d8623d444497bb08ae10a4b41864108c32dbc2198b3488bf134c367895708be11843c486ed05fa598a269c95723ad11864ab85252392475a22fc72f22ca15f42bd8b450f120f8c5b48b530f5a1df42de85e316be117c296850d0bea4ed459a88a109a64f3a22fcb5316ea1ca45b4852d08f607742c8916122f621f443f846108be2234450858f0bea22cc71d45918dda10a413286411db513d62be8b6922c221fc3c49165221a2df20c7c18f0222022c03584f5057203248ec859098ef103c26a88192d36028a607c4fd24cd2fe6384870b02592f162ae8dae95f70ad414b808900d6139c8f54ad795ae2bec781901a95f711fc241900c95af405c809848920152ab655686ec956321745744aad89421902502c00915d12486046931c92273fcc42c48bb8b16179240bc18d1ec51eae029863c8f2f166c2f24787a7762bb211cc20904711dbea1891268ec71cc43a54667aa021eac12346658e4e0d14b7a918a8c3b21fc416854e880b0e941e887870809186e1e8878705fe53422b9c227061d14f69dd86150f12575c99383fb0dce13e489791f127a6060c4ef42e387722e62161c3a523890a2e30d90a32b2108ae00e822a80db094404b828b058e565c17185ff09925d5c26193272726034c071850500c227b45fc86e9275e081414d82672836014c3c8825919960994bad90ab00da0b0cbe28afb0be64302171d59705160b8c37492df291a37f431d863d00c22b4a284c6a718e112f6119821f006d11160878816867b2af43538ade85c70cf4171859d058e09443ae9597012e2a0c13e433dab2e0a2c31e86410c3252349d7833d0892245219ec28b0c7a5234acb9393275e1864385864105c60b1c128875d088a5dec19e8028888b19042238914874f1c0c385975d2eb10b8e1d3863d074e565c04b84450ea21d5c17184bc874f565c38486152cb60e9c45d4445ab2e111431d44bd8b4e150c13e444580c24562171c28b0dca523431d85a30b3e166417193a705460b4c20b80970c76018421ed16d07450f1e5588aad15762f1455542c78516025c3c786ed0dca1414a46863b0c7a528c03082c70b5e168caa142c79bd615cc10d912085170a2c96182c685170b1c9c9821b058e1854993939309f2528c514828b13be06148f742c7ac0e5f94ade428b812e1854145825122061e3c4078f8e851713e499394a30bb61284b3a42518f06094491786c30a064c9c37286e72946178c6074251ab2e1314b2d85051085074e0e9863b0c2e1854b0384a883a74c9caf141718f1205c20dec06b011e13b43e6401b803601c41228e808037006c0b48739003605a438a825103a6199c14582c7037a60140a093f50e2a47a20dec1d3003605a4313853d078e06f494243c7803605a4284825103a65c042dc8715078e4ca421e849f04dd10f631382171af50b1e1458555058d0f1e31383b71af50b1e3138715003605a40e982512e0206f420a91e88517006c00486270515074e004801b0c4e074c145c921151635ea0e9c7090b7232e42af861d003605a43138db903a6113cc0c84972b5e1aa434e86a31ae6358491c8d8883a7189c0ded3191af505a64ae80b48037)))) (q (q (ReplayFast.packedGroup 6 0x139c07d847b024e00cc01580310022413c80f8fab0222062c0d890570be6020c7a1807d209a5edc1b2800100223e84c02976307ee1d3c2db874b0b0501f604583b906e2474c82590491bd26102022c0010022413c80f8fab0222062c0d8808b247e415c022847b094e127c82a905118c203ec2f9806b01063d0c0278163039641341b891d32096018ea0d9048808b48fc82b8fab00020044827804b203e062ca0a94ad010a3d0c0d1802301da31dc82990592066413c3198163228e038c82884c508fe091c5cd4011894a01548fb82672db5002e004814a800b00240a640018002002a001cfef24a900060319057127641542f984e9153a03a404480c90a2621d443988790f7e1ffc00181e301460004022803b002240cc754826720960b7c053400380fa3eac00180cf03120634002407d9276415403190570be613a454e80e900860644041904f00fa5a7c051407d800624ec82a80d309a2528c829400380fa028480f8003031a3d0a001c063000602844ef901f00fa06240c58fab023e0c440a740a192764154031905709d2000c1ca904d0732070c82480a11e8603fc0808ea920963aec2f983ed0ffe0792050c00300fa06241cc9049011a0e5482682c100c6415c0e180a101fa3aa2050c93b20aa018c82b84e9153a00ec1ae408389b65a7c977407d80c6415c0db893b20aa17cc07481e100c6415c49d9055153a3a8c400406380062a7449d905501d20554050904f00c63aa403e80410f621ecc3db87e70f7e1ffc052901f01064bbc90281e11e8617c408083812096162c1f6816f209a045c09240838106002a052c0a1209e2a7449d80631d5201f43d8884d014a000c82a80cf0252061ca998518810702848278a9d1276018c754807d0f622134052800320aa033c0c68083203e414c0948187020b162c7074063814a000c07f8f4300c603f60c88fab00a223fa031c0a1209e24ec82a80ff1e86136c082904b0006055454e92ef0f7a1f1c3f3887b1d66416c07e835f072a08547fc8063203d03f649d905501fe3d0c050904f25de1f0c3ff81052096000c0aa80e9251e4132052c0a1209e2a7449d90550312029480f80fd020a03fc8258f43008e136c97787c710f63acc82d8913209a0ffc1f682b713ea337c40384e7093e414207ec0a5203e0624050904f0006055454e893b20aa03a4754807d00824cac3d887b7240a3d0c3f387ff0202078482585f107da0e04826858b06be05bc08b8ff8814b0624050904f127641540528ea92656002a052c1890142413c54e893b20aa03a408280ff20963d0c26d92ef06d61f143e3882710f63acc82d891325564132050c00302aa2a7449d905501d20294754810501fe01548258f4301125334252905100d6139c0c7820302163eac0d1804306d602843de80fd114e413415c885920b5080e0528ea900aa03fc7a1818f094a2a74553418f800606240c68191203e3eac188855d2a9505560da81b3209a04961af8ff88107064404140a5824a3fe40d9807500ca000c49d905501d2533482884e7014a040482581550f6a3e448248203031e023c0459053203e04a4007418f800601d4a669051014a04048258065024a3fe40d9893b20aa139c07481550f6a3e44824818f072641320c7c075299a41440528101209624ec82a84e700ca333c3d8818e824b000c092923e8a33162c28c436b80061c2c383870d1c5a0a4c1b545199c1e414a1b5c98f2091063e7548155953a4952085c009023e2f12064c93b09ba4152041ca2f1f5500163ea901e8007000c49d905501d2020c828806b09ce042c7a18155000a413c26d80470192413482c889d10ee21d48f988670f7e101c1b58dcf0b160852064c1052096022454e893b20aa03a415b81b50f9100160aa81052096042c7a1808912764154041905109ce01ac00180e901a60154252800509a2414c20b97ed07e211342c5901f0aba06c47d58e3d031e476482d80c9166a481a002c155020a042c7a1808320a2000c49d800509d71e0c3764005927641542738a9d01d2033c94996c70be2162c28988750fd2219c3df836b1d3e38dc00290531f56168c5179243203e3fb40b741558006042c0419051014b3d0c754803b127641542738a9d01d202943e087fd10d221dc0aa904f09d6144c50584d10a2b407cbf9905289d724ec82a85f10702162c26e836b81d2033c71b80a31d3e2c620aac4e709b61452085ca9d01fe3aa492a893b20aa000c04190510202412c2738a9d01d2034c3d887b90f762194413887b0a3217c482c88eb209a06e43ad877720b6373c27540fd87720fb466783ff13e5020e041800b80163d0a041c003299a413c54e893b20aa03a426d80832096041475480fd24ba416c08597d11c26414a085d04f1276415426d905900062a7407480cf1c5a4d5c32e859f20a6139428985f125260e048b286d30eee162c2d0807106d6407c6b1948f196a19f40aa8ff881fb029443b4083800624ec04c8e2d01a60b74041849f0215020e97c883f0cba1ba2001c0031276415403fc5f320ad000e82b800320a2002c7a1808900d624ec82a8a9d102203f449d905509d22d14754810520960adc159904d2092020c43a88670f7e01fc829841109a22064589407f9276415407480d10d1e2cd4a979033271e0a3c1cb807f014d2cd626d8dfd082e413a052ca9d0149) (q (ReplayFast.packedGroup 6 0x1dc7d5411f800a3eac80f8111031606c408f8ea9007a03cc0cb87fd0ff61ed43f4807902de0634a364197823e3aa407980051f5600f480f81b1031613e400081e10be214a423d80790f6a065a08fd01f09f2001400084a70a52180408f8f43009e06fc0574197800a3eac3f592b4831f0b3416c904b02b241320c6c58b225d056607c928e824317c404484f300d600147d58001036e03b40c892db03c20ac43fe91e50fbe07147fc85692e5d047e0028fab0be25fc450540ff8ad21072052d67b0dd9015e02b8415014a015424c844c814b415402b8415092e451c82980a51d5203dc0028fab007a17c489d929710ed0296268844d00b63d0a050c0051f5607340e48ff9203e062c43540578be241540028fab209e015c0d780a11d52468c07b87b70ffe029427490570392407c0c581e0814b415475491a30f7621ec2f8848b11e23ec426d904b014a3d0a050c0e30002501202bd04f0be241540028fab000203ec0508ea90916468c04187b70f76414c3ff887b012e1404be880e701fe059c7fc886b0316407c02b818e81ff056413940a1800a127c8a380a11ff20264a59850700890286827905520a6133427280fb0be200147d581b30ad63d0c7d08189221e21aa04cc49f2601020e8d192611a11015e28397d11de6168c74a85ee8017071c82640058132002c002904f0aba1054bbd40058002028400280571d52047c7a1803b01d617c404190550c0217ec82b81b701fe414c277840f09aa048480f819703ca067c0c68868833f414c0028e2d096612d42c587d5038e41341f6904b0dc251ac1c89320832f1ff40c6c7b5263d04860c68c7681ff026400591468107002c04c80010142001402b8ea90106139407f411f80020014960411b891e416204cc0010142001402b8ea920a2002c04c9055188e139c041904f0aba020c82780f7000a02842f8800126f25dec7a184171c82414c3dd84d114bd02660058099209e001476a4099814217ec82b81b70002001402b8ea901e63184005905100d617c4240804100f21ec43db87b517fa1ffc7fc81e502364ac40b19341124a0f9c82687cd07822c9a005c0a10aee00140054083800a02842f881a1234649844784057af0215dc00540059c5a02840028f430002015c3a480b0800b02840c485f1000a413c0418ea90132407c049811d0242415408f847b188e10545d586851789047e0758e41023e1edc73b90568243026480f8197014238b453d409981063aa4002904f013202842db85f102d6282c0d487fd076a1ed4720847b1189020e002904f002f00040084005800a03c4075812120a900160c480a10be200040028ff9033e382400b978120aa414423d84e70105067e0c485f11d52067c4354005814206242f88001023648fc82b80051d5206dc0f0819f8ffa06563da924d20b10016bc08577000904867048ea882173904075923681434164050810b1e86074c0c48121209e070c23d819520a210347048ea91c8223543d8828f10aa4fc482d86e120960a5c149903300a641220cacf4301da011c0c4847b093a3aa472087b30f7e137c051410b83a60284090904f038638b49729807033e065414787592642407c0d890590dba412c045905b01f20ae47ef86870215078e27e809b00ce000407981b3249a1ec43f388a70562039c0e49317203d048605084a10385047e07d8e410f661edc3df87ff2816282c28a40058236014400241058a0e0b3c0e49053020a179a066c001019a0adc82d8f25209903269518ea8814341540e1847b019200040508ea9002e4144004814b2faa062408f812102363fe40f190570b0645940dd85e483c703ec2f98bfd0ff221aa050c0a103a5068600084db25823d0a050c0a1209e03240c4932b1e86067c0d093d50b0502860e981e301423fe20f1c1c3092e41442528ea901f611ec06488290ad2160c82b9165149217942c581b303124764bfb817d203d074e064800a838703242c0418f91da415a093d5d707f61e248b2850b0ec64902092cb370ce22cca07fd14720a5032607f855d209e032482a84d9165503fe064905501fe15ec0928b370e3e1d0c46e882d0af62cdc2ae904f025e4164004807101be2b7c9938af5148a2cc2092c55d09b2413a07fc55d209e032482a8547000203fc8288017228e3aa4829848b0082468c266840f024903fe2ae904f0ab6032482a847d01fd049621b87b281ff000458b858709b63d0c02b92c1149a02c2064c0010aba032407f92e70a525c1c27f90571c723824a36891b09c2161a08bd5db1695042e828849d1d5103fe2ae904f0192414c20785471c12155c2ad857b1d52416421d903301fe257c8298e2d00e22cdc5bd84d5095e3d0c6888b6081ff042c07f8e38819315748278547000238b404b84f90a5238242ad849b0af63aa40e9905920a2103421d9033022e2074b03900701920494a8986c3147a373c15180dd07b1049602e8557000238b44a48ff90ad2415c0dc83690e7634840bf81f8822f382475485470aba413c00084f90a52416424d9051081a10ec81981d30af6156c2ab811700e2051208bc425006a130408580091472564c606410b8bca5a3c82b40ff9a16440a07ec48d20b103265a8930b16a9029e2439058814b0a9413840a18012046c5e2407d81e2338405140458002011400f8085093e414403584a720aa) (ReplayFast.packedGroup 6 0x29e8a687b702dd028605091311d52416424380a68143028407b901f012604140e280cd0006414c00584ef036e00147d5800100ca00f407980790f621edc42a884d017a1ffc15881e101ce13fc27d905b20a210449c497e70b7e1ab425c4105801600147d58ff922623aa401e80f300f21ec45fe80a681ef002c0019053000a3eac2c68ecb019b44c475440a7a65a4142050c0051f5606240c88dfb1e8501fe02b8f4280fb06249bc405789aa29da008d8390f95003e4758ccf103d002e007905700164144008807f209d004682b8001001e002c8288011014e3aa2007d057001e00048c680051f56415c0508ea9007a03cc03c87b10fce1ed403e800b20a2005c7a1805b01ee3fe40d98057019903de82b807d002e3d0c02d8091001e2c6c00590510006414c2768411000a3eac0508ea9007a03cc03c87b110aa119439487b500d6023c0008e2d039a03340d88155036a407c826812327de3c941b2905b24da192c01b81e70f2a044c08a888b12a90336048800320a613b4035808f0002229c15880cd01ce412c285905b1242018a00bc005002e3eaa050c001002201f6000807d09fa003c050852880fb000c829800b20a21044007904f014201f443a905501f6384a050d04f001e000c829800b20a213b40028fab0be217ec82a80fb099a020c2898ea910ea1efc71b94ad1e8501f60028fab0096000c829800100fa5c1c82a407d90a213343b08438801f01f400780051f5601f4827804b08f6000c829800b20a2104427685f10bf615f482a80fb099a144c43b91f310a6416420384390c86049203ec47b0006414c0059051082213b403580051f56000425084a520aa3aa482c80fb007a01e404d80c90f621fac42a84651b9e3c9482681b525224124814805783920562007c00320a6002c82884ed00d6023c0028fab0002413c00784fd094e3aa482c80f326d6493404d8dcf0f62228c45382b101ce07240e6901f1ff2062c0f1400f8016413c001905320aa133407d847b20a24164254800f203e072444e887710ea47cc43384071c1e373c2c59672801f026c001905320aa133407d80051f56012c20884ed00d6023c0008111031601f47a180570ba64974007904b20b640cc1668f25288218cc826884f2956474c3ca86812092079c14e828c80af1334025841110ee214c3178438801f000c82985d304ce412a005c00320a600147d58001299a413c0059055001e127c7548083234617c43d887e7109a04140ac400f8002001400594cd0a0e11c420f800f2c56015a007c50708e2107c97c80030b0e003c8b28d1d0bc9003e3a787628017141c2fd849b0a51000e0028fab00063d0c0c8800b00f9000e007904f0016415407d80a10a02140c8289057021611f40db85f303c206247d080031d51028608d800b20aa00147d580f7014241442ff91472926162c24f901f1d963aa2050c11b1c5a02847548fa12ec60edc0bd85fd0bee1d620bdc0a11d525d8c1478fa10312013c005905509ce01ac08d80fb000a3eac167901f07ee022c08881b10b66179c26381cf209a474c824868f2836416c82582c50f9d02860059055001e413c08d80051f56468c3d887e7014217c41678159a56a407a050c00b20aa003c82791a30f6e1ffc273806b023603ec04b80051f56000405080e70562056480f85a307e217bc2638023084a0cac9ca80b082b3022c0d8818b08bd046e005905501f6003c8279057036e17cc08581e103123e84754848b2265042e007904f0ffa1ed48d18ea9021653ac828410b8ff203dc007904f0ffa1ed48d18ea923e6415c0028e9901fe2ff4022c0451ff103de007904f08f611f48a390508017585c005407f88fe4162009cfcb0ad21f9442f9304801f00147d5800f1e86004c00bc19100f9004e0ac800a801f105c0028fab0002016c0578189002e3aa401e801308f6128482a80f700f21ecc3eb800f08a6151c03f8136801f0004a15963f001e046c085801308f6128482a801702b2414475480f70192230c273905900b6000405785030a0a415c0bd905b1b9e19a45e4834b0d021ad208dc0012856016c05784172a021312085c05b000202bca158e2d0e91004e02d8001015e50ac20b844d26a6004c82a84f90c0614a2009c0012856016c0578417089a0fe43138547000a3eac00b8ea9007a06240ac9051051e025c24280f700f21ecc3eb8803026e043400984bd042640ca078c01f063e4f0405640a390ee22c433f407f821e04445be407d8216415407880051f56010c03e9051093e451c82984d109ca028c3de87c7109a21ec28b811b299a01fa08dc5f1093e451c8299055209e383c2c5811b20ae16fc595411ba5f2141c33d85e680fb41540028fab0086139c08d904f09b611f403e411b802e042e82a80051f56010c754811b09ba042a0acc497228d046e82a811b1d5104866e79058823f00147d5978b0fba1efc26b8e368017414427c80011c5a047c0058ea9094e4704294905702423d0c02780b10e923e82005c11f20a213e40028fab000201d4079816f0f621edc42a87ff001606240c88f43015e43fc6fd92f50046168ca3684c520ae2ff47fc81c527de479414283a91c2d002e000818d209e4164683905b0dc2228c0c7904b23ca056400541978be217ec0f081b720ad063627c8001082e12841f8852920ae17c4469416f800a))) (q (ReplayFast.packedGroup 6 0x232420c4111821e1e3c37398470dda149c2378615101e18ec96382c714525cc460781c71cdd043e30a9847021e0444ad4863b0a4201b435785af2a860c0479241118222043c30a87130c760b1c51485b507e504462e3810f228e1854c238713272618ec163959714520a9413389a707123fec4f6838b0dc214ec4ef92bf10b23e4c76a90ab1ce62a9a087d84727761b148f8980327761b1430a863b25aa4e4c03084290d320a6c029984704ce0a9412c8209040a1b8436186a905ba00242e8810f0afa15dc6ce814b0002044c55c8e4f14c61ebc8c985bd11ba42ec43f89b102220dba089c0071f8615847de8c7d1f7504463d795150b923052087c6c50c2a18ec96a90ab0d864e4c02982090c2a18ec313810f0e7a15e471a8525000e3f0c49c8560821f4e4c30a863b00c20814c2387130b0a5d844d385550aba473c8b68391025a057c3ba410b879e5342082c031259d03fe6e78f9881fb497cac440f783ee0302007c08f09da003a076c1db17e903363aa8701074103263aa870e818334c414640bd801200a205dc17d0b66546c481870114a625bc228894e815f4c9cb3340ad8912397a053c33719b243342438ee2814318540b9821f046661242608036813314bc6864083804e259c91a407f87be0c5c1a9407d8dda099c31d96830842154201ac7090c72157a011c035004608da03cc73128ee54ac3a58a5100c24b8a031c49714a1005e6cb8d99002e305c5c68b991b360ee462c86a91e5236543518d4e80af49fc956404f8b661642025d21512b901161df94d8802f1a9c6a740138bf20b5c20940118b6e0522005cfcd03223db2002c0d503922fe401b400391361ae2000c001001606dc0089055002e03ec2f98f430096413c9bc818903c21ff40018011002e3d0c025904f0002016c0588013082a113c09596de8007004c00880171e86414400194ad188d000e001905308221ed48f9801120aa03ec0028fab08c60114b8e8ea88097004c00880171e86002c82a85f30006414c041804e8027002c00890550be6000c829804b20a2004c8278083093e3aa2025c47b0096004c827404b8006414c208800b002241542f980fb09de133404185131d5221dc02291f308c5004e23d8011002e3d0c00590550be603ec0db8001094a03243fe807d03c1004600581b70006414c0028fab0142413c0258013002211ec253849b1d52414407980790f6a06f2008c0130142413c00581b70006414c0028fab00ae004403f8f4301da135471b84030f821ef43df85bf0fbe02f4031978b00ca41447fc8ea909f6071404c407f8142029c828807f228251b203fc013000a3eac050904f0096002c0db800320a601fc0de91f30f6a02ba008c0110026000c82980a1209e103c0028fab0096002c27781b7015a3d0c053905100fe06f403191f30f6a219c259842d015f01e49c480451d51029e0008e2d014d02b620784d51c6e5a6c25940a7a5d6008c97380af284a5bea031c0130006414c00584ef036e023c035807f0f95015e008800320a60284827840f001600147d5901f0b1a38f43f7886f103213542168f431d96013ea568ea8802300147d580a1209e012c005800320a6004480f811103161634027813680230284827800b036e000c82980051f5638b400885f108063d0c02b80f301f23aa4825806314f5015e0028fab0006414c00581b70142413c00885f108063d0c02b8ff9228218042f88013000a3eac050904f0096000c829800b09de06dc2de808f1d52019422f87cd03121ed4ad180790b4a51b42a092ea80af004430086030be2004c0028fab0142413c025800320a6002c27781b7011e0004716810f238e015c8f181891e8615a482892eb00464e94056407f81da03cc7a191411d510046b3a801080c70bdc0cd87a68023004c050904f0006414c00584ef036e023c031807f014e02ec0088ea900ca06543e64011802245047a140bb81f2075c0ec8cf92095029e03180a100fe2aaa008c0130142413c0019053001613bc0db808f000a3eac076819109aa2414008407fa09e000c82980051f5600040128187003e0434057807e80c70014053806322822262053c013000a3eac050904f0096000c829800b09de06dc0478ea901e6493a031c0a1209e000c82991411e861354594404f8fb238f2009c04f1d52004c2538001008a414412492ea808b002c2de800501fe15a4022404f817600147d580a1209e012c0019053001613bc031847b00f21ec424d804f20a1018e050904f01fa028405d80051f56413c025800b000201e43db87ff00c6414427d92eb083e14a40cb962b031200242924063800a3eac02580bb00f21ec4001905309de115c027d36b17fa3fe4027904b0dc20482009c0bb0142413c0098ea900c603f458d4063800a3eac050904f0096000c829800b09de11ec03c87b110aa4c1424d90508027004c7fc804f2096018c82482bf0dc2416a031c0131ff2013c82582b10142413c0019053000a3eac04a86e120b60b1482681cb119a41448a08f4309aa416471b93771a0d013e00082b705660ae4826904920b6025495b40138182000c82980a1209e103c0028fab0096002c0db808f021e5e2c3d080a71d52047c7a18013009e412c159904904da0a8469587a6809f013c133903303d6018a009c0051f56043c001905309de11ec24e801320a1) (q (ReplayFast.packedGroup 6 0x3b74032805b001615e48af80fd007218f4389846700ba30cc01c80eb02261d5caa194250a4e147c389809f00ba01543c78edd00ca15e420c805b0016457c07e87470e1e0c14004844d0816026c31e810f17921cf431385f102ca605cba78387071e0ea47f881d10d7a3cdc72780e704b60ac40928e4b024239f4757823b013a4b6a092d817041200f4079845f02720c9c2568aae81fb015401c80eb021e002c5e4805d013e1c4c2f88151215e3b440b2803d1ffe04548558a7b284a43247b040658016027c00488c480b7015402e878f013e3b7401c863d041203ac087800b17921c4c2bc8fd71cc23eec20c8009022a123c7ec874714f61c3ca1283052e9e0e3c4cd921d064d00e6005805d013e15e48af80391866059201cc065001601742bc87130e16027c381934900b61e3c8af86172ef6184c3d286390c321cf402a8113021e17c407e8039000e04940aa8e671ca615a40ac86490c8a39640a38e6a82b3370c6d684af1abd05563138a8e824b001c2f88e611fb63e347d184ef036e045446c8da9091e06241898fd9030e071c53d8fc707220af47d740398be21e3c087811300aa017430c8613001618e404f87a50e06185c2bc977b0e261c2c9a4803900b6019407e800922be04920a3c2d72c26095a09ed74f1045049608b8115024a04f422e8b7516ba12bc599413d9c9639f474e819103664bf4147829501823b02092c08f01e6121c09281471b5206240c88b4724563ddc258813c828f432479f413d8366121c03b8da923b61ec43db8189062606443ed87ff030e071c7b2844507760792092cf2b032201dc3da90150ffa234a08acb1d164612bc58b40fd822e41e450a80fd1f0e407408a904681fb06dc07e85691ef2410c08ac1911b5103f67968ff7032254ea032c05d013e1e3c381874b0012002c2bc87130e164d2402d803922be185cbbd86130f4a043c5e4873d00aa044c31385f1268e019408a8fe3220e43cc7c080fd2031019602d934702c652cc0b0816524d21af4adb8357170241944118fe11cc63f247f280650fa104569a381150272062409284871fae06447b941398272121c83b88850cfd04e67009010822b4d1c7808e631dea393473f80fd836e15a4406400b80ba044c08787130c7617542bc800901fa147c293811500165534adb974f02960f8c60c80e728923f8a005c05d1866557400541258296149400389391cc5002e02e878f013e51dc087863b0baa045438986410e061d2c00480fd04ca1b9c28f972724fa082430385790d5251e4091929b0e165d3c1d1814b02d6049c092800b085a0dca093cae1160e2d2425b8af6824b0c5455d8aa315422abc3b78ab6822b017431d870328f21e3c02e864128ee18ec381874b013e002407e82650dce147c2bc86071dba082402a810f2c26045435497270246049408b81272b860c1c396882b0f46241c29984b716c5049e58084af15f1049657684af1912315462e8c49077e32f2091cb0516722b7c25b8af4822b1e3c02e86410c761c0c3a58115005603f429382650dce044cadb83e323910456320863b0c2e043c13e892d127e12bc4ab40fd80ba027c3c7863b001215e408785d528ee3b74320805502261bb4a3d8799054a052c2928d37162d01760878f35061e089c02e8113021e03f41a880b481fb027c5fd405d81fa0174b26830f0412002408780710e7e2fbc46e882d2b8631ba02ec05d29de184c075947700ba027c3c7844d005e0bfc9e291b10d9a1b2c293810b01cd03f604f8c1100ba043c02a93c523620de409e8111170230c202ec09f133a1e3c187810f01ee002408980b5022a01740a5832d028e16d4015853f023a550c9f9813d0a3e03f208ac10f016a027c608809f133a043c038830f02260454aa1850d119600d43a2863b11c610a4431966506e62d4c2488b74822b1c4c3c787570b6a276413281151f85046e1838a1281d75cdc31e40b3885a554a051c8172049015604f81130f1e0c6431e86410c2e01548988c6d0899027e089878f0a4215f4a3d92c70aee56a423d810f0c4e00249f389ef2bca052c06080b3022a001c05180892c5e0994135825f070a185c309948d027252f404f84cb187e043408d80eb007641dc49c87b11fba3f8c7d492591f59046e7338e571852396a051cfc11f7e3f0c476807101450456004810f1369044e087878f27ce048cad492c72bca142c16680c102261b6ca3b8469087e046c06a81c9039e10f2089c123258e0b74ad482cd0a161e3cc1785770012043cb3789790bbe472460c857d01260074015802f0122053408a93310346096410482652892044c82c411b823603642f7412382461e3c2fd86e50a161bb40878579024e01e413292412ebe177c4b941238f1e17ec37683010dca043c09185df022a0a943c786ed0dca142c2ef91f105ee46c4087966f0e265d3c07780b5013d048e9f386ed05ee0304372850b217249040e481cf2a5651dc12c94cd14fe0e8a08fc5272391046eb6392791a5d027e04d89b913262a64519809f14e1045608791c9061e2952088c0d701b21b6a087c5c7021e1e3c3768601021e1e3c37398470dda149c30a863b258e5174389875902221a641028389071a0e4408a870f0236047cb0991130e8e5b6a090cef909de3bd208fc52708de28f439d81d122720d9c1ad827282371e3c0879280822b) (ReplayFast.packedGroup 6 0xb3464b423b953e2b040ed8acc81db2cfc0768b82845f1e0410ac2ed3061084e3c495f6840b4ecc05a4203949a00a42d9966e83f31e440af966683e71bc40d0c0df0e8105be06f8744824305bc34f869d024220b434080712cca0524598892d1552082410f8009013e4894ab591ff0646236c5948af5060a447c62293f316661aacac398110b7a248c596416f8d3e1a7434080710e7a1d6cb3383ab166224b44ce816f1e2206845949225063e5ea459641a187aa206c4d78f1082431c6c34080712ab1017e73d878b05ee1bb4300871122ed01160908b23008a2bcc44b81a0808b00240908b230fda4e4c104809f008a5874592404582422c8c3f6804506f64c9c30a8789101e484c17f8383236244c46a4404582422c8c3f68985164e1e244938b030012586404f8af3008a1aa429e40458e4e0c1c25b95b1008a082447a82dd0c8220e4463805e80c71c7c39f88e5114a50ec2e1830d0d661ac4b5485f480bb1e24a3b876300c601720c5c6c103150566c23815883db1c7c47b41e780622eda0f2c09511f9078e2ef833e83b31e3c18c41d78e2613c20e9c73724ad074650796be839718fc0f641c58e2a0ef20e1c3b71dd5055e3968156837f11546a241bd862e028440541b5801616220d0c7ed0342002c62f41a18fda06840da9393044e2f8c3538ca0836b3514652413f844e04fa0d0c99d247a4f9c2e3939308aa0fec9938d2b141e27b20cfc0df2449066e3c484551e32089c9a9813e832f0a6c37388bf0dd906560958a2d031f13d4ab1418d8ab2112a0c5c7310f123874651417b92a634ac251416f92a626720b1d3b3133905865ec86a718d1057e38986150f565f042b841598142199a0aad73f004905467f3848b1fa5051e23996df276d04fe3c48d4505ee2ab4981413d9c9211fc725411f8b5e500a087c5af0f0a34f4087977528a2047a092c90d1f15043e004868b0bb216bc0f98705306d010655c81f5290d00ee01d80411ee103f603e857b01fa01f42bd810f073e2dc2087c57b00fa60ea07ecad50d4a1a845b893b316f501f603e810f01be049407e93ad02b61e0c663874311b6447c09e867100362d445bc8aff13162c4209ecb4f15fa2c3c4c58b7281fb01f406f810f03ea028e57e809d8012027cb0e8209029101f604e80fd048646b49d9813d014608249d886190e061c2c384844300125574265809f04ee04bc01a813f0e9e1d5c03e80c11c2e49fa051c093012227444858265014504f60ad89af12a503f604e9215027a2d3c092809d0e8a15dc6a080fd16e64e141dc8657062e0eac1978b5a81fb15dc09e809d1a8225346fc8acf17b61a845b7409d827a04940a3809d016a4ecc58781db1565027609e80fd169e4ecc04e40fd8f22051c09e81250e3e1cfc46e882d01fa090c8d68443041201f4286916b0012027c19495c3025e009457c40fd95fa03f40a44147a75a04f409280b50e8a4ecc46d8b4f15fa2c3c88f898b045e2dca09ec125027a07d44ae874511b6447c3518b2b160a2bd44c58b391bf20f0a09ec13d0d3a322a09ec13d12b250e45ed413d8c4e04943518b2b270a0ee45cc8e8a82731a8c59641258aee04949d990b116c904962bb8b690d3e2cba08ac009013d043e221808081fb082400491ff013f2b7c04f80fd00aa261408a40fd95de0c3c113833c80ab01545788ab1001603f202acaf115be01542bd8aef10ba2ba400591ad08865f5c9938aeb0102043a08bc6c10515015602a8ae700162ac202acaf110ba2ba402a8c7f1339015656e885d15d2144402a8aef15c601741d388a915d61aa41dc86ab00da1e1a02acadd0e36459c550805503b6302c56d85c10fc22b9208acaed0d3e2b7a089c3d51a8903f65708ae70eb62b8cbeb852d0b0203f43c4811315d215342198ade82272b8c886887f22c210a4a3b8641264e2bac03e8aed0a1a1aac1d340fd95c62bbc42e8ae901fa2baca8a842901024c9c087cc271c4103f6577885d15d22b8c1209476813f1a8c574405d8c261cc431e94770f122e1412d876280ab1a9c55e400b8016027c96385212eea0174a95861328ee125c02a870504b219aa02ac00b0b5e015204fc00b0b5e016c02ac0550b4a175c2ed97710f1e47c49404079a26250543204055ab2e015202ec00b0b5e043c3c786050bae490202dc53b0831015600585af021e596cb039542807346e492f80b48017027c02e80790af21e3c02e80390c7a002c04f8013022e1c4c0878bc901d603f408a805b0e7a015408986270012231409c813d0cf222bc42a8125090e398c73388d71ca504f622e812482732c6c2438e631cb219240ac4117813e017401c863d0f1e01e408b8013ac26004a08bc09f00ba002c02a810f179204e403c811500b62c6c243811716a21924758413980b604e422e809f00ba01e43898009027904e604f871300125d3c29241259646048634f8b16822b016c01c80eb021e002c5e4805d013e044c38980790af203f404e8125022a0484883412588ba36ac5ba41218ad2406207ed15f02ca310c399834e813b15945a940658a4a208c22e8b3a80b7043c0058bc900b601743c7809f007203ac03c8edd21e601947ee81170af242d4004863d041210a4389874726920c14ba7882324560c9c30684af14262cf203cc78f00f1016e02e809f0f1e016c03cc57900f1016e02e809f0f1e))))) (q (q (q (ReplayFast.packedGroup 6 0x22543fb800b04ba1a740c985790012521a12eca8504631a8c5154083845e00544c08083131a1a74005898281070054117898104ba224c118808284bb047c00a897f0116023c2cb897c810700544b480c312d6047c47c95b1050a1aa40414231802a256c3c5811f12fe1c44045808f062e4e942da8971101625dc6ef8982845f005448481db043b030c48f41999fa2166cb00411f823e030c0cc89f702b206a635189fe823f047c0ed81a884071a8c4f441a9833200540ac81a8823f06644ad83a902b2047c51286a314e906a64c186a312e106660cc83a912b600540d4898d27aa16bc0d6c1db14f106a64ad869f0d3a066c51341998186280c34f89f6802b00540d48a97033226dca808a890d4628c20d4c0150d3e28c20ccc2bf002b030c9ce8015033106764cb86a713b9066648786a7125505d6107809e817f266435389f6816f2a343518a34802b2fb405b871102ea005439796472c9232b414280bf072a380a00ac17503322fb405b8711011202340ce81a9002a068c7018f57072a06b42638cad20ce1cccb6941ad816e022404684f91eaa17cc4a141a3872e068a0d4c0b717da05d40ce85ff0112066438880bf0baa132426384230a0a0b3cae981a303520e645c5873112a2444cb47821c835302240468f5b1eae1d7c7a740bf810e419c14292351c06141405f419d81160224046966f0eba0a147984175816e02240cc8bed076e023c0468f530d7a0e5c14281751ece5a2c0ce81ad059e06a43cb8f7e8353023c044875f1f0613fc7be85f3144a1a7c53c419d816e022404786bd011a3d4c1cb8f6702ea2fb404385eb1efe0bf41678f5d07da27ec2e089fc833302dc0ce81990d7906765f680b7076e0674b2382030baa132421195d312ce06640d493230b7256b20ccc1991499080e043828521be1884701419d810e131c83382851c0602fe0ba82fc816f0674101872f0eb602a41db828f016e02fc043808b011e023405d822f06725924810829d20463a3c1f1825d204d080e0ce83b70116023c3c493532cc20b3c1018231144e28944fb8a230b26170444988f90d3a54c451589dd062e4f02118c69f0d462a1453a89ff27820c5c16342038f124d4c055808b011e0234a80823104064084150829d155a5d7a167ca350d3e1a8c54d9501151906763c4819c859b1a8c4fb42c7811627a4520922314d106760ce83b70e221d62127c10f2c9108767a48f890ca23dda0a7c00b1295030e12780c30af224c4b6a814f2ff224220a7c0cd0fea20bc440809f02665502066c08b01124e6404f40c3849e0334061869d152d030e06189b7049e1a94066c00b1511030e0618991049e1e4c044808d075e2e245258285043a4abc38b80cd1c1a273c0c2814f0266384210eca311322022c047808914de4e0444a87f72732273c10e86150d462a22061c2c7049e0b3454b96e90dfa030c3c9808705f60eb41428a18859b0b3434e8a88859b002c12742c7936e093c19d82cc8187030c127c24f12860b1c4ad42cd8d4a2a22163c009011624f416689310af624dc02285330b7e48cc4488889233a0b1a166c09f011e022c9c095810852224c297837b123224ac6ef894b0c7624dc30388ce849f093c004878d0e220b34be08908859b0e943c697a3013e0b3450e86a70d3e1a8c4d28a4702b22902166c08b011204cc9cc87f51102468449b42c7a9222542092c951011602240468125058e3cbc7a08f451f4a19147a6412592a20b040458089011a3cf47ac8fa502490b1e04486470c923dec3478f508583023c04492ed1e8d09c60be85b30762021c045808f011202343c894e10dfe1c047128e271c16140c1388dfd0202040c70f424f849e26dc15fc6a71461093e518869f0d462a5c0ac8a888447079469a41fd83fa0fe48f7866283fb0a1449a8d25049e1a5a0b4c6a303ca189c3f681fd04461a9460284311e3e1bcc33b874511ba22ac31b82090aea05a20fec1e502d21a943518d1f194e19dc0fe820923fe0b020fec575180507964ae81fd03ca0b1c3528c9d11ba0b341678bf3057e2fd2167c88f02d207d44ae86a3009e0af467342cd83ca0b1c0fe895d19d20afc59f41e592ba07f464e86a50d4633a45f981f512ba05a40f288dd111e0b1c0fe8b0b057b59dc15e9110858f25740fe86a319c90b163518af483fb03f40fe41e587563a9c0f241fd82d21a940fe86710d462b1416282451abd0b163528ac50ce205a493282451aa50b060048c62857f1c7c8da95e883fb1a8c00481fd0e8a237443f86a505822f946018bd1057e3012160cd2702d107f63a288dd10fe07f465b8d5918e2359415fc307142245820fec7450d4a236c88f82bf013e05a44ae81f5009e0edc3a288e710962374160959b23fe0c1465481fd19550b06663816912ba082431585670f3a0b7418287a92d962344561852d194d0afe6098c0917ca262c60242bd82d612ac6924099876e013c67385c101321c2cb5542b786220d82111c67706e907b691288e5114a170c60588db22f250ec47782c510b607b4b7e8459293907961118d7d02fa0794159d16d074106ae1d5853b1afa05f40dd81ab22d90ac61e694d08537076c4b2428d8d46375a145c79126a509de34a8f1b0d3101060208e150eb109c68dc839c84db1a8c6ac4259869a11c2124c73707523f441ef8e1b2c02072450d877a8483) (q (ReplayFast.packedGroup 6 0x50a08fc1a7016e005405d888f105a0c3c0a485b9233204ec08f81ac82770eac0468087004a05f46be8141027645b489b8036834f02dc00a80bb00c20c3c092c1bd023f1a9435189a080c310a4190882d011a021c1048e7100c20ca419195c3025e0c1411881bd0882067408f95fb0b720eaca6e81a706da0e5c13b411f802a037c22184410e2a02340478089023e3e047b19147224a04941ac8d2c8463005441683230dea570c45586a50c6e037c4cb41bd935a1a9c51341438b2a26a205bc08d105a02ec041801503260ea446d911f07d6021c0de804f2f460524104960b06460c149e09391030a0ee40a189c10ece1aa46a580b6837b020c00a80bb11ce212c416808d037a08243ce81490e1a0c1438583250d7648620dec08d105a02ec00a81930752223c19186f7035a1a8c5108a23057a269c51241ad8116023c2ca8a688327199c1048323060a056440540bb8176287405d80c3011e022c44793810fe6023404183eb0112288c00489c32732013c4b8414f809e288a061c0c304e22874047808b111e4e040448209001220b43f989c314464e64194898712e1030e51386a5134102ee00a86a30176030c0a7830f0d4e26b20a7c08f0116223c9c0882d0fe6022410486a7135200244ca93990652261c4b140c3811e022c44780bb2702033410480c2819b023404183eb002a0c3c0a4804f14d1030e41687f3011a030c00480cd2b86064ca8089e8819b223c0468087139a028405f40c3818600240468087037a2732061c0bb011e022c44793810fe6023404183eb01124e640618a69009e260a061c08d010e06f205dc82d011a00540438a41061e082435389a500122714ae181bd13c1023604682310d3a023600a808307d602d4046808b01762a6c0cf88dd062e223c542871300e2021c047830f001629e42c981db14da26340be86571036599c81283550791023600a8071011a22e446f8744811b02ec06189510466005404183eb016a1ce4038808f0112023438986132a56095418b80cd171642147c082a1271d033630980eb28ee54ac389801501060fac05a873900e2021c047808d062e4fcc936912b0ee2346c0fb90848187023c04695730d3e28d205dc01501060fac05a83df029e02ec4a880c311ba22dc00a808307d602d439b800b13c65e7c68986a9191a03340d6898c819b023c04680cc829f02ec4a880c311ba22dc00a808307d602d4047808d150a18341ef92c90d1102ee00a808307d65b4405a408381060054025814f0176005412e8289a3262a3212ec015029e09744f487210176020c178874084bb005405d819f01be053c041825d1519053e0a78083002a46c49e2857304e20a2403880df0102484c89785e92e1e2544bda82c08513020c8d880150ae609c49e2808f0112023493e8f5905a63e02138c30f0029087e045808f0b2a279a0a7c14f242a020a0a7c083043e1e4438997c1029e0054044808d0ae646c49f382710512030497a8f58851302ec00a808305fe484c51e96d684e34f148d880150ae61c4c03885cf0102185490997b5217a5c3c4a881250581087e00a808312ba053c05d87ed13d21c8410f80710cea484c4a8425d97fe51f44a8414f8106485405d8083002a25740a7911913d1087e3a08014829f1e4400a80870e26308418797c1150215cc9e284cb0066047c0a78070823f023c044808d1f0237f47ac40bb8106237408f821f00120c0c3f980bb0f220054043808b011e022404689cd14824e644c185b302fa538470586ff04e21c047138e250a0635f44b794e900720a8475542338d3e289a10fc8dd0012087c104882d242a00544ae822f93d2570c4e6421f911e00540258791002a022c0478a69270229044ea8148823f002408f421d80164ecc2dd411f802a48542b9811e83531664014411f823e053e30a81f90e261e44a40808b01120234497814f2b2e06a413b859d1e6106a60a7868f2789053e00a81f9125e0c3c30a98030d262544bda9327058246c424a92cc823f00543c8811f029e03dc1874193811602244b4939913c1053e00a8071011e0234842411fab2e346a066c60d0d1102fe045808f138a4e044e540bb80960052041c08300160b344ff4083817e280c34e89ff018623744478015016a020c4b5873d010e022c04783ab2cce0c5c26989f9061e4e0410f823313f6448405d81ba818700540388744817f27f4041896b002a02fc4ff82230d4a266418b8897009e4e4450389fb0772170445040bf810625aca8080be810700540c481490412030c46e8009137a0054b0e8082818706244fb882d0d3e280c06186a71331030e00a8149041227dc0438009137a570c4eb81bd0351020e3a280df13ad005610e80150106243a00ac0c3045e0052061c6a5029d005600a808312c61a9c4b8408392b60054047811f010600243c08193019a030c4bf898112ca25f48888891105e09244b489712b861a7c10482891319030e061891f032608be0ed89428327256c2bc80cd8116023c06687f50fe220bc4468193270216542998a3a8327256c0418009023e00544bf89cb147e04cc8c283a913ce0df44f840cd8012005448480cd1261020e4b0822f1286020c22a892b0d46252a041c08312b6047c0c982bf0016097215fc08b011e29b42cb8a5c84bb022c047869d14d24e042bc8a408327256c00a808b0112) (ReplayFast.packedGroup 6 0x179a09fc7830dce1dec836877882271e0c0894111b08e044209ed2b31b7604f411392b31b76357c9c9813e828356c4a9884f7077e0c1c425883304020fbcae1916301f206dc0d6413d827a309209fc69f1b8504f63538d5e820330ac43840f787560db207ac0f700c7018c05f80f51a0102fe2b98089017e02d2031d2d302022cfc68180630b8633d2031c13d1a02018c68191b30f5e0ee4354923519f904f66718cfb027a338c67d845525a504f667f813f2c51040600580f799c633ea031c00918a603dc67f818b1a0209145fa86a519f654ac10480632c3a326a07bd6290d3a3c7207ac98519fe03d467d819b2c0503d64c2955081d32614b3340db8112036c05fc7832c26002c01d858281270b446a4403b9346024c01d87830dce4ec48b896f927625d2c0ac4093845e1e0c0059761008e00ec8d6844304863214b4187830dc204243bd8779039e0b2c607944b0bcd00ee005803b0b0d01de152810128561902023c7830d9e221c99d403b8f06056c3c1916510da15ec8548089043e002c02393d52f4615642ad864101ee004c13495fb01265c2c06780e907025a2c9398233008a08ec0db9283027a5c1450a82311ffa00ec03b80f508b63de2049c26522c9011e0058783045e21b42bd90a922ca022400496c3008e11242aa908728de562c060810d0c7a02fc135830102821b940228159012631344854159a3c24b5c8e440bf8c7a11243c1800b2e161bb4065810723c2282405f8e3e821b1124bb0800b1a5a09948b680cb2e15011e1178009043e5b0c3ab800b0f065d84436857b21524594044863b0c82334c38480352bbe450c93a801304d209948ab95b9021a4b5cb8586ed14b61adc0748233008a08ec0db813d0462011c84b908305263de2023c159090207bc0238e50827b04f4279848708fe3ab475f864904a504f611a824d052604f42468f6a849b42342468ec8846b3b04246907c84670114662823b046642047bb8293212908ce243847f1de108be3978089043e1cdc06d40a58c7a002c13386530149087e117821f0e5e110c0058586845f1c4cbdf83d10f06087c221800b0efa32c48d8421f8e265efc044800b043e334c11741ef80d21204279840d1d8e0cc40f781bc8463418c6998eb6845f3e9c3838a86811308bcbce959709460d8c2d88088845f611c36191d70c2a002c2bf863b09422a4a10fc0e101ca0f5c368877e80c7304409581a5235a04540b788dd105a0c3c10483230dee21fca3b84290db1005600a8062843b00543d04215802a0932101c015102903d600a80f4818f005406341f3802a14d20dec01523a106b600a9508834f00548f141a1802a1f320cfc0152441006600a8018833b00548f54193a15a08d485a417b8bba11820b1c52d0b8650ba0b0c21d274d05668169091201e34fc831414f8cde51fa0a1cb0b03b62d620a0c5292e0e561209dc72f232e51fc36485fb1a86324203dc07b23b904967e28b5e823f1e0c10a405780ae46c402b93c500ae1b8420240dd80125ae202bc0570d1a047c06e83df0e6e002c44b89e31ace344c2f3411f819a037605a86c32b520372066c8971af5015e066811f0752386c13f80ef062e0f7c3c1979f13c61b3cba28056823f0ce405a40cd8fda002c3c18339049202d2057d55d015d01de45980768187430c32490b2817f1e2439983df2c02225c689968a8177088c0fa85f1248d02de14282e92781022e04580a196f6002c5ce408f966e022c1d9408da8ee44bcaea408b966e371430a8b370d4e556c56a40898e26544c251979d07120942043c3ab02fa599c6be861501d61eac15940838d2241d45bb40618b8a1ac47104015802a018446e816f0106018446e8015223a2792041c06111ba446400a40618012018405b808d002a020c5c6819f02c20682041c08d010e082403080b7002a020c1f58149009e022c3a14087811a01844168089010e26ec4ee81930405021e41680870112023c0468061002a570c05081f5139a18540ac976117250286030888f0175023e4e295c313c1022e44780150dde1c8410f408980c202dc416808d002a2e340cf81a1222a274a043c0870112023c045888f2702151c030882d011a02fc5c695c313cd021e044810f01860184416808d010e2e3405081408113030c03087f3011a020c1f5808701160224066804f0142047c35189cd2732260a08fc08b0112270c9cc8970819b023c045888f2702151c05b882d002a02fc53995c3033e279a061c08f0116223c9c08061011a020c1f5801502920334351814e80c301840048125023e1a9c0614125841209c4092411f816e20b400a89952b860c8c0f9899680c3050c05b800902c6005409d86a502f60c3c104882d023e01844a8871d2b8606840ce4061816e00240a18163023e04ec352817b2a560184a3b417b810629d40ed898282c700540058163223a29620b1c08d002a07d40cf81a1112e058638f8a608287050c2dc8715016e00540b083ab2a260a220b0c0151782006c4a84143811a005439e808702c605ec1874141802a088c117413b810626ac0ed8962823f265404180150e7a021c0b086a5053605044e640b7816e045205dc08d01060fac045808f009e2724b7589ca816f02ec447882d0116023c05b81a7023e08241948323025e1bdc012813b0d4e165451141418756134a09dc08b011e))) (q (ReplayFast.packedGroup 6 0x2863a188db041e1a8c363862b02ba30141a38c068113017400580790d860174ad4872f00ba043c39a80790e061b0c34997d10e6e28e488980a11faa2ddc03b87ed0432112c22e906122c2438c326887d2c5a60cc04440a18e5e36fc3518d628113335408d8dbe80f3017439b8079010b186c05a40838016017203cc72f014101de02e800b0e5e01dc6d08079006e369203cc72f0e6a01dc5bb805d021e364c39b8cbf1b1e002463a8da10c120d1c4158c1c80ef01743c280090e6e1c6437d874311ba20b403c8cbb18e601dcae1407980ba1e1439b81f50b6e1bec894842e80ef082421780112252052202ec05d0c3601e438c874311ba20b439b808302d201dc65d95c3041236344478b3f016a1c0c0a486c30d2612ac88889031b21020e02e861b00f21cdc0b480b5001202246394079822a017439b816900f21c64ab5874311ba20b443f807700ae240c0a48bb51721015e6b4861f00ad01e639b861b016a022429787370c3602d438c874311ba21fc447854b00f21c0c004808318f61b0c4bd40838a5e04cc39b87030d861a4c25585950b1e44442de8cc302da48bc183943480f3162c30d80b506720a4203bc05d0e6e186c04480b480bb1cbc047405380121cbc5ef872f00121c0caad8c931e2600de3819396802707fc16a400d8f5615c2002c009033603a40068789001600149529293220634ba002c013001a073c0e681c901aa4f9c3c4800b0af6132c2f2806d003e00cc890817702960014bb3967c8027038c02e800d02e20fec3c4800b0a520884b9d400d8026586417782ff27ce066c39e862700ba095c006803708f601dc03c863d0c82125c25284a12bae0214a4690f100a6020c4b380a721f2434477d906b036e080c8214053806e014cadb40a78cfe22c443b80a711da3bda053c67f116a1eec49c80f326b63cfa03cc013033600dc03b847b001a1e2439e862704ca099c3a587030c76125c76890b512723d8201bc789002601e4132874b0e0618ec01b8a4f0e0e08b4053961905de0c0417f93e70336044c3ab855921964f4c29e8bb108dd01e601b800900164e4c4918580806f004c17f9619014e00dc4b38301001614a403c4085931243f477c89391eed00de05387892c32017476e800d27ce004c17782570602002c2c0974b010a01e43708037016259d40b340b1ad1e3be480a906901e6124a03cc01300ba0c0400587890b025d2c04280a71dba049c0224037a1a6433c08088bc801b003400982ff2c32014c05396d3038e035417786f912ce115c18093e7001601e4ba597611a5245b401b8085008a04b42ae82210f3101e6006805300f1029e0cd800b0359014eb0c805d03365edc074857b2c32004c17f89672da603540e384cb010600cc00f93e70012004c0cd878904ca1d2c38287032ece18ec0a5805303a227b4b3340838f124e4c1148640801b4f9c009961900ba0c0417f819b0f12002cadb800d04ca174413593930c82185c053857b0942111c058806d2bae49040889149010656dc08886a927fa11ec2148627023a24a4adb80c12d1e56dc39e8197018a001c49c8e66818b0024531922b15b20efc34f80f5154a3142060d68f078e3fa40c88f86814f066c9f3878900260034132939301821744385864104d656dc22b82ef2c32017412b83010e7a002c31385812e961574058806d1c72029c1d193ef008a049c370968f20ea04f422c80c5208e40747f480c720e5031622b84870189049eb478988818b26fc45e8e671d6a031474140a788ae049c05386e11aae040445e8146824f246c0cb400d80261e243a5870301d6002c9f3961908ae18ec31e826702a6049c2c081650942498c006415380261e243a587030c7a0824adb961900ba0bfc004819b001615ec0368e39013e0114b478b572ac25a4440941479dca121c86b412780561e243a587030c7610a4009863d041203ac38387052b6e4f9c177961900ba095c18082ff0012066c0058079094202c403695d70d52051c494814b024e52cc73983c6824f04b40b581272d1e0d0cb348af8828f00ac041407980161602009c7890dda004c253810700f10436850900301860312007cfb71f6a3ef40078fba8027004c3c486ed09361b9c27f932d28ee051a009c7891c8e004c993810d033659940a9410d8f12391c00993270dce066c005858100765ce2009c7890dda128400580130e8e06fc9c9810d0b01004e3c48273002609d20dfc7890dda128437384ff0336002c64c86db035b00ec2c041979ed23b9449c90d68257002401cc19700160ea40238039254a5d14095955d19e20bdc113827f055e06fc5c381ac837f13f40e18dfa835b0ea43b541978e16556a0acc6f9199500e601c955a82272a0c0e54083830a4ae201cc1bf0e1600e41d497490c2e58fc98c8de880730ea438597490016020c0df815b0072007c78885808073011c01c8083037e056c30980e301ca0ea4385974923c205e41d081972ebe49fcafb408380161e242c3800b044e090c2c1403987521c2cba486130e061c2401480472c7e06540058713101259fc089874f0f12169401c82fd0dd2020c1ed927f0b0d020e05a808280732024ba480cf07ba00e4041c8e90105044e309804707521c2c4048a7c808f0ea43c181132ab61c2c3819749008e05643be83e3129e0bf427581032aad05661d4800b2e8a) (q (ReplayFast.packedGroup 6 0x2e92064c03f0f260ebc3ac801104122e24060895d0dbe587465d40b3978e368c0598d7e81835b5404f40b180f202c402dc0c100b612fc36a93ba80b7016cc2384cb007e0014993805b088603040298b77006e1d3c30a80eb308e00c42a1912b10ae04a477785a725aa1db407f40c1a64e016c21f93930c2a030434a81f70d2612fcc23861501d61d443a793270016044c8b68b2081831d3c30a80eb264e03049f3800b0d8a06e408940c1a64e016c21f87510c2a03ac9c9806d25ee07dc48a405ba7ce00fc02d80c10ea21d3c30a80eb264e611c8df891d05ca4bdc2d581c908de0e5c0b983990ed256ea060c6150e9e030499380eb0062044a060c783264e457c02d80c9001606e403680c0819312fc41240c18e9e611c30a93bb0b5604a40c0846f0ed24a22058c07901621854060976101d607149c9984727ce09f4054c7510e9e611c8b68a83030a075cc0e80a8818318549e99802816301e43a8874f0c2a03ac9939847087e4af49f384cb0182285c360894526de12fc05840c188da1b0401f9121018245b432d40c18ea21d3c74a8c3b01632a0c0c280a9807e2c84ba286d71f2901e603c800502722d6a013c285228a0e6c4b382d9004d022e01f8748810701fc3314079807e022c03c8b630162014c2dc83ab2a2501e604580b1018201e405a8083051e00340548b5a810702a405880c100f202d406880dd0192343c5338cc9077e020c1228dd3047e08548d940c98192034206ec0d1015202c40608079016a1d6c045950101160edc15b8c8281a302a405880c100f202d4045800d185902a601f80790162189c04582230e920aea03cc0790d4201e434e80a880f301e4b33808b00f2003406886a516b50346045800d2d7630b2066c2e3270901e600480c9019a588403c808a819b022c1db82ad08363752064c5730161031e3c8815e8183030404583b10162031ca278a6b04f2088a063c0c7031e030415d40c7816230e44ae80c1242637545ee80c18162022c2b981f8816335b414680090d7e022ca808038801b1854006408b818202c404580c7000a2d6a063c6a5018202c402f808a818b10c402240c1818a030406380c92ad636443518d4c819300fc06486a5016216d48bb8aca819302c40058b5a818f002406080dd190503160608bbf0d462e82060c00b01632abc0588142817703e40ce40b1a42a02c405d81f516b502ee05884091bae102479140b1816210240ca86be816302c40a48209032a58745f440b18012102464381f5190600240ca8bd70d4e319a055c79102c102a6340869f180e04ac6b440a78142029c381816f11b6447c46f8317001202a46bd8dc7024a02c41d480ba81530524104816f11b6447c46e888f105a02a4175829105760cd437b853318c902a61d48b99050a2e4c1ee83db00664c4a053c009014e0ea4050816f11b6447c46f8317015202ac6e380b101770cbc66d981118b61a0c2678d6081631f8c7868d7e8157029c1d480a101be2e6414283b905ee323c06980270d5220f405586a31bc234640ed8bc6815733cc5d681db1aed02a61d48b63024a2e6414283b918b21aa401382f701a6323a053c03f01421cf40a4816f11ca229418b8d7b05d6268c14880a70e1e14ac68682ba814f00fc0d2802318d61c240fd8e711bee30343a7858717d614342a840a18012014c3c180a1112e0f7c4f1979f0e6e344c3678149014e179c01f85b1274a0f4a053c3e5112e074c12d89c68143052404e81f5016a014c65784010113349c361810f134e0a8c14f86eb004d02160048c9481070efcb298201242d010607c81b7033900fe01f87110e2a232a01fd83d307e60b4020826b04ca1c4404780890106381c01f8189029100fe04285f1007e3804a9d8e23036252cc71440898e22023c06f82ff25950106388847b0e261c547188089035e02846ff80f3011e495402980df0f6e01043ff818903be02ec0f083eb06822d3c9c28b7281431c4438b8e310e261bf437d871504c2000424f8e2f0c9219ac5bb813d1a46027c5b6862916850226718874d0e22023c03882ef060230ba042c7110e2a160a020c7530e261d543a687110e2a1c5c0a58040810738ac1328e3080ff02a40558b99062e497c9e090df02f2218203cc3b7055a106a03bc2232e9e07d2039c0531b422614afc40578d8650e409f40538a1e014c01b807300ae0f941f38037267a002c2db8009076e070c1568975234e039c0f18bbb1d222ebc0a64073a67a16dc3c2810f010a1b0c28d8779004e177c1cb846119ee0eac4ed405780160332029c05300ae01cc00581f500121e6a039c14900a6002c1f38785021e00dc1ef80730ef5015e0a480530f0a043c01b805707ce0f7c3bd800b00e70c5c01b800918d6008c03f81870a8a45c40648fd080af015c0058149041258740fa8cc3236e2e4202bc053001610ba029c05301de014c1f28037267a0f9c3c282fd07f9014e3c2810f006e021428d933d28721b0c3bc85df03c601cc06890e6806f01e401b805d0016017402b805300121cdc37d96e303ea1e6a029c05d00121cbc02b80530016324a029c05300af01e401b808301121cdc02b80772c3a196203bc7370112015cb0e86c680af01e438186c30d2628e4041808900ee017439b87350e321bec10480112a2612ac087874311ba21fc44780a100ae4ce42de8389245d) (ReplayFast.packedGroup 6 0x3a041d4831717320ee41ee83db18b2461cb02403f82de2374351861d1551005e0b788dd0d3a012c43f882d00a63a0400b86a3007e33cc6288ce919de153c04c8b94807f01bc10480df02de237400b86a300a61a7443f882d1d0200fc51b8c711b12153c1918bad0de201fc5cc899f20cd00fe037803f0e3601bc10480df02de237400b86a30d3a3a0443f882d0796153c19194fd175225b45d1830b061210d42158b99048a07741dc8ba70f52316403082b903aa06f201fc209013e0c5c74083b702de2374351882d064619b437b812f29ba01e437185c1165d005e39e804b0d3a3a0407a80170d46037c0298a1f1ab235545cc83b903b655f45cf803f00f101be7408149151601bc03c80f30d46020a079c0a9029101be0798e8102920edc0378d3481071a747408149076e05bc0298627062e020c6e38d890b825aac6aa40f3a65e3a02073c5a500f102e64ef8078810f49240d5400db08e021c00640ad885a0112039c1a30555013e07597d4807f05f42d98285009e3af417c869b237100be01f80f301ce02b42be80450f3201cc01792f080e7039c01f80f3015a15f402280730f3100fe07385dd0bbe15f4115803f04824aa201fc03f0afa08ac0738073a25a4be201fc57d22ca09a4a5680f3015a01142bc803f017203ec0868ed9021e42648228f8500e6201413181e920e101ce07980ad0afa01142bc842d09aa01cc8829327049d043e2bc803f0afa011476c80f3015a2b1423f8f39085a093c1238072821b03ec2be8045015a03cca56916504d202e401f90eb21ba2b1408680050dd21b24611845d186d043633982810dd21b2458f40fb8af200fc2be8045015a03cca56916504d202e43c5810d022203ec56284831ed6134486d8281049d03ee8b28269295a01147b8903d21c203ec8b2961304c645548318ad703662bea086c4891db211f47bc9043212e136c40281e904c641aa05cc10d0172122423e8f7920860a5c84b40b9822202e42418f71052e40f2086c10d021e11fc8479039052e3dba087d099208a0a5c7c2410d9eea424c14b903e81e715f42bc80050895039e00280ad0afa1e2ca3f90a9021a1bb2056c0ad0af20024054814a815b17ec27080e7007e1b8430085790afa535cbb1927d0159039e07985790012043ca2480e6821f15e4004809f0bf61384370857d021e0ca410480ac821f043c2bc80791062220ca26893301cf17ec27084ff2a9a1cbc89e852701cd03ce39785fb227a138427f954d0afa08ac08380e6817340dc14b8f6a80f73a4c2c68eec807f01ec01f826922c900fe01f860101b900fe2be80f32152210405c94770afa03cc8548841075215e400484712b5a02e4022837f007e15e400496c10cc103ce2bc857d008a2f34113807b81e60bd4079807b0bee1cbc89e933d0eae50f412080e787c6039a03dc1130f16036407185dd00f61812089c57d008a15e4089801d005e08ac238844d0f3217ec37084e0822709040738c81179d0436086826b22c904362be8579089604063cc804481e71cbc3c580f305521f4c086811309c2040427f860482032afc079872f05520434089913d07c60402089c10f0bbe05ea086c10d020e084a088d09109064232086c5790afa02b2080c0e721ce5a32079c57d0af252b4056c10f0e5e1e2c09d9619002609ba01fc03f122202b4732403f82a239a2009c03f002503ae01f8c3c81d300fc18d406f807e01ba06ec03f2a35034601f9176818300fc48040b1807e20fa054c03f2e9d029601f93f4812700fc9d2408d807e1d6203bc03f0e1d016634881e500b101b627d825880b7011476792eb032500ee378871b0e420c8c627400f80221cf40da80110ae6004404680b50e7a01b46f3803b27264c9c03b8615217a4f9c77782092ec25d2c4ce8009001601141688001215601a413380a5282a4b7c058805b019e034cb72929502b2456426187d5001e0434049809f2c3a41fa049c5c12f8901b69c9932700ee185401d800b2cea32641f4806d27761b7437080a5012502361618011007655bc1048009011a027cb0e8d50811b0bfc3c883f529a101de10d822d30061b04acb91bf2d7a104c8a380a90119004601f80770021012601f81f50e92088a00cd08b0031004669a80110092034464f803f18020272024c049002203443c1815b0141012606e82eb01d2002404f80c111b6239c88f8835009103a632c80dd8022034406e809d198600fc1d4809d19ae447446d911f01d2172c66640dd807e004406088db223e037466b8cc301d21d2466640e9816a486c52b923881bb004405a80dd009e03a41228bf681d30efc01f91b30e92016206eccc70022002405a80e90e82236c88f804f00f203ac64a80dd18f503ae8ff8a430f5103a60688011016a4d4c00483b9077e4e4464a870d063a0c7c71981fd243103762e4918a80933fd4b0e8049060e1c841a4884b1f360efc8d9943302825b2c8b184f7057206dc326823d01f206840f9938681a3004408a80c980a60324068828f0182239c42588db106a447c57e894706822c3ca9896532d960ad410a40d180a6030446e882d11ce212c57e8341159e589458740c980a62dca008c01112ba3a22060d1931cd902ce29d85b102920ccc27140119a6a00fcb74803f0f260ebc060895d0c3601145c487590dae004403c820901661c6c0648bb32b32)))) (q (q (ReplayFast.packedGroup 6 0x3c00b9666800f003c00383a9001a1c1c39b81e711d10036009811f005e0ea4007800700ae04fc00686e1222617e4153401381ba003c00380150f0616cc0ad80370492004a007c007002a1e0c004801d01aa033c07183e30042349c06e817f004a003cb6296750e1a1c1c385877b0dc2129c9a184a104de109c787400f8042007400a80232cea00546938009007215ec0074023802a00741f1802101ba1e0c01b877d0bc616ea010c027004628f40104027804610140138023147a003a011c01d01aa00ea00ec0150f06002400e80d701ca1b44b6183e10e0a1c0c02e8843101e179c0ad85b11932037495382ef2e860b6c0118105050e01441254023ad861c0c00a805d276216c406e87050da20f8400482db050e3034137401d802a1e0c016927f006a599c02380dd00765c2c08181070fa6007400780070f061cbc3a595b725f2013c025803f0b36008a027c783002a0304b45401d81ba1e0c00a970b02061f4c54883a90dce041c02380070ee60f7c00583970e9642a401f804b02b601cc075801c809757745e5403f808a062401f844b1c8603ac8a1403f8ab61564721403b9902002a01aca3d12be04248f24023830e446c0948022805b00b4017d4390012011c1d482ac805b50e4b33402b800a002a013c00501b500960d496368047189403b401d8012501c027814d003a09ba010c0051af5007601082d4802f001c889878314721c0c31182d4800f1e0c36486e7000e002ca738017029e47c412f8376800f1b2400b800b0af600143218009012a00740158091012e026c500814d2ed251247d48fe31fd63ecc003829503d6081a00bcdb901b2005406585290d9246f200ac02f0017002c04740118ce60112007c00b0289003639b83df13c6344c3d68783062e0ea4a5a804701ba4d940cc80e9030d002e01f8149004a003c00a816f11b6447c00580df00120044011878f007e00b400683330166076403c805b04ca028437386a9002e547c17540258076003a00ac0150019003e00780111d15003e1048011005a003400780bf02de2374416804b00a618ec99380250e1600d403c87570f3e009c1918c350dee5d42029c00d088634d2025c00f02de2374416800d041200240978329004e4ecc4629326804f004448b400f805a0034102800e8023012c016800d007e0524113809d044a085c00480110752014c142805900c2022417b8c8f172e4a4c3a7824b063e2a0c053802680c326cc4f54059abca012a029c04b2bca0ea401680b504f201c4025803f0292089410b8227041200340048011232a029c0aa85b1141a092a025c053075200340078279062e00fc0a48225042e089c01680d10126029c05b804a80a700b4006803f0292089c00785b50b62029a025c03f0292089c008802d001a003c0b788e5114a0114004878f014e248c6e385bd18162e940ed8cea809314ec03c403f807e1cf42c396d9001900fe03e800c807715dc006402d805a0e9430d800d0f22485417f91b1278a4eb4007851d2f4646b405582b10db500b690a800f05fe1e441d28009056200b4156810b19a100b617f8791056200b401d86a921dd00b6004800d242a003c9d6814900460bfc3c883a504f608dc569802d079e334201dc00d242a003c9d6803b0c361cf40a4960b00b21ebc175403b801a485400ac577001d003600a80490019005601f80111682005405186351565005601f801500220324008805316e62534006841b16de04840458b64802b00341798791002a5eac60f851d075e1e4451692fa802b4854007400d9d16003418782092c3a00fa006c00d01be0184745800d010210a400a88311066220c4738820802b3a2c00685cf04120204214805301be00fc004803b06461bdc69d400dacce3a2c1878209002a00340b788dd10fe20b401f804b08524d82025d3271d15003660d8e8b00962cfc006921500c601bc35380ec80df076c5cf4015802a01865f386a7194d00560308e8b00a601bc5f886a119ba031c00a406f807e3a2c1878209244a2374416887f06461bdc2a48429015d018601f956b16fe1a9c5c7404b80163a2a01fc011140a00fc024c227272604aa01fc009122e00fc993842917a654545ea403f80a6002401f8aed18ae014c01f80110256021201fc00900a6004404286152ab614245f0400d8ae6003200dc6c30e6e04fa00bc01105cd005600680b480231a8c00b8e81007e01841d4801103ea1a744d3804b19e6339467780cd19d1004600b8e8100c200fc054801b0516088c6748b09002233cc6768317247201243558ce913ea01e40f6801480c3005c30d8060807f005c1f5803f00c33a043138df9014100fe01f8011002e3a041d489a7002e35946bb8223062e1c7c3a088dd111e018403c804903b62eb2030ce81057a3c32024c53b037500fe00b8e810752269c01f80110092005c74083eb016a018491288dd111e0ee4a5b816b0d3a35846b9923300f2076ca1f8ba880c33a043ad8049077252dc3ae80bc80931a746b093851ae500fe00880171d0200fc5cc83b9114220f4354828318f2012403c957d2d2d012618b89b3010e02dcb058148807f3a041d489a70445004600b862701be00442bb8222802f3a040248009007e005c34e806f0d4601846aa406f80a609b201fc01700a61a8c054806f007e31c2037c69d002e00fc57680618f1e) (q (ReplayFast.packedGroup 6 0x9a027c09701fa00fc04886530081012e81d8ea100a24102022c8bb020a020c87e90ed00a23c22016c045005a43dc0238ef8808b442c784804f21f9010604b803f0dd9003600686a900460214073802b0cb10036006875b00120152006c06b009601a4030800d0c120c1c35886b30e460efc020972500ca017442388d10ac60112025c061001a0c1c35886b300d6458c32f804a80d7018435480e701390186352800d8056003403086a70169003603083070d621c8c037864d047a01acb928071105e2304ae19185041a01d4a6f856303820464b97800d0fba14c429c87d7026e076c235407580c201bc038882f1b1501c639186b30d620184326806b2e4a0efc183884911ea0fbca9881b705c20a64191882b0f46158c08c81a680d70efc035406f877e0c1c8b1806b906e20e441688492c49017602e83ee80c31aa4030406580ba537a030c02b01ce2b3a022c6a9008901760d980ba8083080441c88fb10921d9402083ee8097182418383bf0e460d1433281b7107620e445688490caa0fbc03580ba808b00ac04b875b018200240738055169e2b2410786e705ba4ba2000c0cb000100fe13580008073096c000403189520402016c045007e3c12011c00101121a8c3528be50002022434e86a31966000407386a905ee022400486a30eb6159c104810a803f08fc15c8bc2800b18241df83070e4e5a44a98866522fa50bc105820f042223cc11f81b301f220b48c281f330110006042802b012a00045b68001007200140b28033003e059c07180cf01aa5edc0478095021e05fc07b8ea4800300140b28031012a059c070825701c600cc23c801f01aa5edc00380ff0db603dc0038039011e00149f796712fc65edc0b380d502ca007c019802d00620254070825701c611e407f8001018603742e480231bfa10f2016c039000a059c071809502ca00cc23c803101c2095c00f80cf01aa5edc95897e32ce24fbc0478007027a03fc00086db0186332c07b80f10eae39cc0168061177900f602e807a80730254015800500125f4c0b381650096038417b8d48804f00dc01340058056001200ac0970ad9004e00980e8800b001400a8095007a00e4021c2c515f900e6004809f00e20c1c02180390146015e3048097018202ac05f852d11a2443201cc009013e00e43518b2b0b862cba021c009013e010c5a740158012027c01e8005002a2d3c57e8043815e2d942e18038802b002404f80fd007a1d6c04a8005002a015c00880a300fe00e200ac0fd007a0254002801516ce2d3401a8042802b025c00a806502b6043a00ad0c3002a170c2dc80e924d5019604b80fd25f242d401a815b01b5014e04b815a8087025c037403d819a25645b94039860e0efcb4894df0472199200ac0cd2186037c06e400580a603bc0478015000a11d423b80f500fa3b32002c091001202a401c8015011e17c4021807500aa0194768803d1c0204cc0024075807202a4048808f001201947ff404381220024054803901de023c03280a90122023c00a85f11ffe52b403a909d1ec203640218117032206cc55580ad14c900e600480910152052c047803881df002404880a90296023c00a803914c62b641df80ef013d014e048808f00a5045e85381f11da1044e04191888223038cbf440838b7e17245b5406380c6020a005c18b0015043e0318ab480bf017c005410d80c608ea085c0630245042608b800a820b018c94140fb80c60d0207ac06312cd03ce031839a81df018c66040ed80c6312a075c0631a8103a6526800a81cf211400540e587f6002a06fc0632f91037603197c481b7018cbe340d980c65b9206bc0632d45034603193d8819b459400540cb8e8e002a064c7310015031e0318d168183018c58440bf80c603d205ec06319dd02de0318cec816b018c67540b380c60fa2057c063161d02ae0318b0c814f018c58a40a380c62c42050c0631a2902760318ac0810318c40404099810e2aaa04bc78900150256a73800a8077038c06980e509fa00ea048c5790015021e0028063010e2cfa047c57d00150016005800516821a9402f408986fa002a043c1db01e90216b0c800a80f73c847cf40718e461c9409e406f8016539c76e90b480c317242e08bb8809700c463582c88077479402d40378096018401d8071006e01bc74b4071a1ca1634815403b808e00ec03d406180c2011c01d8ef080c33c1401b90e8809701844a0804b00e1020e1d483ab04750206317950c80fb5b7c837807d213501fe5b38b790b8604f203ec04b213d01e6109800a80b7012402d40738a5a1c943d14071a062442c2c6910480df3bfc2c68f04805f141401740638812002a01ccfc300723ee4b6f8fbb007e011472e8fbf020e07c201cc03b00723efc8378fba80c33c247228e9a80bb395401f899a80b7003c07340598e125ac202bcafd00222bfa029c5850f16161444f874a808b120c022405189020112027c4850089012e2458044808f123c022403f890e011201dc489008900e623f8044806f1234022403588ba0112017c58b098d00b62d38078804f16a403c40258b5601e2011c5ad00f1008625f8078803b060c03c401b897601e200bc5e100f1004e2d98078801f16c403c400d80ce0872003c00d0f06001cafb400d800e2a4cb334007802a1e0c003873707ca03bc00d96011a2649fc62f4007800e) (ReplayFast.packedGroup 5 0x34009800f00161a7405e40138d460032007c0050d4602da006c0050142002c063869f016900160008019002e001c04f801b017e1a945a4800f00be2b1c00694c700262cfc2e080048037006400d8017018a1824395802b1d16027c183930928c214bc00988e08037000400c8609002e001c04f801b003e02fc5a4800f001a12dc00e820f0a66004c563401f8002006c304872b060e001c00f80a700ae01ccaf2882b2bd6027200fc01b0a5a1824395801d0a5a0c1c003946108662ce200ec00d28625b2200dc6a31655006600b80070056021404f80010e560c1c5a08b73015e251c07d8b4f001a531cad88bc3003e14b447988f5047a50c441688391112183c327918502ae15bc09a813101f217340de4017810a00ac021401183d20062007c0990003000407e800f012259d4029810900f203b4350810c801f004402980970002032404880fd0056001c0848017001e063437686e5117600bc01f86cb006e00c4058831f2fd1005e04b8001002203f401380170abe042400380530012024437686e5007e1b2c12c85ed2b1e3ba4016401180a6025c00080fd0122001c00d87571932004400e92f5020614a4973970b09fe0a744a2808501e5004604b809101fa041c008401d812e000407e809100363264003810900561d5c88180090052016c0298027003a4bac27d8033014a0884bf480b30dce3b4c35483c50412008435180ea80430024085401d812e000407e80910036326400381090f3e00ac0c6875722060024014805b00a6011408280eb022a03b404d80850a66182c06b801d02d6044c448888f286244346e6401d800e034476985232385006e0008091000e440c04b80fd00120424014805b002e00ac02980270abe01b404991311bf65f6cbf4803d1529005e00080530aba005ca3b809101d61a940314017812e156c04640018122005c07e80010082041c294401781fa000404b80d3002300fcb85400181fa000404b8edc8003000400388bb012e056c01580fd020a043c0758083006a004487e400181fa005c02d80b9001e006c00e8027012e0004110808d2e860e3ca468076803b001c00b805b2fa2014c06e802d01be003c04b8b2f0d4e024c086401b8012005c02d801b0042346a00bc053003a141c01d80170a1603f408280dd021e00d4006910121f6011c77e401d804e003c00e8025000e4a4c07e97d10a520404072958e803b007400385ec804f025c382855301fa002404880490aaa001c45d804f00a6009c036802b008a03ac08280110126020c087810d00b200e40ba804a804f014c02780490e0a024400388bb0aa603f429f85550e1a00c48a380b10222))) (q (ReplayFast.packedGroup 3 0x2bf45b98947001614b439285c3002a4f941838b6f0cca537ca179691009a04c415a86110021004e003801300322de4005924a8033008c18383bf0e4e1a8c59585c3002a058c31696908027000c015808f16ce002c6e3400d80560024006400f80120012001c0090056000c0058d7b001e022c009400180160002001c007000a2db400c80230032027c006800500365a4497484b70d3a496c0db84f7057203e40338003033d006e04f8005041e2b441048575000a4b1200cc00516f1000600095fe802f00045a1401380021602007c001001e112c04f814b11c2021c09980c501023f4a007c00516622db40058536801b) (q (ReplayFast.packedGroup 1 0x28c5b6801700320452001c08f0005001e0078009000e4aea004c02b000e37ba002c00300560214006808f0012027c002800700262db45b28b4f01f6) (ReplayFast.packedGroup 0 0x2b000600140004003800600ac007800716ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39658 : (runProg 6 (evenMask 217) (s39658,get4 s39658 0) p39658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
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
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h54 h64 h76 h84 h93 h102 h107 h108 h116 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s39658 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3475,(R Z7252 u28 28),(R u1 Z3 1)⟩,⟨(R u65 Z853 65),Z4452,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1654,Z5252,Z1654,Z1654⟩,⟨(R u108 Z2491 108),Z6002,(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R u84 Z183 84),Z3710,Z7670,(R u84 Z183 84)⟩,⟨(R u93 Z1054 93),Z4677,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1822,Z5390,Z1822,Z1822⟩,⟨Z2719,Z6759,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z363 71),Z3935,(R Z7832 u116 116),(R u71 Z363 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R Z4809 u12 12) u76 76),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u71 Z2016 71),Z5615,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2953 121),Z6871,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z638,Z4095,Z638,Z638⟩,⟨(R u84 Z1435 84),(R Z4926 u102 102),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 (R (R Z2290 u76 76) u107 107) 108),(R Z5743 u102 102),(R u108 (R (R Z2290 u76 76) u107 107) 108),(R u108 (R (R Z2290 u76 76) u107 107) 108)⟩,⟨(R u126 Z3291 126),(R Z7025 u116 116),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3546,Z7337,(R u65 Z22 65)⟩,⟨Z899,(R (R Z4519 u102 102) u107 107),Z899,Z899⟩,⟨(R u65 Z1701 65),(R Z5278 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2550 121),Z6206,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z268,Z3759,(R Z7738 u28 28),Z268⟩,⟨Z1108,(R (R Z4735 u12 12) u76 76),Z1108,Z1108⟩,⟨(R u108 Z1855 108),(R Z5443 u102 102),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6803,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4000 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,(R (R Z4844 u12 12) u76 76),Z1288,Z1288⟩,⟨(R u120 Z2073 120),(R Z5655 u102 102),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z3022 57),Z6896,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z696,(R Z4211 u102 102),Z696,Z696⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5004 u102 102),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2334,Z5777,Z2334,Z2334⟩,⟨Z3323,(R Z7085 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3609,Z7549,(R u1 Z39 1)⟩,⟨(R Z938 u20 20),Z4567,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1746,Z5305,Z1746,Z1746⟩,⟨(R (R Z2612 u116 116) u118 118),Z6718,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z312 7),Z3818,(R Z7762 u28 28),(R u7 Z312 7)⟩,⟨(R u7 Z1146 7),(R (R Z4771 u12 12) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1914,(R Z5474 u107 107),Z1914,Z1914⟩,⟨(R u120 Z2852 120),Z6822,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z484,(R (R Z4022 u12 12) u76 76),Z484,Z484⟩,⟨Z1341,(R (R Z4862 u12 12) u76 76),Z1341,Z1341⟩,⟨(R u121 Z2126 121),Z5693,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6959,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4266,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1562,Z5038,Z1562,Z1562⟩,⟨Z2404,(R Z5806 u107 107),Z2404,Z2404⟩,⟨Z3375,(R Z7134 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3652,Z7605,(R u65 Z71 65)⟩,⟨(R u84 Z1002 84),(R Z4619 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1782,Z5362,Z1782,Z1782⟩,⟨Z2658,Z6741,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z330 71),Z3861,(R Z7801 u116 116),(R u71 Z330 71)⟩,⟨Z1196,(R (R Z4789 u12 12) u76 76),Z1196,Z1196⟩,⟨(R Z1946 u46 46),Z5592,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 Z2914 120),Z6850,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4047 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1384,(R (R Z4881 u12 12) u76 76),Z1384,Z1384⟩,⟨Z2200,(R (R Z5721 u102 102) u107 107),Z2200,Z2200⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6994 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u16 (R Z780 u12 12) 16),Z4331,(R u16 (R Z780 u12 12) 16),(R u16 (R Z780 u12 12) 16)⟩,⟨(R u93 Z1594 93),Z5207,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2441,Z5842,Z2441,Z2441⟩,⟨Z3427,Z7160,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3500,Z7262,(R u1 Z7 1)⟩,⟨Z864,(R Z4470 u102 102),Z864,Z864⟩,⟨(R Z1658 u80 80),(R Z5261 u102 102),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u57 Z2509 57),Z6030,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3719,(R (R Z7695 u28 28) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1064 93),Z4687,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1830,Z5396,Z1830,Z1830⟩,⟨(R Z2745 u61 61),Z6765,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z3975 u12 12) u76 76),(R Z7842 u116 116),(R u71 Z370 71)⟩,⟨(R u57 Z1244 57),(R (R (R Z4829 u12 12) u76 76) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2022 71),(R Z5619 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),(R Z6881 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z652,Z4104,Z652,Z652⟩,⟨(R u93 Z1475 93),Z4933,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z5749 u102 102),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7035,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3551,Z7367,(R u65 Z27 65)⟩,⟨(R u84 Z904 84),(R Z4532 u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1712,(R Z5283 u107 107),Z1712,Z1712⟩,⟨Z2564,(R Z6286 u116 116),Z2564,Z2564⟩⟩,⟨⟨Z287,Z3764,(R Z7743 u28 28),Z287⟩,⟨(R Z1125 u118 118),(R (R (R Z4740 u12 12) u76 76) u102 102),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1867 u116 116),(R (R Z5455 u102 102) u107 107),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2825,(R Z6808 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4006 u12 12) u76 76) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z4849 u12 12) u76 76) u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2078 u102 102),(R Z5661 u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z3032 57),(R Z6907 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z702 u80 80),Z4223,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5008 u102 102),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2345 u125 125),(R Z5789 u107 107),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3333,(R Z7093 u116 116),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3616,(R Z7568 u28 28),(R u1 Z43 1)⟩,⟨Z943,Z4576,Z943,Z943⟩,⟨Z1758,Z5319,Z1758,Z1758⟩,⟨Z2623,Z6723,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z317 7),Z3824,Z7769,(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z4775 u12 12) u76 76) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1922 u102 102),Z5482,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u120 Z2856 120),Z6832,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4026 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1365 u28 28),(R (R Z4867 u12 12) u76 76),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5698,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u108 Z3116 108),Z6968,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4279 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1578,Z5047,Z1578,Z1578⟩,⟨Z2413,(R Z5816 u107 107),Z2413,Z2413⟩,⟨Z3382,Z7139,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3665,Z7615,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1010 84),Z4627,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1791,(R Z5366 u102 102),Z1791,Z1791⟩,⟨(R Z2662 u116 116),(R Z6746 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z334,Z3866,Z7809,Z334⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z4793 u12 12) u76 76),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u7 Z1986 7),(R Z5601 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z6855,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R Z545 u107 107),Z4063,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1388,(R (R Z4885 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2207,(R Z5726 u102 102),Z2207,Z2207⟩,⟨Z3243,Z7006,Z3243,Z3243⟩⟩,⟨⟨(R u1 Z814 1),Z4347,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1604,Z5214,Z1604,Z1604⟩,⟨(R Z2450 u107 107),Z5852,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3443,(R Z7170 u116 116),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3506,Z7272,(R u1 Z14 1)⟩,⟨Z884,Z4494,Z884,Z884⟩,⟨(R u1 Z1672 1),(R Z5266 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2524 57),Z6122,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3737,(R Z7710 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,Z4696,Z1077,Z1077⟩,⟨(R Z1839 u44 44),Z5404,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2764,Z6770,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z3984 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z4833 u12 12) u76 76),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2041,Z5632,Z2041,Z2041⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6888,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u16 Z663 16),Z4115,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u93 Z1481 93),Z4960,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5762,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7055,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3569,(R Z7390 u116 116),(R u65 Z31 65)⟩,⟨Z908,(R Z4547 u102 102),Z908,Z908⟩,⟨Z1726,Z5290,Z1726,Z1726⟩,⟨(R u54 Z2573 54),(R (R Z6562 u28 28) u116 116),(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R Z296 u102 102),Z3795,(R Z7749 u28 28),(R Z296 u102 102)⟩,⟨Z1129,(R (R Z4744 u12 12) u76 76),Z1129,Z1129⟩,⟨Z1885,(R Z5459 u102 102),Z1885,Z1885⟩,⟨Z2842,Z6812,Z2842,Z2842⟩⟩,⟨⟨Z450,(R (R Z4011 u12 12) u76 76),Z450,Z450⟩,⟨Z1326,(R (R (R Z4853 u12 12) u76 76) u102 102),Z1326,Z1326⟩,⟨(R u57 Z2091 57),(R Z5672 u107 107),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3046 121),Z6920,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4236,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u126 Z1542 126),Z5013,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2380 126),(R Z5796 u107 107),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3351,Z7113,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R Z7590 u28 28),(R u65 Z63 65)⟩,⟨(R u84 Z952 84),(R Z4593 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1762,(R Z5341 u102 102),Z1762,Z1762⟩,⟨Z2632,(R Z6729 u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z321 71),Z3835,(R Z7780 u116 116),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R (R Z4779 u12 12) u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1928,Z5493,Z1928,Z1928⟩,⟨(R u120 Z2860 120),(R Z6841 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4031 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1372,(R (R (R Z4871 u12 12) u76 76) u107 107),Z1372,Z1372⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5711 u102 102),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3203 126),Z6975,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z754 u80 80),Z4308,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u93 Z1583 93),(R Z5197 u102 102),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2423,Z5821,Z2423,Z2423⟩,⟨Z3388,Z7149,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3672,(R Z7625 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4644,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1813 u107 107),(R Z5372 u102 102),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2668,Z6751,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z338 7),Z3881,Z7820,(R u7 Z338 7)⟩,⟨(R u120 Z1217 120),(R (R Z4798 u12 12) u76 76),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u7 Z1993 7),(R Z5606 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),Z6860,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z623 u29 29),(R Z4079 u102 102),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1392,(R (R Z4892 u12 12) u76 76),Z1392,Z1392⟩,⟨(R Z2212 u44 44),(R Z5733 u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3254,(R Z7014 u116 116),Z3254,Z3254⟩⟩,⟨⟨(R u1 Z825 1),Z4366,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1633,Z5221,Z1633,Z1633⟩,⟨Z2454,Z5858,Z2454,Z2454⟩,⟨Z3451,Z7179,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3522,(R Z7281 u116 116),(R u1 Z18 1)⟩,⟨(R u84 Z892 84),Z4510,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1694 65),Z5271,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),Z6142,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z247,Z3754,(R Z7725 u116 116),Z247⟩,⟨(R u54 Z1089 54),Z4716,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1848,(R Z5432 u102 102),Z1848,Z1848⟩,⟨(R (R Z2770 u118 118) u125 125),Z6776,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z3991 u12 12) u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1276 121),(R (R Z4839 u12 12) u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2055 u56 56),Z5642,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3018,Z6892,Z3018,Z3018⟩⟩,⟨⟨Z685,Z4203,Z685,Z685⟩,⟨(R u93 Z1490 93),(R Z4991 u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2323,Z5772,Z2323,Z2323⟩,⟨Z3319,Z7061,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3575,Z7541,Z35⟩,⟨Z917,(R Z4554 u107 107),Z917,Z917⟩,⟨Z1735,Z5299,Z1735,Z1735⟩,⟨Z2596,Z6713,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z304 7),Z3805,(R Z7756 u28 28),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),(R (R Z4749 u12 12) u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1897,Z5466,Z1897,Z1897⟩,⟨(R Z2848 u56 56),Z6817,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z472,(R (R (R Z4016 u12 12) u76 76) u107 107),Z472,Z472⟩,⟨Z1337,(R (R (R Z4858 u12 12) u76 76) u102 102),Z1337,Z1337⟩,⟨(R u57 Z2100 57),Z5680,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3059 121),Z6926,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4248,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,(R Z5022 u107 107),Z1553,Z1553⟩,⟨(R u126 Z2393 126),(R Z5801 u107 107),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3357,(R Z7129 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3645,(R (R Z7595 u28 28) u116 116),(R u65 Z67 65)⟩,⟨(R u84 Z997 84),(R Z4599 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1767,(R Z5352 u102 102),Z1767,Z1767⟩,⟨Z2652,Z6735,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z326 71),Z3854,(R Z7796 u116 116),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),(R (R Z4784 u12 12) u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u54 Z1936 54),Z5502,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2868,(R (R Z6846 u28 28) u116 116),Z2868,Z2868⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4042 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1376,(R (R Z4876 u12 12) u76 76),Z1376,Z1376⟩,⟨(R u108 Z2173 108),(R Z5716 u102 102),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z6980 u116 116),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u16 Z773 16),Z4320,(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1589,Z5201,Z1589,Z1589⟩,⟨Z2430,Z5827,Z2430,Z2430⟩,⟨Z3415,Z7153,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3692,(R Z7645 u28 28),(R Z163 u12 12)⟩,⟨(R Z1044 u29 29),Z4659,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1817 u107 107),(R Z5383 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2688 u20 20) u56 56),Z6755,(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z3885,(R Z7825 u116 116),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1222,(R (R Z4805 u12 12) u76 76),Z1222,Z1222⟩,⟨(R u71 Z2007 71),Z5610,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6866,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u93 Z631 93),Z4084,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u84 Z1425 84),(R (R Z4897 u12 12) u76 76),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 Z2280 108),(R Z5738 u102 102),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R Z3258 u125 125),(R Z7020 u116 116),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u65 Z845 65),Z4431,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1641,Z5241,Z1641,Z1641⟩,⟨Z2482,Z5871,Z2482,Z2482⟩,⟨Z3469,(R Z7217 u28 28),Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,(R Z7254 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),Z4455,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1655 u80 80),(R Z5258 u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u108 Z2497 108),Z6010,(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨(R u84 Z186 84),Z3713,(R Z7671 u116 116),(R u84 Z186 84)⟩,⟨Z1056,Z4678,Z1056,Z1056⟩,⟨Z1824,Z5391,Z1824,Z1824⟩,⟨(R u54 Z2722 54),Z6761,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u71 Z364 71),Z3943,Z7834,(R u71 Z364 71)⟩,⟨(R u120 Z1228 120),(R (R Z4826 u12 12) u76 76),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u71 Z2018 71),Z5616,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),(R Z6872 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u93 Z641 93),Z4099,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u84 Z1438 84),Z4927,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),(R Z5745 u102 102),(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7026,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3547,Z7347,(R u65 Z23 65)⟩,⟨(R u84 Z901 84),(R Z4523 u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1703 65),(R Z5279 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2551 121),(R Z6226 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z269,Z3760,(R (R Z7739 u28 28) u116 116),Z269⟩,⟨Z1113,(R (R Z4736 u12 12) u76 76),Z1113,Z1113⟩,⟨Z1857,Z5448,Z1857,Z1857⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6804 u116 116),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4002 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z4845 u12 12) u76 76),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2074,(R Z5657 u102 102),Z2074,Z2074⟩,⟨(R u57 Z3029 57),Z6898,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z699 u80 80),(R Z4212 u102 102),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5005 u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2336,Z5778,Z2336,Z2336⟩,⟨Z3325,Z7088,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3611,(R Z7550 u116 116),(R u1 Z40 1)⟩,⟨(R Z940 u20 20),Z4568,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1752,Z5308,Z1752,Z1752⟩,⟨Z2613,Z6719,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z314 7),Z3821,(R (R Z7766 u28 28) u116 116),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),(R (R Z4772 u12 12) u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1919 u102 102),(R Z5475 u107 107),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 Z2853 120),Z6823,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨Z485,(R (R Z4023 u12 12) u76 76),Z485,Z485⟩,⟨Z1358,(R (R Z4863 u12 12) u76 76),Z1358,Z1358⟩,⟨(R u121 Z2128 121),Z5694,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6961 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4271 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1563,Z5042,Z1563,Z1563⟩,⟨Z2407,(R Z5807 u107 107),Z2407,Z2407⟩,⟨Z3376,(R (R Z7135 u28 28) u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z88,Z3656,(R Z7610 u116 116),Z88⟩,⟨(R u84 Z1004 84),(R Z4620 u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1787,(R Z5363 u102 102),Z1787,Z1787⟩,⟨Z2659,Z6742,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z331 71),Z3862,Z7802,(R u71 Z331 71)⟩,⟨(R Z1203 u20 20),(R (R (R Z4790 u12 12) u76 76) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1977,(R Z5598 u102 102),Z1977,Z1977⟩,⟨(R u120 Z2924 120),Z6851,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4055,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1385,(R (R Z4882 u12 12) u76 76),Z1385,Z1385⟩,⟨Z2202,(R (R Z5723 u102 102) u107 107),Z2202,Z2202⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6999 u28 28) u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u16 Z782 16),(R Z4334 u107 107),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u93 Z1595 93),Z5210,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2443,Z5846,Z2443,Z2443⟩,⟨Z3428,(R Z7161 u116 116),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3501,Z7265,(R u1 Z11 1)⟩,⟨Z873,(R Z4472 u102 102),Z873,Z873⟩,⟨Z1659,(R Z5262 u102 102),Z1659,Z1659⟩,⟨(R u57 Z2512 57),Z6038,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3722,Z7698,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1067 93),Z4688,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1831,Z5399,Z1831,Z1831⟩,⟨Z2757,Z6766,Z2757,Z2757⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z3976 u12 12) u76 76),(R Z7846 u116 116),(R Z386 u80 80)⟩,⟨(R u57 Z1245 57),(R (R Z4830 u12 12) u76 76),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2023 71),(R Z5621 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),Z6884,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u16 Z653 16),Z4106,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u93 Z1476 93),(R Z4941 u102 102),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2295,(R Z5752 u102 102),Z2295,Z2295⟩,⟨(R u126 Z3302 126),(R Z7036 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3563,Z7372,(R u65 Z28 65)⟩,⟨(R u84 Z905 84),(R Z4539 u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1720,Z5285,Z1720,Z1720⟩,⟨(R u54 Z2567 54),(R Z6394 u116 116),(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨Z290,Z3776,(R Z7745 u28 28),Z290⟩,⟨(R Z1126 u118 118),(R (R Z4741 u12 12) u76 76),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1871,(R Z5456 u102 102),Z1871,Z1871⟩,⟨Z2836,Z6809,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4007 u12 12) u76 76) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1317,(R (R (R (R Z4850 u12 12) u76 76) u102 102) u107 107),Z1317,Z1317⟩,⟨Z2083,(R Z5662 u102 102),Z2083,Z2083⟩,⟨(R u57 Z3033 57),Z6910,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z703,Z4227,Z703,Z703⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5010 u102 102),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R Z2346 u125 125),(R Z5790 u107 107),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3337,(R Z7097 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,(R Z7578 u28 28),(R u1 Z44 1)⟩,⟨(R u84 Z947 84),Z4583,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1759 u102 102),Z5320,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2625,Z6724,Z2625,Z2625⟩⟩,⟨⟨(R u71 Z318 71),Z3825,(R Z7774 u116 116),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),(R (R Z4776 u12 12) u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1923,Z5483,Z1923,Z1923⟩,⟨(R u120 Z2857 120),Z6833,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4027 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1368,(R (R (R Z4868 u12 12) u76 76) u107 107),Z1368,Z1368⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5708 u102 102) u107 107),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R Z3119 u116 116),(R Z6969 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u71 Z748 71),Z4283,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u93 Z1580 93),Z5052,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2417,Z5817,Z2417,Z2417⟩,⟨Z3384,Z7145,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3666,(R Z7616 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1013 84),Z4628,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1794,(R Z5367 u102 102),Z1794,Z1794⟩,⟨(R Z2663 u116 116),Z6747,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),Z3868,(R Z7810 u116 116),(R u7 Z335 7)⟩,⟨(R u84 Z1209 84),(R (R Z4794 u12 12) u76 76),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1987 7),(R Z5602 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6856,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨Z599,Z4071,Z599,Z599⟩,⟨Z1389,(R (R Z4888 u12 12) u76 76),Z1389,Z1389⟩,⟨Z2208,(R Z5728 u102 102),Z2208,Z2208⟩,⟨Z3244,Z7009,Z3244,Z3244⟩⟩,⟨⟨(R u1 Z817 1),Z4348,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1606,Z5215,Z1606,Z1606⟩,⟨Z2451,Z5853,Z2451,Z2451⟩,⟨Z3445,(R Z7172 u116 116),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3517,Z7273,(R u1 Z15 1)⟩,⟨(R Z887 u20 20),Z4498,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1675 1),(R Z5267 u102 102),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2535 121),Z6126,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3739,Z7713,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,Z4704,Z1079,Z1079⟩,⟨(R Z1840 u44 44),Z5406,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6771,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z3986 u12 12) u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1270 121),(R (R Z4834 u12 12) u76 76),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2052,Z5634,Z2052,Z2052⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6889,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4116,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u93 Z1484 93),Z4962,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5766,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u126 Z3306 126),Z7056,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3570,(R Z7491 u28 28),(R u65 Z32 65)⟩,⟨Z909,(R Z4548 u102 102),Z909,Z909⟩,⟨Z1729,Z5292,Z1729,Z1729⟩,⟨Z2576,Z6618,Z2576,Z2576⟩⟩,⟨⟨(R Z297 u102 102),Z3799,(R Z7751 u28 28),(R Z297 u102 102)⟩,⟨(R u7 Z1132 7),(R (R Z4745 u12 12) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1893,(R Z5460 u102 102),Z1893,Z1893⟩,⟨Z2843,Z6813,Z2843,Z2843⟩⟩,⟨⟨Z459,(R (R Z4012 u12 12) u76 76),Z459,Z459⟩,⟨Z1328,(R (R (R Z4854 u12 12) u76 76) u102 102),Z1328,Z1328⟩,⟨(R u57 Z2095 57),(R Z5673 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3048 121),(R Z6922 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4240,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R u126 Z1544 126),Z5015,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2384 126),(R Z5797 u107 107),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3352,(R Z7116 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R Z7591 u28 28),(R u65 Z64 65)⟩,⟨Z958,(R Z4595 u107 107),Z958,Z958⟩,⟨(R Z1763 u102 102),Z5342,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2634,Z6731,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z322 71),Z3837,Z7781,(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R (R Z4780 u12 12) u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u54 Z1930 54),Z5495,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2862,(R Z6842 u28 28),Z2862,Z2862⟩⟩,⟨⟨Z493,(R (R Z4032 u12 12) u76 76),Z493,Z493⟩,⟨Z1373,(R (R (R Z4872 u12 12) u76 76) u107 107),Z1373,Z1373⟩,⟨(R u108 Z2163 108),(R Z5712 u102 102),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u126 Z3205 126),Z6976,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u16 Z762 16),Z4311,(R u16 Z762 16),(R u16 Z762 16)⟩,⟨Z1585,Z5198,Z1585,Z1585⟩,⟨Z2425,Z5823,Z2425,Z2425⟩,⟨Z3390,(R Z7150 u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3689,(R Z7630 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4647,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1814,Z5376,Z1814,Z1814⟩,⟨Z2669,Z6752,Z2669,Z2669⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z3882,(R Z7821 u116 116),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u84 Z1219 84),(R (R Z4801 u12 12) u76 76),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1995 7),(R Z5607 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),(R Z6861 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4080 u102 102),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1393,(R (R Z4893 u12 12) u76 76),Z1393,Z1393⟩,⟨(R Z2213 u44 44),(R Z5734 u102 102),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3255,Z7016,Z3255,Z3255⟩⟩,⟨⟨(R u1 Z827 1),Z4423,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1634,(R Z5236 u102 102),Z1634,Z1634⟩,⟨(R u16 Z2463 16),Z5859,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3452,Z7181,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3524,(R Z7285 u116 116),(R u65 Z19 65)⟩,⟨(R u84 Z894 84),(R Z4514 u102 102),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1695 65),Z5273,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2544 121),Z6158,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z261,Z3756,(R Z7733 u28 28),Z261⟩,⟨Z1103,Z4719,Z1103,Z1103⟩,⟨(R u108 Z1849 108),Z5433,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2771 u125 125),(R Z6777 u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z3992 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z4840 u12 12) u76 76) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2061,Z5648,Z2061,Z2061⟩,⟨(R u57 Z3019 57),Z6893,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z686,Z4204,Z686,Z686⟩,⟨(R (R u93 Z1495 93) u125 125),Z4996,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2325,Z5773,Z2325,Z2325⟩,⟨Z3320,Z7062,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3577,Z7543,(R u1 Z36 1)⟩,⟨Z928,(R Z4555 u107 107),Z928,Z928⟩,⟨Z1736,Z5301,Z1736,Z1736⟩,⟨(R (R Z2607 u116 116) u118 118),Z6714,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z305 7),Z3806,(R (R Z7757 u28 28) u116 116),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),(R (R Z4750 u12 12) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1908,Z5467,Z1908,Z1908⟩,⟨(R Z2849 u56 56),Z6818,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z473,(R (R Z4018 u12 12) u76 76),Z473,Z473⟩,⟨Z1338,(R (R (R Z4859 u12 12) u76 76) u107 107),Z1338,Z1338⟩,⟨(R u121 Z2115 121),Z5681,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3069 u107 107),Z6927,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u7 Z719 7),Z4255,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1558,(R Z5025 u107 107),Z1558,Z1558⟩,⟨(R Z2396 u102 102),(R Z5802 u107 107),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3359,(R Z7130 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3647,(R Z7596 u28 28),(R u65 Z68 65)⟩,⟨(R u84 Z998 84),(R Z4602 u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1770,(R Z5354 u107 107),Z1770,Z1770⟩,⟨Z2655,Z6736,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z327 71),Z3858,Z7797,(R u71 Z327 71)⟩,⟨Z1177,(R (R Z4786 u12 12) u76 76),Z1177,Z1177⟩,⟨Z1937,Z5504,Z1937,Z1937⟩,⟨Z2877,(R Z6847 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4043 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1377,(R (R Z4877 u12 12) u76 76),Z1377,Z1377⟩,⟨(R u108 Z2175 108),(R (R Z5718 u102 102) u107 107),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3211,Z6981,Z3211,Z3211⟩⟩,⟨⟨(R u16 Z774 16),Z4322,(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R u93 Z1590 93),Z5202,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2431,Z5831,Z2431,Z2431⟩,⟨Z3422,Z7155,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3696,(R (R Z7650 u28 28) u116 116),(R Z164 u20 20)⟩,⟨Z1046,Z4666,Z1046,Z1046⟩,⟨Z1818,(R Z5384 u107 107),Z1818,Z1818⟩,⟨(R (R Z2689 u20 20) u56 56),Z6756,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z3886,Z7826,(R u16 (R u7 Z343 7) 16)⟩,⟨(R u120 Z1223 120),(R (R Z4806 u12 12) u76 76),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u71 Z2010 71),Z5611,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2949 121),(R Z6867 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z632,(R Z4086 u107 107),Z632,Z632⟩,⟨Z1427,(R (R Z4899 u12 12) u76 76),Z1427,Z1427⟩,⟨(R u108 Z2282 108),(R Z5739 u102 102),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R Z3259 u125 125),Z7021,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u65 Z847 65),Z4439,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1643,Z5243,Z1643,Z1643⟩,⟨(R u108 Z2485 108),Z5958,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3470,Z7224,Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3491,(R (R Z7255 u28 28) u116 116),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),Z4464,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1656 u80 80),(R (R Z5259 u102 102) u107 107),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2504 u80 80),Z6018,(R Z2504 u80 80),(R Z2504 u80 80)⟩⟩,⟨⟨(R Z189 u76 76),Z3715,(R Z7676 u116 116),(R Z189 u76 76)⟩,⟨(R u93 Z1058 93),Z4679,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1825,Z5392,Z1825,Z1825⟩,⟨(R u54 Z2729 54),(R Z6762 u116 116),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z3973 u12 12) u76 76),(R Z7835 u116 116),(R u71 Z366 71)⟩,⟨Z1235,(R (R (R Z4827 u12 12) u76 76) u102 102),Z1235,Z1235⟩,⟨(R u71 Z2019 71),(R Z5617 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),Z6875,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u93 Z644 93),Z4100,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1443 u76 76),(R Z4928 u107 107),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u108 (R (R Z2292 u76 76) u107 107) 108),(R Z5746 u102 102),(R u108 (R (R Z2292 u76 76) u107 107) 108),(R u108 (R (R Z2292 u76 76) u107 107) 108)⟩,⟨(R u126 Z3293 126),(R Z7029 u116 116),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3548,(R (R Z7360 u28 28) u116 116),(R u65 Z25 65)⟩,⟨(R u84 Z902 84),(R Z4527 u102 102),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1704 65),(R Z5280 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2556,Z6246,Z2556,Z2556⟩⟩,⟨⟨Z270,Z3762,(R Z7740 u28 28),Z270⟩,⟨Z1114,(R (R Z4738 u12 12) u76 76),Z1114,Z1114⟩,⟨(R u108 Z1859 108),Z5450,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6806,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4003 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z4847 u12 12) u76 76),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u120 Z2075 120),(R Z5658 u102 102),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z3030 57),(R Z6899 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z700 u80 80),Z4215,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5006 u102 102),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2342 u125 125),Z5784,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3326,Z7089,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,(R Z7559 u116 116),(R u1 Z41 1)⟩,⟨(R Z941 u20 20),Z4570,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1753,Z5309,Z1753,Z1753⟩,⟨Z2619,Z6720,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z315 7),Z3822,(R Z7767 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z4773 u12 12) u76 76) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1920 u102 102),(R Z5476 u107 107),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u120 Z2854 120),Z6826,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z486,(R (R Z4024 u12 12) u76 76),Z486,Z486⟩,⟨(R Z1363 u28 28),(R (R Z4864 u12 12) u76 76),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2131 u107 107),Z5696,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6964,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z4275,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1574 u29 29),Z5043,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2409,(R Z5810 u107 107),Z2409,Z2409⟩,⟨Z3378,Z7137,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3661,Z7612,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1007 84),Z4623,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1788,(R (R Z5364 u102 102) u107 107),Z1788,Z1788⟩,⟨(R Z2660 u116 116),Z6743,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),Z3863,Z7803,(R u71 Z332 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z4791 u12 12) u76 76),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u7 Z1981 7),(R (R Z5599 u102 102) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),Z6853,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4059,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1386,(R (R Z4883 u12 12) u76 76),Z1386,Z1386⟩,⟨Z2204,(R (R Z5724 u102 102) u107 107),Z2204,Z2204⟩,⟨(R (R Z3234 u61 61) u64 64),Z7002,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u16 (R Z783 u12 12) 16),(R Z4335 u107 107),(R u16 (R Z783 u12 12) 16),(R u16 (R Z783 u12 12) 16)⟩,⟨Z1597,(R Z5211 u102 102),Z1597,Z1597⟩,⟨(R Z2448 u107 107),Z5848,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3430,Z7162,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3503,Z7267,(R u1 Z12 1)⟩,⟨Z881,(R Z4478 u107 107),Z881,Z881⟩,⟨(R u1 Z1663 1),(R Z5263 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),Z6054,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3733,Z7705,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1072,Z4691,Z1072,Z1072⟩,⟨Z1834,Z5402,Z1834,Z1834⟩,⟨Z2758,Z6767,Z2758,Z2758⟩⟩,⟨⟨Z387,(R (R Z3982 u12 12) u76 76),(R Z7848 u116 116),Z387⟩,⟨(R u57 Z1250 57),(R (R Z4831 u12 12) u76 76),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2030,Z5625,Z2030,Z2030⟩,⟨(R u121 Z2963 121),Z6885,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u16 Z654 16),Z4107,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u93 Z1478 93),Z4948,(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨Z2310,(R Z5755 u107 107),Z2310,Z2310⟩,⟨(R u126 Z3303 126),Z7046,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3564,(R Z7375 u116 116),(R u65 Z29 65)⟩,⟨(R u84 Z906 84),(R Z4540 u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1723,Z5286,Z1723,Z1723⟩,⟨Z2570,(R Z6410 u28 28),Z2570,Z2570⟩⟩,⟨⟨Z294,Z3789,(R (R Z7746 u28 28) u116 116),Z294⟩,⟨(R Z1127 u118 118),(R (R (R Z4742 u12 12) u76 76) u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1873,(R Z5457 u102 102),Z1873,Z1873⟩,⟨Z2838,Z6810,Z2838,Z2838⟩⟩,⟨⟨Z436,(R (R (R Z4008 u12 12) u76 76) u102 102),Z436,Z436⟩,⟨Z1322,(R (R (R Z4851 u12 12) u76 76) u102 102),Z1322,Z1322⟩,⟨(R u57 Z2086 57),Z5666,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),(R Z6915 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z704 u80 80),Z4231,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u126 Z1539 126),(R Z5011 u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2347 u125 125),(R Z5791 u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3339,(R Z7105 u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R Z7588 u28 28),(R u1 Z45 1)⟩,⟨(R u84 Z948 84),Z4584,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1760 u102 102),Z5322,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2626,Z6725,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z319 71),Z3830,Z7777,(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),(R (R Z4777 u12 12) u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1925,Z5488,Z1925,Z1925⟩,⟨(R u120 Z2858 120),(R Z6839 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4028 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1369,(R (R (R Z4869 u12 12) u76 76) u107 107),Z1369,Z1369⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5709 u102 102),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 Z3200 126),Z6970,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4291,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u93 Z1581 93),Z5053,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2418,Z5818,Z2418,Z2418⟩,⟨Z3385,Z7146,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3668,(R Z7621 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4635,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1797,(R Z5368 u102 102),Z1797,Z1797⟩,⟨(R Z2664 u116 116),Z6748,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z3875,(R Z7815 u116 116),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u120 Z1212 120),(R (R Z4795 u12 12) u76 76),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u7 Z1990 7),(R Z5603 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z6857,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4077 u102 102),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1390,(R (R Z4889 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2209,(R Z5730 u102 102),Z2209,Z2209⟩,⟨Z3245,Z7010,Z3245,Z3245⟩⟩,⟨⟨(R u1 Z821 1),Z4350,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u16 Z1614 16),Z5216,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R Z2452 u107 107),Z5855,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3446,Z7175,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3519,Z7275,(R u1 Z16 1)⟩,⟨(R Z888 u20 20),Z4506,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1689 65),Z5269,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2538 121),(R Z6130 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3741,Z7715,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,Z4708,Z1082,Z1082⟩,⟨Z1845,Z5407,Z1845,Z1845⟩,⟨(R (R Z2767 u118 118) u125 125),Z6772,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z3988 u12 12) u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1271 121),(R (R Z4837 u12 12) u76 76),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2053 u56 56),Z5638,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6890,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z683,Z4191,Z683,Z683⟩,⟨(R u93 Z1485 93),(R Z4980 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5768,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3317,(R Z7058 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3572,(R (R Z7529 u28 28) u116 116),(R u65 Z33 65)⟩,⟨Z910,(R Z4551 u102 102),Z910,Z910⟩,⟨Z1732,Z5294,Z1732,Z1732⟩,⟨(R u54 Z2579 54),Z6642,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R Z298 u102 102),Z3800,(R (R Z7752 u28 28) u116 116),(R Z298 u102 102)⟩,⟨(R u7 Z1135 7),(R (R Z4746 u12 12) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1894,(R Z5462 u102 102),Z1894,Z1894⟩,⟨(R Z2846 u56 56),Z6815,(R Z2846 u56 56),(R Z2846 u56 56)⟩⟩,⟨⟨Z460,(R (R (R Z4014 u12 12) u76 76) u107 107),Z460,Z460⟩,⟨Z1331,(R (R (R Z4855 u12 12) u76 76) u102 102),Z1331,Z1331⟩,⟨(R u57 Z2097 57),(R Z5674 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3055 121),Z6924,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4246,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R u126 Z1545 126),Z5017,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2386 126),(R Z5798 u107 107),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3353,(R Z7118 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,(R Z7592 u28 28),(R u65 Z65 65)⟩,⟨Z961,(R Z4596 u107 107),Z961,Z961⟩,⟨(R Z1764 u102 102),Z5344,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2637,Z6732,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z324 71),Z3840,(R Z7789 u116 116),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),(R (R Z4782 u12 12) u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1931,Z5497,Z1931,Z1931⟩,⟨Z2865,(R Z6843 u28 28),Z2865,Z2865⟩⟩,⟨⟨Z509,(R (R Z4034 u12 12) u76 76),Z509,Z509⟩,⟨Z1374,(R (R (R Z4874 u12 12) u76 76) u107 107),Z1374,Z1374⟩,⟨(R u108 Z2164 108),(R Z5713 u102 102),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3206 126),Z6977,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u16 Z768 16),Z4318,(R u16 Z768 16),(R u16 Z768 16)⟩,⟨Z1586,(R Z5199 u107 107),Z1586,Z1586⟩,⟨Z2427,Z5824,Z2427,Z2427⟩,⟨Z3412,Z7151,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z141,Z3690,Z7631,Z141⟩,⟨(R (R u84 Z1022 84) u116 116),Z4651,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1815 u107 107),Z5380,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2674,Z6753,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z340 7),Z3883,Z7822,(R u7 Z340 7)⟩,⟨(R u84 Z1220 84),(R (R (R Z4802 u12 12) u76 76) u102 102),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1996 7),(R Z5608 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),Z6863,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u93 Z628 93),Z4082,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1421,(R (R Z4894 u12 12) u76 76),Z1421,Z1421⟩,⟨(R Z2214 u44 44),(R Z5736 u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3256,Z7017,Z3256,Z3256⟩⟩,⟨⟨(R u65 Z840 65),(R Z4425 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1637,Z5237,Z1637,Z1637⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5864,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3454,Z7185,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3525,(R Z7290 u116 116),(R u65 Z20 65)⟩,⟨Z895,(R Z4515 u102 102),Z895,Z895⟩,⟨(R u65 Z1698 65),Z5275,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),Z6166,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z263,Z3757,(R Z7734 u28 28),Z263⟩,⟨Z1105,Z4732,Z1105,Z1105⟩,⟨Z1851,(R Z5434 u107 107),Z1851,Z1851⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6799,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z3998 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z4841 u12 12) u76 76),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u120 Z2062 120),Z5649,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3020 57),Z6894,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z687,Z4206,Z687,Z687⟩,⟨(R (R u93 Z1496 93) u125 125),Z4998,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2330,Z5774,Z2330,Z2330⟩,⟨Z3321,Z7063,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3579,(R Z7544 u116 116),(R u1 Z37 1)⟩,⟨Z932,Z4558,Z932,Z932⟩,⟨Z1740,Z5302,Z1740,Z1740⟩,⟨(R (R Z2608 u116 116) u118 118),Z6715,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z306 7),Z3808,(R Z7760 u28 28),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),(R (R Z4768 u12 12) u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1909,Z5468,Z1909,Z1909⟩,⟨(R Z2850 u56 56),(R Z6819 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z476,(R (R Z4019 u12 12) u76 76),Z476,Z476⟩,⟨Z1339,(R (R Z4860 u12 12) u76 76),Z1339,Z1339⟩,⟨(R u121 Z2117 121),Z5686,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,(R Z6930 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z720 7),Z4263,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1559,(R Z5028 u107 107),Z1559,Z1559⟩,⟨Z2401,(R Z5803 u107 107),Z2401,Z2401⟩,⟨Z3372,(R Z7131 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,Z7598,(R u65 Z69 65)⟩,⟨(R u84 Z999 84),(R Z4607 u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1773,Z5355,Z1773,Z1773⟩,⟨Z2656,(R Z6738 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z328 71),Z3859,Z7798,(R u71 Z328 71)⟩,⟨Z1182,(R (R Z4787 u12 12) u76 76),Z1182,Z1182⟩,⟨(R u54 Z1940 54),Z5505,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u120 Z2912 120),Z6848,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨Z519,(R (R Z4044 u12 12) u76 76),Z519,Z519⟩,⟨Z1378,(R (R Z4878 u12 12) u76 76),Z1378,Z1378⟩,⟨(R u108 Z2177 108),(R (R Z5719 u102 102) u107 107),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3230,Z6986,Z3230,Z3230⟩⟩,⟨⟨(R u16 Z778 16),(R Z4327 u102 102),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1591 93),Z5204,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2435,Z5837,Z2435,Z2435⟩,⟨Z3424,(R Z7156 u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3707,Z7660,(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1049 u29 29),Z4668,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1819,(R Z5385 u107 107),Z1819,Z1819⟩,⟨(R (R Z2691 u20 20) u56 56),Z6757,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z3895 u12 12) u76 76),(R Z7830 u116 116),(R u7 Z344 7)⟩,⟨(R u120 Z1224 120),(R (R Z4807 u12 12) u76 76),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u71 Z2012 71),Z5612,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2951 121),Z6868,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4087 u107 107),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u84 Z1429 84),(R (R Z4900 u12 12) u76 76),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 Z2285 108),(R Z5741 u102 102),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R Z3260 u125 125),Z7022,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u65 Z849 65),Z4443,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1650,(R Z5247 u102 102),Z1650,Z1650⟩,⟨(R u108 Z2486 108),Z5962,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3471,(R Z7246 u116 116),Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3498,Z7258,(R u1 Z6 1)⟩,⟨Z859,Z4467,Z859,Z859⟩,⟨(R Z1657 u80 80),(R Z5260 u102 102),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2507,(R Z6022 u116 116),Z2507,Z2507⟩⟩,⟨⟨Z194,Z3716,(R Z7690 u28 28),Z194⟩,⟨(R u93 Z1060 93),Z4686,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1828,Z5395,Z1828,Z1828⟩,⟨Z2735,Z6763,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z3974 u12 12) u76 76),(R Z7840 u116 116),(R u71 Z367 71)⟩,⟨(R u57 Z1239 57),(R (R Z4828 u12 12) u76 76),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2021 71),(R Z5618 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2957 121),(R Z6876 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z647,Z4102,Z647,Z647⟩,⟨(R u93 Z1474 93),Z4931,(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),(R Z5748 u102 102),(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,⟨(R u126 Z3294 126),(R Z7034 u116 116),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3550,Z7364,(R u65 Z26 65)⟩,⟨(R u84 Z903 84),(R Z4531 u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1706,(R Z5281 u107 107),Z1706,Z1706⟩,⟨Z2560,Z6270,Z2560,Z2560⟩⟩,⟨⟨Z271,Z3763,(R Z7741 u28 28),Z271⟩,⟨(R Z1124 u118 118),(R (R Z4739 u12 12) u76 76),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u108 Z1862 108),(R Z5454 u102 102),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6807,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4004 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z4848 u12 12) u76 76),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u120 Z2076 120),(R Z5659 u102 102),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z3031 57),Z6900,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z701 u80 80),(R Z4218 u107 107),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5007 u102 102),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R Z2344 u125 125),Z5785,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3328,Z7090,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,(R Z7564 u116 116),(R u1 Z42 1)⟩,⟨(R Z942 u20 20),Z4575,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1754,Z5312,Z1754,Z1754⟩,⟨Z2620,Z6722,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z316 7),Z3823,(R (R Z7768 u28 28) u116 116),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),(R (R Z4774 u12 12) u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1921 u102 102),(R Z5480 u107 107),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u120 Z2855 120),(R Z6827 u116 116),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4025 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1364 u28 28),(R (R Z4866 u12 12) u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2136,Z5697,Z2136,Z2136⟩,⟨(R u108 Z3107 108),Z6965,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4278 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1577 u29 29),Z5046,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2411,(R Z5812 u107 107),Z2411,Z2411⟩,⟨Z3380,Z7138,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3663,Z7613,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1008 84),Z4625,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1790,(R Z5365 u102 102),Z1790,Z1790⟩,⟨(R Z2661 u116 116),Z6745,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z333 71),Z3864,(R Z7806 u116 116),(R u71 Z333 71)⟩,⟨(R Z1206 u56 56),(R (R Z4792 u12 12) u76 76),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u7 Z1984 7),(R Z5600 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z6854 u116 116),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4062,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1387,(R (R Z4884 u12 12) u76 76),Z1387,Z1387⟩,⟨Z2206,(R Z5725 u102 102),Z2206,Z2206⟩,⟨Z3242,Z7003,Z3242,Z3242⟩⟩,⟨⟨Z811,Z4339,Z811,Z811⟩,⟨Z1598,Z5212,Z1598,Z1598⟩,⟨(R Z2449 u107 107),Z5849,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3441,(R Z7165 u116 116),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3505,(R Z7270 u116 116),(R u1 Z13 1)⟩,⟨Z882,Z4490,Z882,Z882⟩,⟨(R u1 Z1666 1),(R Z5264 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2521 57),Z6074,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3735,Z7707,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,Z4692,Z1076,Z1076⟩,⟨Z1837,Z5403,Z1837,Z1837⟩,⟨Z2761,Z6768,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z3983 u12 12) u76 76),(R Z7852 u116 116),(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),(R (R Z4832 u12 12) u76 76),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2032,Z5626,Z2032,Z2032⟩,⟨(R (R u121 Z2964 121) u125 125),Z6887,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z657,Z4108,Z657,Z657⟩,⟨(R u93 Z1479 93),(R Z4955 u102 102),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5759 u107 107),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7051 u116 116),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3566,Z7378,(R u65 Z30 65)⟩,⟨Z907,(R Z4546 u102 102),Z907,Z907⟩,⟨Z1724,Z5288,Z1724,Z1724⟩,⟨(R u54 Z2572 54),(R Z6542 u28 28),(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R Z295 u102 102),Z3793,(R Z7748 u28 28),(R Z295 u102 102)⟩,⟨(R Z1128 u118 118),(R (R Z4743 u12 12) u76 76),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1879,(R Z5458 u102 102),Z1879,Z1879⟩,⟨Z2839,Z6811,Z2839,Z2839⟩⟩,⟨⟨Z440,(R (R Z4010 u12 12) u76 76),Z440,Z440⟩,⟨Z1325,(R (R (R Z4852 u12 12) u76 76) u102 102),Z1325,Z1325⟩,⟨(R u57 Z2089 57),Z5670,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3045 121),Z6919,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z705,Z4232,Z705,Z705⟩,⟨(R u126 Z1541 126),(R Z5012 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2377 126),(R Z5794 u107 107),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3341,Z7111,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R Z7589 u28 28),(R u65 Z62 65)⟩,⟨(R u84 Z950 84),(R Z4592 u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1761 u102 102),Z5326,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2629,Z6728,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z320 71),Z3833,Z7779,(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R (R Z4778 u12 12) u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u54 Z1927 54),Z5489,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u120 Z2859 120),(R Z6840 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z491,(R (R Z4030 u12 12) u76 76),Z491,Z491⟩,⟨Z1370,(R (R (R Z4870 u12 12) u76 76) u107 107),Z1370,Z1370⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5710 u102 102),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3202 126),Z6973,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4307,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u93 Z1582 93),Z5196,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2420,Z5819,Z2420,Z2420⟩,⟨Z3386,Z7147,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3670,Z7622,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4643,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1803,(R Z5369 u102 102),Z1803,Z1803⟩,⟨Z2665,Z6750,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z337 7),Z3880,Z7818,(R u7 Z337 7)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z4797 u12 12) u76 76),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u7 Z1992 7),(R Z5604 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),Z6858,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z621,(R Z4078 u102 102),Z621,Z621⟩,⟨Z1391,(R (R Z4890 u12 12) u76 76),Z1391,Z1391⟩,⟨(R Z2210 u44 44),(R Z5732 u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3246,Z7011,Z3246,Z3246⟩⟩,⟨⟨(R u1 Z823 1),Z4364,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5218,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2453 u107 107),Z5856,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3449,(R Z7178 u28 28),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3521,(R Z7276 u116 116),(R u1 Z17 1)⟩,⟨(R u84 Z891 84),Z4508,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1692 65),Z5270,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),Z6134,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3753,(R Z7716 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,Z4715,Z1088,Z1088⟩,⟨(R u108 Z1846 108),Z5411,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6774,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z3990 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R (R Z4838 u12 12) u76 76) u102 102),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2054 u56 56),Z5639,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6891 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z684,Z4195,Z684,Z684⟩,⟨(R u93 Z1487 93),Z4987,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2321 u61 61),Z5770,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3318,Z7060,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3574,Z7539,(R u65 Z34 65)⟩,⟨Z915,(R Z4552 u102 102),Z915,Z915⟩,⟨Z1734,Z5298,Z1734,Z1734⟩,⟨(R Z2584 u58 58),(R Z6646 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z302 7),Z3803,(R Z7753 u28 28),(R u7 Z302 7)⟩,⟨(R u7 Z1137 7),(R (R Z4747 u12 12) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1895,(R Z5463 u102 102),Z1895,Z1895⟩,⟨(R Z2847 u56 56),(R Z6816 u116 116),(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4015 u12 12) u76 76) u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1336,(R (R (R Z4857 u12 12) u76 76) u102 102),Z1336,Z1336⟩,⟨(R u57 Z2099 57),(R Z5679 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3057 121),Z6925,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4247,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R u126 Z1546 126),(R Z5021 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2390 126),(R Z5800 u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3355,(R Z7128 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,(R Z7594 u28 28),(R u65 Z66 65)⟩,⟨Z969,(R Z4598 u107 107),Z969,Z969⟩,⟨Z1765,Z5348,Z1765,Z1765⟩,⟨Z2651,Z6734,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z325 71),Z3841,(R Z7794 u116 116),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R (R Z4783 u12 12) u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u54 Z1934 54),Z5498,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2866,(R Z6845 u28 28),Z2866,Z2866⟩⟩,⟨⟨Z512,(R (R Z4036 u12 12) u76 76),Z512,Z512⟩,⟨Z1375,(R (R (R Z4875 u12 12) u76 76) u107 107),Z1375,Z1375⟩,⟨(R u108 Z2166 108),(R Z5715 u102 102),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3209 126),Z6979,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u16 Z772 16),Z4319,(R u16 Z772 16),(R u16 Z772 16)⟩,⟨Z1588,Z5200,Z1588,Z1588⟩,⟨Z2429,Z5826,Z2429,Z2429⟩,⟨Z3413,Z7152,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3691,Z7636,(R (R Z162 u12 12) u20 20)⟩,⟨Z1023,Z4654,Z1023,Z1023⟩,⟨(R Z1816 u107 107),(R Z5382 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2680,(R Z6754 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z341 7),Z3884,Z7824,(R u7 Z341 7)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R Z4803 u12 12) u76 76),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u7 Z1997 7),Z5609,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2947 57),Z6864,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z629,Z4083,Z629,Z629⟩,⟨(R u84 Z1422 84),(R (R Z4896 u12 12) u76 76),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 Z2279 108),(R Z5737 u102 102),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3257,Z7019,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z843 65),(R Z4427 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1639,Z5240,Z1639,Z1639⟩,⟨(R u108 Z2481 108),Z5868,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3458,(R Z7213 u116 116),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R Z7322 u28 28),(R u65 Z21 65)⟩,⟨Z897,(R Z4516 u102 102),Z897,Z897⟩,⟨(R u65 Z1700 65),(R Z5277 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),Z6202,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z267,Z3758,(R Z7736 u28 28),Z267⟩,⟨Z1107,(R (R Z4734 u12 12) u76 76),Z1107,Z1107⟩,⟨(R u108 Z1853 108),Z5437,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6800,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z3999 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z4843 u12 12) u76 76),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u120 Z2064 120),(R Z5653 u102 102),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3021 57),Z6895,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z695,(R Z4209 u102 102),Z695,Z695⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5002 u102 102),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2332,Z5775,Z2332,Z2332⟩,⟨Z3322,(R Z7066 u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3606,Z7547,(R u1 Z38 1)⟩,⟨Z935,Z4559,Z935,Z935⟩,⟨Z1741,Z5303,Z1741,Z1741⟩,⟨(R Z2611 u118 118),Z6717,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z308 7),Z3809,(R (R Z7761 u28 28) u116 116),(R u7 Z308 7)⟩,⟨(R u7 Z1145 7),(R (R Z4769 u12 12) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1911,Z5471,Z1911,Z1911⟩,⟨Z2851,Z6821,Z2851,Z2851⟩⟩,⟨⟨Z483,(R (R Z4020 u12 12) u76 76),Z483,Z483⟩,⟨Z1340,(R (R Z4861 u12 12) u76 76),Z1340,Z1340⟩,⟨(R u121 Z2119 121),Z5692,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6952,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4264,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1560,Z5030,Z1560,Z1560⟩,⟨Z2402,(R Z5805 u107 107),Z2402,Z2402⟩,⟨Z3373,(R Z7132 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R Z7603 u116 116),(R u65 Z70 65)⟩,⟨(R u84 Z1001 84),(R Z4616 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1779,Z5357,Z1779,Z1779⟩,⟨Z2657,Z6740,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z329 71),Z3860,Z7800,(R u71 Z329 71)⟩,⟨Z1184,(R (R (R Z4788 u12 12) u76 76) u102 102),Z1184,Z1184⟩,⟨(R u54 Z1943 54),(R Z5587 u102 102),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u120 Z2913 120),Z6849,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z531,(R (R Z4046 u12 12) u76 76),Z531,Z531⟩,⟨Z1379,(R (R Z4879 u12 12) u76 76),Z1379,Z1379⟩,⟨Z2187,(R (R Z5720 u102 102) u107 107),Z2187,Z2187⟩,⟨Z3231,(R Z6992 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u16 (R Z779 u12 12) 16),Z4330,(R u16 (R Z779 u12 12) 16),(R u16 (R Z779 u12 12) 16)⟩,⟨(R u93 Z1592 93),Z5206,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2437,Z5839,Z2437,Z2437⟩,⟨Z3425,Z7158,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3708,Z7668,(R (R Z166 u12 12) u20 20)⟩,⟨(R u93 Z1051 93),Z4676,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1821,(R Z5389 u107 107),Z1821,Z1821⟩,⟨(R (R Z2692 u20 20) u56 56),Z6758,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z361 71),Z3915,Z7831,(R u71 Z361 71)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R Z4808 u12 12) u76 76),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u71 Z2013 71),Z5613,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2952 121),Z6869,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u93 Z637 93),Z4091,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u84 Z1431 84),Z4922,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 (R Z2289 u107 107) 108),(R Z5742 u102 102),(R u108 (R Z2289 u107 107) 108),(R u108 (R Z2289 u107 107) 108)⟩,⟨(R Z3261 u125 125),Z7024,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u65 Z851 65),Z4447,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1653 u80 80),Z5250,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2488,(R Z5990 u28 28),Z2488,Z2488⟩,⟨Z3472,(R Z7250 u28 28),Z3472,Z3472⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39658 ok39658)
