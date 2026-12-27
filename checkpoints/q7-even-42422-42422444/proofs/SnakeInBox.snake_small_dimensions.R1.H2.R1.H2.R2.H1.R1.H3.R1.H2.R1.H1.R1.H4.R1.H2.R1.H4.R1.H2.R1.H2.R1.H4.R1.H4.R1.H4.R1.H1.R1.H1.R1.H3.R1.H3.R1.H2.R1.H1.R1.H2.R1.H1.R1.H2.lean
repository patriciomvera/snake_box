import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s30529 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12214919222) (lf 90117) (lf 90117)) (node (lf 15235063971) (lf 126457259802696) (lf 15235063971) (lf 15235063971)) (node (lf 13490495621) (lf 1080969471202000960) (lf 13490495621) (lf 13490495621)) (node (lf 1071983720075411622) (lf 909831588266197012) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 13490069641) (lf 94566456066059) (lf 13490069641) (lf 13490069641)) (node (lf 10994520702000933650442) (lf 85767007715356) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 981897982089117834) (lf 1117019159478976588) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9445818464107209818288) (lf 792721501253402656) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14026940553) (lf 125353386082380) (lf 14026940553) (lf 14026940553)) (node (lf 8855301943827497320592) (lf 8855446056262632734764) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14094467220) (lf 6493947543058389352456) (lf 14094467220) (lf 14094467220)) (node (lf 3383707) (lf 936857586492899398) (lf 3383707) (lf 3383707))) (node (node (lf 2214830107) (lf 125354795368476) (lf 2214830107) (lf 2214830107)) (node (lf 172627285393450) (lf 900819986133090358) (lf 172627285393450) (lf 172627285393450)) (node (lf 123710025162911) (lf 6051225687487578062860) (lf 123710025162911) (lf 123710025162911)) (lf 3350935))) (node (node (node (lf 1597573) (lf 15033171975) (lf 1597573) (lf 1597573)) (node (lf 15369281699) (lf 131955757547606) (lf 15369281699) (lf 15369281699)) (node (lf 118211393167559) (lf 9150620994035402981440) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040960227) (lf 7231916392896497319958) (lf 16040960227) (lf 16040960227))) (node (node (lf 6346382602072256233604) (lf 963870381587218443) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915460059301) (lf 8265042150715703230492) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449862223) (lf 1117010363788755030) (lf 7449862223) (lf 7449862223)) (node (lf 8121147479) (lf 7305676355290286866468) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 1008923973604081750) (lf 12013723795) (lf 12013723795)) (node (lf 169328347742228) (lf 1080962874132086836) (lf 169328347742228) (lf 169328347742228)) (node (lf 1108007568553951430) (lf 7453250292487068925960) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3162391) (lf 999913479236993104) (lf 3162391) (lf 3162391))) (node (node (lf 846763051944411276) (lf 100067638165556) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 105565935550622) (lf 8486511180285328752694) (lf 105565935550622) (lf 105565935550622)) (node (lf 6510288977) (lf 720652912099065868) (lf 6510288977) (lf 6510288977)) (lf 3244369))) (node (node (node (lf 4630585349) (lf 810733698323546123) (lf 4630585349) (lf 4630585349)) (node (lf 56628540203047) (lf 136354743648356) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852103) (lf 981894678385999944) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175177901) (lf 6493974574551758274586) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187979) (lf 123151745237003) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 8265123215508996046876) (lf 7449468967) (lf 7449468967)) (node (lf 101553310987325458780586000) (lf 8855473106447699329120) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 206716307161176) (lf 104464745431078) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1237015) (lf 1080983766665396314) (lf 1237015) (lf 1237015)) (node (lf 11437512780695877238806) (lf 1080962874132234292) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909905947) (lf 999903580008464392) (lf 52232909905947) (lf 52232909905947)) (lf 3260711)) (node (node (lf 12819095703) (lf 12214435894) (lf 12819095703) (lf 12819095703)) (node (lf 141300197744817) (lf 963880277192015930) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789603) (lf 104465953816588) (lf 15369789603) (lf 15369789603)) (lf 3162479))) (node (node (node (lf 73735) (lf 1035913685531148316) (lf 73735) (lf 73735)) (node (lf 11208532105) (lf 8043591149838238384156) (lf 11208532105) (lf 11208532105)) (node (lf 114912455614661) (lf 1117010363385823308) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080995317645164718) (lf 909831588668850202) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1140957193) (lf 109956263641099) (lf 1140957193) (lf 1140957193)) (node (lf 11215908654132681342992) (lf 1080949680932519964) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728595) (lf 6493884492663606050824) (lf 1728595) (lf 1728595)) (node (lf 17249018097) (lf 882809992380973104) (lf 17249018097) (lf 17249018097))) (node (node (lf 50031738724379) (lf 1080989262411497479) (lf 50031738724379) (lf 50031738724379)) (node (lf 7010591510958326464662) (lf 9150611980239078457396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794653) (lf 6051198665889813790732) (lf 794653) (lf 794653)) (lf 3326257)) (node (node (lf 123708011454609) (lf 16643981370) (lf 123708011454609) (lf 123708011454609)) (node (lf 5033746499) (lf 1117015860944044090) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 1071933684510818316) (lf 1892455) (lf 1892455)) (lf 3539321)))) (node (node (node (node (lf 548871) (lf 1138746) (lf 548871) (lf 548871)) (node (lf 12013887651) (lf 14362001484) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 8265123235300205346880) (lf 1630279) (lf 1630279)) (node (lf 7584145509) (lf 999880487445659668) (lf 7584145509) (lf 7584145509))) (node (node (lf 221195) (lf 900818890580885556) (lf 221195) (lf 221195)) (node (lf 783720904639398026) (lf 1080949679992553500) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388872717) (lf 136347898544204) (lf 44535388872717) (lf 44535388872717)) (node (lf 811059) (lf 999900283084193824) (lf 811059) (lf 811059))) (node (node (lf 7674638256168252833928) (lf 126450682920971) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959873587) (lf 1026915281496997932) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721031) (lf 7305631303900850290696) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260681) (lf 122058139484248) (lf 3260681) (lf 3260681))) (node (node (lf 2214830101) (lf 10470015004) (lf 2214830101) (lf 2214830101)) (node (lf 1414162721943142426) (lf 1008906378532192310) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8265145767599913156766) (lf 828747003226963980) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3522881))) (node (node (node (lf 1597575) (lf 15301640203) (lf 1597575) (lf 1597575)) (node (lf 12148121765) (lf 125358956118106) (lf 12148121765) (lf 12148121765)) (node (lf 127008023044291) (lf 1035937872303718472) (lf 127008023044291) (lf 127008023044291)) (node (lf 16040878251) (lf 101165136805910) (lf 16040878251) (lf 16040878251))) (node (node (lf 774704907278172292) (lf 1026920777309929483) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 6936768500368374268044) (lf 900805695837372444) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040730831) (lf 9150593986731289870426) (lf 16040730831) (lf 16040730831)) (node (lf 8523800631) (lf 104465954013220) (lf 8523800631) (lf 8523800631))) (node (node (lf 7748434236364146507923) (lf 1080981565829988363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 8412580087702768582708) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108007568553853078) (lf 7305703361494888349704) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3293463) (lf 936856480538820676) (lf 3293463) (lf 3293463))) (node (node (lf 2214846487) (lf 12080218164) (lf 2214846487) (lf 2214846487)) (node (lf 1581121) (lf 8855464076158700388406) (lf 1581121) (lf 1581121)) (node (lf 123710025113761) (lf 6272640659568023879692) (lf 123710025113761) (lf 123710025113761)) (lf 3342681))) (node (node (node (lf 9463472261) (lf 864776894657298443) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912193109417990) (lf 15436071014) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933166964745) (lf 8486529204579442917448) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826572574799) (lf 7674566195271317061658) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1695889) (lf 131948912001035) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 981870489130188828) (lf 16040468655) (lf 16040468655)) (node (lf 132505178595529) (lf 8855473108646722584676) (lf 132505178595529) (lf 132505178595529)) (node (lf 140754200477880) (lf 7305703380186586021930) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10256777044238822162438) (lf 119855223881739) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101717107957911) (lf 8265123228703135580212) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245066907) (lf 882780299661443080) (lf 122610245066907) (lf 122610245066907)) (lf 3195179)) (node (node (lf 1318945) (lf 126456051843126) (lf 1318945) (lf 1318945)) (node (lf 106115557105825) (lf 123151745384506) (lf 106115557105825) (lf 106115557105825)) (node (lf 1859779) (lf 909831587729326092) (lf 1859779) (lf 1859779)) (lf 3342703))) (node (node (node (lf 1122439) (lf 85770362912779) (lf 1122439) (lf 1122439)) (node (lf 12416589989) (lf 8855247889082935050268) (lf 12416589989) (lf 12416589989)) (node (lf 114362699792580) (lf 1035947767908483148) (lf 114362699792580) (lf 114362699792580)) (node (lf 62129856716849) (lf 936833390794637338) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214731785) (lf 1035937874786959432) (lf 2214731785) (lf 2214731785)) (node (lf 106114751783085) (lf 8264961094718503436332) (lf 106114751783085) (lf 106114751783085)) (node (lf 1761491) (lf 7305577260705321746440) (lf 1761491) (lf 1761491)) (node (lf 17248952513) (lf 891809489148756016) (lf 17248952513) (lf 17248952513))) (node (node (lf 87421711769747) (lf 125352782102539) (lf 87421711769747) (lf 87421711769747)) (node (lf 9076653869361651826838) (lf 1035926878798266420) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690034775) (lf 828743704692031500) (lf 53332690034775) (lf 53332690034775)) (lf 3473717)) (node (node (lf 8265006124671624773776) (lf 117660629778496) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15235326147) (lf 125352782102586) (lf 15235326147) (lf 15235326147)) (node (lf 6912794663) (lf 855768601528057876) (lf 6912794663) (lf 6912794663)) (lf 3359103)))) (node (node (node (node (lf 286739) (lf 13422878792) (lf 286739) (lf 286739)) (node (lf 29140078338083) (lf 15435874380) (lf 29140078338083) (lf 29140078338083)) (node (lf 98530627489893313900199942) (lf 8412724209487914467392) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584145481) (lf 828750302432985110) (lf 7584145481) (lf 7584145481))) (node (node (lf 1269899) (lf 1026919677798285323) (lf 1269899) (lf 1269899)) (node (lf 24741897609229) (lf 8043645193033766928412) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 8412724221582542372950) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 999903581619077152) (lf 2023635) (lf 2023635))) (node (node (lf 5570207763) (lf 136348770959436) (lf 5570207763) (lf 5570207763)) (node (lf 12148170915) (lf 8043600170231632674868) (lf 12148170915) (lf 12148170915)) (node (lf 52232641470487) (lf 855774098280972296) (lf 52232641470487) (lf 52232641470487)) (node (lf 3244301) (lf 936856487383924804) (lf 3244301) (lf 3244301))) (node (node (lf 86322065875085) (lf 11543347244) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685058221) (lf 100064014467126) (lf 12685058221) (lf 12685058221)) (node (lf 1004422578034032798) (lf 7674539165976971395084) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3227975))) (node (node (node (lf 1335443) (lf 16107044875) (lf 1335443) (lf 1335443)) (node (lf 15369412773) (lf 14630764634) (lf 15369412773) (lf 15369412773)) (node (lf 8486466154191170060422) (lf 8265105225299742343240) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130857723248810) (lf 104463671689238) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 647185) (lf 105557411708939) (lf 647185) (lf 647185)) (node (lf 8707709974640019669132) (lf 1026906483658948636) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972615) (lf 1026940570264436826) (lf 14966972615) (lf 14966972615)) (node (lf 16712130775) (lf 909831589339938852) (lf 16712130775) (lf 16712130775))) (node (node (lf 99516339626131) (lf 117657073336406) (lf 99516339626131) (lf 99516339626131)) (node (lf 846777897163571348) (lf 8043681235024925491252) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 66526426882121) (lf 891813890416492552) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178785) (lf 8191291226307494019142) (lf 3178785) (lf 3178785))) (node (node (lf 6375596055) (lf 125356405981236) (lf 6375596055) (lf 6375596055)) (node (lf 175926222913568) (lf 1035927978309894198) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709957996704) (lf 828755799320117260) (lf 123709957996704) (lf 123709957996704)) (lf 3318163))) (node (node (node (lf 10000375941) (lf 963856087935844363) (lf 10000375941) (lf 10000375941)) (node (lf 15503515811) (lf 774704902915325980) (lf 15503515811) (lf 15503515811)) (node (lf 44535120437257) (lf 8855473093253559795784) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503521126143398363182) (lf 828755800259641370) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1302663) (lf 963875879145439243) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 9150593952646429409308) (lf 12819226791) (lf 12819226791)) (node (lf 132505178546321) (lf 1080989263351119972) (lf 132505178546321) (lf 132505178546321)) (node (lf 2105533) (lf 891817191233077290) (lf 2105533) (lf 2105533))) (node (node (lf 118209782145171) (lf 1080987063388209163) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107859607) (lf 9150566944242804670516) (lf 101717107859607) (lf 101717107859607)) (node (lf 122060489244826) (lf 8781541966586139164680) (lf 122060489244826) (lf 122060489244826)) (lf 3375405)) (node (node (lf 10625756950164884652048) (lf 13422362682) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 7121298999747529801888) (lf 136347495530554) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 6778560549) (lf 7305793435686459179020) (lf 6778560549) (lf 6778560549)) (lf 3391859))) (node (node (node (lf 1122313) (lf 864785690750451723) (lf 1122313) (lf 1122313)) (node (lf 828759099600830600) (lf 7379517370382741323804) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114362699792520) (lf 1080987063388209228) (lf 114362699792520) (lf 114362699792520)) (node (lf 141303419363537) (lf 6272631663363885400096) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5436088337) (lf 1117002668079775816) (lf 5436088337) (lf 5436088337)) (node (lf 11879686289) (lf 8855301941074556616748) (lf 11879686289) (lf 11879686289)) (node (lf 14698602707) (lf 6493929528659879837704) (lf 14698602707) (lf 14698602707)) (node (lf 3195139) (lf 108864403341382) (lf 3195139) (lf 3195139))) (node (node (lf 711654513434574986) (lf 98966515908636) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953526455) (lf 981884780365168694) (lf 12953526455) (lf 12953526455)) (node (lf 69825498701855) (lf 7453151215494289850380) (lf 69825498701855) (lf 69825498701855)) (lf 3424567)) (node (node (lf 2617548835) (lf 126456722931776) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 131949851967546) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526567) (lf 6272613642368306118676) (lf 131407143526567) (lf 131407143526567)) (lf 3539327)))) (node (node (node (node (lf 1106053) (lf 1138764) (lf 1106053) (lf 1106053)) (node (lf 55528894275589) (lf 119861129461846) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217821735768159698950) (lf 8486529200181396406336) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121000009) (lf 855774099220496406) (lf 8121000009) (lf 8121000009))) (node (node (lf 80999653353768227677749252) (lf 98964502642699) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351104630041640972) (lf 9150449837458353291292) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989323) (lf 8486529212276024311894) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 999887084515426336) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 981902372551442443) (lf 10403094675) (lf 10403094675)) (node (lf 819754100241744018) (lf 900818886352912436) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 135804653068487) (lf 738665111585325064) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260687) (lf 999907981678854214) (lf 3260687) (lf 3260687))) (node (node (lf 103914654638221) (lf 126455380754476) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691372719) (lf 8855419040162426601526) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510338081) (lf 6272613637970259607564) (lf 6510338081) (lf 6510338081)) (lf 3195211))) (node (node (node (lf 1089541) (lf 16644137080) (lf 1089541) (lf 1089541)) (node (lf 125906229436549) (lf 136354475212896) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453701) (lf 9150548940839411433544) (lf 44535120453701) (lf 44535120453701)) (node (lf 1974509) (lf 8191291199919214952470) (lf 1974509) (lf 1974509))) (node (node (lf 385055) (lf 117656804573242) (lf 385055) (lf 385055)) (node (lf 3288719399) (lf 85770363306012) (lf 3288719399) (lf 3288719399)) (node (lf 53331750395977) (lf 8486529217773582450784) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577650871) (lf 104465954029606) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537312389) (lf 1026940571136852058) (lf 10537312389) (lf 10537312389)) (node (lf 1499191) (lf 981883680853688372) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 882809989696618504) (lf 1794139) (lf 1794139)) (node (lf 3195173) (lf 1071971067906162768) (lf 3195173) (lf 3195173))) (node (node (lf 14966595743) (lf 12080627764) (lf 14966595743) (lf 14966595743)) (node (lf 106115691389105) (lf 981890277923356730) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913040483) (lf 765688908372852748) (lf 6913040483) (lf 6913040483)) (lf 3539301))) (node (node (node (lf 13221666949) (lf 1008892084880637963) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298467) (lf 6715425576528734748700) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973352521) (lf 1117002667207360584) (lf 5973352521) (lf 5973352521)) (node (lf 16175194287) (lf 8191120065332397817882) (lf 16175194287) (lf 16175194287))) (node (node (lf 1695903) (lf 1080969471201902603) (lf 1695903) (lf 1695903)) (node (lf 35737416622125) (lf 9150611967044938924060) (lf 35737416622125) (lf 35737416622125)) (node (lf 1080978823360086160) (lf 1117019159881777254) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 210015244697710) (lf 891806190613872682) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 963870385950048390) (lf 1117015862219309152) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 100617327796375) (lf 8855446060660679245876) (lf 100617327796375) (lf 100617327796375)) (node (lf 794715) (lf 1071931485487562760) (lf 794715) (lf 794715)) (lf 3178801)) (node (node (lf 123708011454623) (lf 15033172026) (lf 123708011454623) (lf 123708011454623)) (node (lf 9445602264933327044768) (lf 119855223881786) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 129757741859012) (lf 8781541968785162420236) (lf 129757741859012) (lf 129757741859012)) (lf 3375481))) (node (node (node (lf 1188989884648439812) (lf 1008900880973791243) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 101166882275464) (lf 8412535038512355262492) (lf 101166882275464) (lf 101166882275464)) (node (lf 12175256455500754599946) (lf 1080989262411497548) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 141303419117745) (lf 8781415878990712094752) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 11879456909) (lf 119852807847947) (lf 11879456909) (lf 11879456909)) (node (lf 12953460881) (lf 8412697176895033917484) (lf 12953460881) (lf 12953460881)) (node (lf 14698569875) (lf 7453160220494521352200) (lf 14698569875) (lf 14698569875)) (node (lf 3260675) (lf 130854635896942) (lf 3260675) (lf 3260675))) (node (node (lf 981871590588432522) (lf 10469605404) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 136902151184565) (lf 1080963973643714614) (lf 136902151184565) (lf 136902151184565)) (node (lf 123710025195735) (lf 8781316788803793485836) (lf 123710025195735) (lf 123710025195735)) (lf 3440955)) (node (node (lf 6644097059) (lf 13422395464) (lf 6644097059) (lf 6644097059)) (node (lf 13490495683) (lf 981890277923455040) (lf 13490495683) (lf 13490495683)) (node (lf 131407143297191) (lf 720657310145576980) (lf 131407143297191) (lf 131407143297191)) (lf 11543085067))))) (node (node (node (node (node (lf 155653) (lf 12214255627) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 131954818023496) (lf 11476983971) (lf 11476983971)) (node (lf 125907571875973) (lf 1116998268757835840) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108012517094375590) (lf 999903580813770772) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 900799099506311300) (lf 819754091852234763) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745468587) (lf 981870486714007580) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921925) (lf 126452293746764) (lf 44535388921925) (lf 44535388921925)) (node (lf 1153054011731607728) (lf 8781442900588476366880) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 11879587985) (lf 125351037075467) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 1008900882987483180) (lf 1466419) (lf 1466419)) (node (lf 1605780) (lf 7674539163777948139528) (lf 1605780) (lf 1605780)) (node (lf 3178761) (lf 108863999901766) (lf 3178761) (lf 3178761))) (node (node (lf 15944730714125) (lf 126454307012636) (lf 15944730714125) (lf 15944730714125)) (node (lf 172627285393434) (lf 7896107283534492270646) (lf 172627285393434) (lf 172627285393434)) (node (lf 122610245099727) (lf 6125012663782550487052) (lf 122610245099727) (lf 122610245099727)) (lf 3375425))) (node (node (node (lf 1138823) (lf 15033491552) (lf 1138823) (lf 1138823)) (node (lf 99517413499043) (lf 136353804124246) (lf 99517413499043) (lf 99517413499043)) (node (lf 127007486189767) (lf 963880277192048712) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040960203) (lf 7453277321781414592534) (lf 16040960203) (lf 16040960203))) (node (node (lf 702640716170477700) (lf 981884780365135883) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 95119232770189) (lf 8412616103305648078876) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 8412724223781565628506) (lf 14027448523) (lf 14027448523)) (node (lf 8121147447) (lf 855780697229885476) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 1026938369496236043) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740181) (lf 1116991671687921716) (lf 101716973740181) (lf 101716973740181)) (node (lf 999917328870719638) (lf 765686709349597192) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3211543) (lf 122058542137432) (lf 3211543) (lf 3211543))) (node (node (lf 846764701413179532) (lf 12080070708) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 105565935485086) (lf 8855446061760190873654) (lf 105565935485086) (lf 105565935485086)) (node (lf 6510288929) (lf 8781370831999322030092) (lf 6510288929) (lf 6510288929)) (lf 3293521))) (node (node (node (lf 2483134469) (lf 810733704162213916) (lf 2483134469) (lf 2483134469)) (node (lf 10846928735012479320070) (lf 15301853284) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436416071) (lf 8412724213885960978504) (lf 5436416071) (lf 5436416071)) (node (lf 15906676909) (lf 828750302701420570) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187975) (lf 123154631229498) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 8486484144393913319452) (lf 11879702699) (lf 11879702699)) (node (lf 101553901283135817486237712) (lf 1035951068054077536) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303956299961) (lf 1071961176059789350) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 47832447049751) (lf 1117012563415990362) (lf 47832447049751) (lf 47832447049751)) (node (lf 1396180759362191382) (lf 1116991671688069172) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 52232909840411) (lf 1071961174046523400) (lf 52232909840411) (lf 52232909840411)) (lf 3309863)) (node (node (lf 14966579351) (lf 119858981978166) (lf 14966579351) (lf 14966579351)) (node (lf 141300197744801) (lf 1117002666804314170) (lf 141300197744801) (lf 141300197744801)) (node (lf 1892579) (lf 101164465717260) (lf 1892579) (lf 1892579)) (lf 3244399))) (node (node (node (lf 188423) (lf 1080949679992307723) (lf 188423) (lf 188423)) (node (lf 12416589991) (lf 8264952078723155656732) (lf 12416589991) (lf 12416589991)) (node (lf 110514274869385) (lf 117656200593484) (lf 110514274869385) (lf 110514274869385)) (node (lf 1974385) (lf 936853186433122330) (lf 1974385) (lf 1974385))) (node (node (lf 2214731789) (lf 1008916276754251848) (lf 2214731789) (lf 2214731789)) (node (lf 11216124826914795126800) (lf 1116978477951549468) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107619411) (lf 630578720528236552) (lf 6107619411) (lf 6107619411)) (node (lf 17249018081) (lf 936853187909517360) (lf 17249018081) (lf 17249018081))) (node (node (lf 50031738740763) (lf 1080989263955099748) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651925158) (lf 1026919679543509044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 630813) (lf 6124985642184786214924) (lf 630813) (lf 630813)) (lf 3375413)) (node (node (lf 864779649745649808) (lf 1032250) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13356277955) (lf 1035953265466703930) (lf 13356277955) (lf 13356277955)) (node (lf 6913024039) (lf 6051225691885624573972) (lf 6913024039) (lf 6913024039)) (lf 3187075)))) (node (node (node (node (lf 155659) (lf 12886007872) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 14630469708) (lf 15235113123) (lf 15235113123)) (node (lf 47834058006599) (lf 8412697187890150195264) (lf 47834058006599) (lf 47834058006599)) (node (lf 8121016421) (lf 855768601662275606) (lf 8121016421) (lf 8121016421))) (node (node (lf 352267) (lf 98965375254580) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 1116978477548388380) (lf 1417261) (lf 1417261)) (node (lf 12248998395249496195084) (lf 8412697199984778100822) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 679987) (lf 909831589071503392) (lf 679987) (lf 679987))) (node (node (lf 1204243) (lf 131948912148491) (lf 1204243) (lf 1204243)) (node (lf 3691405347) (lf 9150620983040286703660) (lf 3691405347) (lf 3691405347)) (node (lf 65427317923927) (lf 720650713075810312) (lf 65427317923927) (lf 65427317923927)) (node (lf 3293449) (lf 130854232637528) (lf 3293449) (lf 3293449))) (node (node (lf 88521223397525) (lf 98967589650476) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953559221) (lf 1026920777310109750) (lf 12953559221) (lf 12953559221)) (node (lf 1008928926708973726) (lf 855768600991186956) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3547567))) (node (node (node (lf 1204363) (lf 15301959780) (lf 1204363) (lf 1204363)) (node (lf 11611185285) (lf 126458467762266) (lf 11611185285) (lf 11611185285)) (node (lf 127008023109831) (lf 1117002666804346952) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040681643) (lf 999900282413105174) (lf 16040681643) (lf 16040681643))) (node (node (lf 139275) (lf 1080963973643681803) (lf 139275) (lf 139275)) (node (lf 8707709976289488486564) (lf 963856087936237596) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893198023) (lf 1008926171754922074) (lf 13893198023) (lf 13893198023)) (node (lf 7986798647) (lf 101166076330020) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 1117010364392734806) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 8486367063997741006900) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 792708307113869320) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326231) (lf 999906875724726340) (lf 3326231) (lf 3326231))) (node (node (lf 6375612447) (lf 117659824472116) (lf 6375612447) (lf 6375612447)) (node (lf 21475369008) (lf 1026920779055136822) (lf 21475369008) (lf 21475369008)) (node (lf 141302345490593) (lf 7305658327697637818380) (lf 141302345490593) (lf 141302345490593)) (lf 3490139))) (node (node (node (lf 10000343173) (lf 900805692213133323) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 136355548954736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4899528713) (lf 8855464086054305038408) (lf 4899528713) (lf 4899528713)) (node (lf 69826572574767) (lf 720660608680460314) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1302667) (lf 8456192011) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 8412724189696705167388) (lf 11745452199) (lf 11745452199)) (node (lf 132506252353743) (lf 9150621013826612281444) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712122552) (lf 101166478983210) (lf 16712122552) (lf 16712122552))) (node (node (lf 10256777044239291965446) (lf 119856096591962) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015777091751) (lf 8412697181293080428596) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245001371) (lf 7674737322161552801800) (lf 122610245001371) (lf 122610245001371)) (lf 3244331)) (node (node (lf 35736342732817) (lf 131953610063926) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115288670369) (lf 125351037075514) (lf 106115288670369) (lf 106115288670369)) (node (lf 1859747) (lf 936853185493598220) (lf 1859747) (lf 1859747)) (lf 3375473))) (node (node (node (lf 1237127) (lf 810742494416699403) (lf 1237127) (lf 1237127)) (node (lf 11879620745) (lf 9150395794262824747036) (lf 11879620745) (lf 11879620745)) (node (lf 936859236700815496) (lf 1117012562409111628) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7583965233) (lf 8191291202118238208026) (lf 7583965233) (lf 7583965233))) (node (node (lf 3288473609) (lf 1080973870792310856) (lf 3288473609) (lf 3288473609)) (node (lf 12953460911) (lf 8855256905078282829868) (lf 12953460911) (lf 12953460911)) (node (lf 1794259) (lf 666607517547266056) (lf 1794259) (lf 1794259)) (node (lf 17248821441) (lf 7674755358550294872112) (lf 17248821441) (lf 17248821441))) (node (node (lf 120407194837147) (lf 1080990363466727526) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653868811560468630) (lf 9150666023434607001652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701915) (lf 855765302456254476) (lf 69825498701915) (lf 69825498701915)) (lf 3522869)) (node (node (lf 1008911880453079184) (lf 119859653066816) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13624729795) (lf 1080990361923141690) (lf 13624729795) (lf 13624729795)) (node (lf 61029808365607) (lf 7305604288900155785236) (lf 61029808365607) (lf 61029808365607)) (lf 3383707)))) (node (node (node (node (lf 548883) (lf 13422362635) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 16107044940) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217785703672605851654) (lf 8486511185782886891584) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121016393) (lf 855771900197208086) (lf 8121016393) (lf 8121016393))) (node (node (lf 1400971) (lf 1035926879402246196) (lf 1400971) (lf 1400971)) (node (lf 26941055082509) (lf 8265006121918684200988) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 8855446079352376918102) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 891800693055733792) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 9060728908) (lf 1812127763) (lf 1812127763)) (node (lf 12148170899) (lf 8412535051706494795828) (lf 12148170899) (lf 12148170899)) (node (lf 52232641372183) (lf 7231862342004387381256) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162383) (lf 107764890927172) (lf 3162383) (lf 3162383))) (node (node (lf 103914386186381) (lf 119858310889516) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685058205) (lf 8265105215404137693238) (lf 12685058205) (lf 12685058205)) (node (lf 1843297) (lf 693631314334793740) (lf 1843297) (lf 1843297)) (lf 3260743))) (node (node (node (lf 1597587) (lf 16643981319) (lf 1597587) (lf 1597587)) (node (lf 15369281669) (lf 125359358771296) (lf 15369281669) (lf 15369281669)) (node (lf 8486466157489772093574) (lf 8412679177889687191624) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 130857723052202) (lf 999903580947988502) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 253963) (lf 109960223064122) (lf 253963) (lf 253963)) (node (lf 8707709976289488437388) (lf 1035913683047907356) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714439) (lf 9150621008329054142554) (lf 16040714439) (lf 16040714439)) (node (lf 16712130743) (lf 936853187104210980) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312403) (lf 1008926169741606919) (lf 10537312403) (lf 10537312403)) (node (lf 828761849185206420) (lf 8412616116499787612212) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 66526963769417) (lf 936849886690279432) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211553) (lf 999907975236354118) (lf 3211553) (lf 3211553))) (node (node (lf 10805829787) (lf 126455917625396) (lf 10805829787) (lf 10805829787)) (node (lf 106115691421881) (lf 9150666024534118629430) (lf 106115691421881) (lf 106115691421881)) (node (lf 140752589668512) (lf 855777397084340236) (lf 140752589668512) (lf 140752589668512)) (lf 3342687))) (node (node (node (lf 11074117765) (lf 963856091493089308) (lf 11074117765) (lf 11074117765)) (node (lf 12282355879) (lf 8043555121041219354652) (lf 12282355879) (lf 12282355879)) (node (lf 5973286981) (lf 9150620998433449492552) (lf 5973286981) (lf 5973286981)) (node (lf 110621361578709332299202606) (lf 855777398023864346) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1433735) (lf 981890277923356683) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 1008892086894460956) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353681) (lf 1117018060370149476) (lf 132506252353681) (lf 132506252353681)) (node (lf 1941693) (lf 936853187506864170) (lf 1941693) (lf 1941693))) (node (node (lf 118209782210711) (lf 1080987065200279648) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669479) (lf 981883683269722164) (lf 135802102669479) (lf 135802102669479)) (node (lf 122060489179290) (lf 936823495189987336) (lf 122060489179290) (lf 122060489179290)) (lf 3391789)) (node (node (lf 10625756967207516225552) (lf 622650) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 9445602264933595545776) (lf 1008923970718318650) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1603336999258325028) (lf 7453376395475658784780) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424627))) (node (node (node (lf 1188959098322862084) (lf 94563100622859) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 101166882275492) (lf 819740899189112860) (lf 101166882275492) (lf 101166882275492)) (node (lf 114362699776136) (lf 1117015860944044108) (lf 114362699776136) (lf 114362699776136)) (node (lf 141303419363505) (lf 6493992592248802672672) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5436219409) (lf 109960223506504) (lf 5436219409) (lf 5436219409)) (node (lf 16174686381) (lf 7896107278036934131756) (lf 16174686381) (lf 16174686381)) (node (lf 14430134467) (lf 828744803935240200) (lf 14430134467) (lf 14430134467)) (node (lf 3219847) (lf 114361961480272) (lf 3219847) (lf 3219847))) (node (node (lf 8043492070650799079562) (lf 100066027552796) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 136902151184567) (lf 1008906378532044854) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825364451415) (lf 7674512144379207122956) (lf 69825364451415) (lf 69825364451415)) (lf 3522871)) (node (node (lf 2885984291) (lf 131954281152576) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 136347898544186) (lf 15235375299) (lf 15235375299)) (node (lf 127008828350631) (lf 855771900062990356) (lf 127008828350631) (lf 127008828350631)) (lf 1105931)))) (node (node (node (node (lf 1138821) (lf 14362402902) (lf 1138821) (lf 1138821)) (node (lf 10773348923200854310916) (lf 123159664394326) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 113812943986883) (lf 8855464081656258527296) (lf 113812943986883) (lf 113812943986883)) (node (lf 8121098313) (lf 8191102048734865047574) (lf 8121098313) (lf 8121098313))) (node (node (lf 81000833945388945089052676) (lf 100059450884107) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 900805692481929244) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 8855464093750886432854) (lf 7449731147) (lf 7449731147)) (node (lf 135255098540210) (lf 1071944679627096096) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 12013707411) (lf 981902375839809622) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 981883680853540916) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 7305658325498614562824) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293455) (lf 1071965575716913222) (lf 3293455) (lf 3293455))) (node (node (lf 720662262378037388) (lf 131952938975276) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691372703) (lf 9150566945342316298294) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690018385) (lf 855771899526119436) (lf 53332690018385) (lf 53332690018385)) (lf 3342667))) (node (node (node (lf 872488965) (lf 1106046) (lf 872488965) (lf 872488965)) (node (lf 8412526040113556504708) (lf 15033417824) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964805) (lf 963880279876485192) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941733) (lf 999881586957287446) (lf 1941733) (lf 1941733))) (node (node (lf 647199) (lf 117653516009483) (lf 647199) (lf 647199)) (node (lf 7449485359) (lf 8412679153700431380508) (lf 7449485359) (lf 7449485359)) (node (lf 62127843418185) (lf 8855464099248444571744) (lf 62127843418185) (lf 62127843418185)) (node (lf 1117028512710705334) (lf 101166210547750) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12147990677) (lf 1035947767908483083) (lf 12147990677) (lf 12147990677)) (node (lf 1396146124410372118) (lf 1008905279020564532) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 6376087635) (lf 891817188951375880) (lf 6376087635) (lf 6376087635)) (lf 3162407)) (node (node (lf 10671579287) (lf 12214288438) (lf 10671579287) (lf 10671579287)) (node (lf 106115691389089) (lf 1008911876090232890) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504023779) (lf 855780695619272716) (lf 15504023779) (lf 15504023779)) (lf 3228009))) (node (node (node (lf 13221798021) (lf 1026906483658555403) (lf 13221798021) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 7084360458003596869660) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852041) (lf 1008923970718318668) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507192058031) (lf 8191147086930162090010) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1695919) (lf 105562176995392) (lf 1695919) (lf 1695919)) (node (lf 62126769446959) (lf 1026906485403975708) (lf 62126769446959) (lf 62126769446959)) (node (lf 1080987069898670224) (lf 1117024657439916144) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 210015244697694) (lf 104465954111536) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 963870386419851398) (lf 123154363039840) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015642742935) (lf 9150593965840568942644) (lf 105015642742935) (lf 105015642742935)) (node (lf 745549) (lf 5534689831825006821388) (lf 745549) (lf 745549)) (lf 3211569)) (node (node (lf 106113677893777) (lf 15301640250) (lf 106113677893777) (lf 106113677893777)) (node (lf 9445602263833815416992) (lf 1026943867054456890) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 129757741858980) (lf 8781559983183671934988) (lf 129757741858980) (lf 129757741858980)) (lf 3408249))) (node (node (node (lf 1188989885118226438) (lf 1035922481355735084) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 101166882259080) (lf 8855256896282189807644) (lf 101166882259080) (lf 101166882259080)) (node (lf 13893198019) (lf 1117018059967332428) (lf 13893198019) (lf 13893198019)) (node (lf 1153054011731837136) (lf 7231916398394055458848) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14026940557) (lf 119856096297036) (lf 14026940557) (lf 14026940557)) (node (lf 16174817457) (lf 8486484153190006341676) (lf 16174817457) (lf 16174817457)) (node (lf 14161584277) (lf 7674521149379438624776) (lf 14161584277) (lf 14161584277)) (node (lf 3318163) (lf 891820490707484740) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 117658213859356) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 8265006136212335362102) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195727) (lf 6051207673089068548108) (lf 123710025195727) (lf 123710025195727)) (lf 3473723)) (node (node (lf 11208532131) (lf 117661166649416) (lf 11208532131) (lf 11208532131)) (node (lf 125907571876035) (lf 1008911876090331200) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805189808295) (lf 101165002588180) (lf 135805189808295) (lf 135805189808295)) (lf 11543863340))))) (node (node (node (node (node (lf 286725) (lf 1105978) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 136352864600136) (lf 12013854883) (lf 12013854883)) (node (lf 15369543813) (lf 105561572606016) (lf 15369543813) (lf 15369543813)) (node (lf 1108016365720617126) (lf 891794095985967124) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1138699) (lf 98959939239947) (lf 1138699) (lf 1138699)) (node (lf 11611234467) (lf 1008892084880883740) (lf 11611234467) (lf 11611234467)) (node (lf 44535388921869) (lf 1117024657037197388) (lf 44535388921869) (lf 44535388921869)) (node (lf 1153054011597390000) (lf 104465953980448) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 14027071633) (lf 125353654517836) (lf 14027071633) (lf 14027071633)) (node (lf 3691421747) (lf 8855464070661142249516) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 828750301493461000) (lf 1761367) (lf 1761367)) (node (lf 3211529) (lf 999907981276201030) (lf 3211529) (lf 3211529))) (node (node (lf 1946378261) (lf 131951865233436) (lf 1946378261) (lf 1946378261)) (node (lf 172627285327898) (lf 8265042165009354391606) (lf 172627285327898) (lf 172627285327898)) (node (lf 122610245099679) (lf 6272586616372495335436) (lf 122610245099679) (lf 122610245099679)) (lf 3408193))) (node (node (node (lf 1204359) (lf 15033171979) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 14362329174) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023060679) (lf 981894675969966152) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906463915) (lf 104465953898518) (lf 15906463915) (lf 15906463915))) (node (node (lf 774698310208405636) (lf 1008906378532012039) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915728511141) (lf 8486403079600620503068) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448519) (lf 8486511200076538052698) (lf 14027448519) (lf 14027448519)) (node (lf 8523800679) (lf 7305703376888051138596) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013756563) (lf 1035945571099918422) (lf 12013756563) (lf 12013756563)) (node (lf 103915996995733) (lf 864790089602433076) (lf 103915996995733) (lf 103915996995733)) (node (lf 1108007568553951382) (lf 855780695350837256) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227927) (lf 7674737355146901635140) (lf 3227927) (lf 3227927))) (node (node (lf 1302559) (lf 105565196386356) (lf 1302559) (lf 1302559)) (node (lf 864796144030826654) (lf 9150593966940080570422) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332287299617) (lf 855774098549407756) (lf 53332287299617) (lf 53332287299617)) (lf 3342673))) (node (node (node (lf 2483200005) (lf 85765799510027) (lf 2483200005) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 131956831289446) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453641) (lf 9150593976835685220424) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 855771900465643546) (lf 1957999) (lf 1957999))) (node (node (lf 1302673) (lf 125351036928011) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 8855419025868775440412) (lf 11879702695) (lf 11879702695)) (node (lf 101553901350691461298454544) (lf 1080987064327864416) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17181909238) (lf 891803991590617126) (lf 17181909238) (lf 17181909238))) (node (node (lf 10256632915856606773254) (lf 1117012563684425818) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015777091763) (lf 8412679166894570913844) (lf 105015777091763) (lf 105015777091763)) (node (lf 12765570287405265141786) (lf 7305793433487435923464) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3326247)) (node (node (lf 14966841503) (lf 123157516910646) (lf 14966841503) (lf 14966841503)) (node (lf 106115557171377) (lf 117653516156986) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007363) (lf 999900281742016524) (lf 15504007363) (lf 15504007363)) (lf 3285391))) (node (node (node (lf 319495) (lf 1116978477548142603) (lf 319495) (lf 319495)) (node (lf 11879637129) (lf 8412526031313100505116) (lf 11879637129) (lf 11879637129)) (node (lf 114912455614601) (lf 1008926169741606988) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584211025) (lf 104463940124698) (lf 7584211025) (lf 7584211025))) (node (node (lf 3288473613) (lf 1026930675263766600) (lf 3288473613) (lf 3288473613)) (node (lf 11216124835161333678096) (lf 8043591158634331406380) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5839151171) (lf 5534689829625983565832) (lf 5839151171) (lf 5839151171)) (node (lf 17249018049) (lf 104465416519728) (lf 17249018049) (lf 17249018049))) (node (node (lf 50031738707987) (lf 1080989262411497483) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653869361651925142) (lf 8855473082258443518004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1567305452923486236) (lf 6272559594774731063308) (lf 1567305452923486236) (lf 1567305452923486236)) (lf 3391797)) (node (node (lf 1008894837821505680) (lf 109964048269376) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13624713411) (lf 1080989262411497530) (lf 13624713411) (lf 13624713411)) (node (lf 7449927751) (lf 6272586620770541846548) (lf 7449927751) (lf 7449927751)) (lf 3219847)))) (node (node (node (node (lf 286731) (lf 12885426187) (lf 286731) (lf 286731)) (node (lf 8338730055520019054755) (lf 15033172044) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630151028807) (lf 8486484164185122619456) (lf 56630151028807) (lf 56630151028807)) (node (lf 6913040457) (lf 6051252714582900473878) (lf 6913040457) (lf 6913040457))) (node (node (lf 614411) (lf 963869285364187188) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 85770363158556) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 8855419057754612645974) (lf 1695823) (lf 1695823)) (node (lf 1666396739890462770) (lf 936853186835775520) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1543675923) (lf 136348502523980) (lf 1543675923) (lf 1543675923)) (node (lf 3691405331) (lf 1080958477025542188) (lf 3691405331) (lf 3691405331)) (node (lf 52232775720983) (lf 6272631650169745866760) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326217) (lf 1071978769453793374) (lf 3326217) (lf 3326217))) (node (node (lf 88521223397517) (lf 100067101294636) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953559213) (lf 1035927976699068470) (lf 12953559213) (lf 12953559213)) (node (lf 1008928926708908190) (lf 7305604284502109274124) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3162439))) (node (node (node (lf 1335435) (lf 15436144742) (lf 1335435) (lf 1335435)) (node (lf 15369347237) (lf 131956025983066) (lf 15369347237) (lf 15369347237)) (node (lf 7896134315035445444742) (lf 109959619117128) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15235375275) (lf 1071957876451164182) (lf 15235375275) (lf 15235375275))) (node (node (lf 253969) (lf 1116992771199516683) (lf 253969) (lf 253969)) (node (lf 8707655931444491223180) (lf 981870486714155036) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966972619) (lf 8486529214475047567450) (lf 14966972619) (lf 14966972619)) (node (lf 7986667575) (lf 999900283352629284) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182836931262867980292) (lf 117656804900950) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103915996881045) (lf 900818886621462580) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348809) (lf 104465953783816) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195163) (lf 909835982286176326) (lf 3195163) (lf 3195163))) (node (node (lf 2080595991) (lf 119858847760436) (lf 2080595991) (lf 2080595991)) (node (lf 21475368992) (lf 8855473083357955145782) (lf 21475368992) (lf 21475368992)) (node (lf 141302345375905) (lf 7453232280287582666764) (lf 141302345375905) (lf 141302345375905)) (lf 3293533))) (node (node (node (lf 11074084997) (lf 85767007469579) (lf 11074084997) (lf 11074084997)) (node (lf 11745419427) (lf 16107159664) (lf 11745419427) (lf 11745419427)) (node (lf 48933703852101) (lf 9150611991234194735176) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826438291535) (lf 6272631660065350516762) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433739) (lf 105558217064459) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 8486511165991677591580) (lf 12819226795) (lf 12819226795)) (node (lf 132506252353737) (lf 1035953267077333092) (lf 132506252353737) (lf 132506252353737)) (node (lf 17181909176) (lf 999900283755282474) (lf 17181909176) (lf 17181909176))) (node (node (lf 84023517546408279781031942) (lf 1026943867054456839) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091735) (lf 8486484157588052852788) (lf 105015777091735) (lf 105015777091735)) (node (lf 120410684874907) (lf 891787498916200456) (lf 120410684874907) (lf 120410684874907)) (lf 3309867)) (node (node (lf 53330676293661) (lf 136351656640566) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197695665) (lf 126450682921018) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876069) (lf 104463000600588) (lf 1876069) (lf 1876069)) (lf 3482023))) (node (node (node (lf 1368199) (lf 819749693805658123) (lf 1368199) (lf 1368199)) (node (lf 12416491657) (lf 810733703289798684) (lf 12416491657) (lf 12416491657)) (node (lf 936859236700815496) (lf 1026943867054456908) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1657386792661942320) (lf 999883785980543002) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5435957257) (lf 1080973871060746312) (lf 5435957257) (lf 5435957257)) (node (lf 16174686383) (lf 1026915279751823404) (lf 16174686383) (lf 16174686383)) (node (lf 1728707) (lf 6051207670890045292552) (lf 1728707) (lf 1728707)) (node (lf 1157561459784024256) (lf 936845485422542896) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 120407060603027) (lf 131949851967499) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115288719541) (lf 1080962875072053300) (lf 106115288719541) (lf 106115288719541)) (node (lf 69825498701911) (lf 7231790286609372577804) (lf 69825498701911) (lf 69825498701911)) (lf 3359031)) (node (node (lf 1008911880453062800) (lf 123158187999296) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14161600707) (lf 1117019159478976570) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 7674539170375017906196) (lf 61029808136231) (lf 61029808136231)) (lf 3408255)))) (node (node (node (node (lf 548899) (lf 13422911560) (lf 548899) (lf 548899)) (node (lf 29140078338053) (lf 16643981388) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217821732469624815622) (lf 9150593972437638709312) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121098341) (lf 8191075027137100775446) (lf 8121098341) (lf 8121098341))) (node (node (lf 1663115) (lf 1035926877187244043) (lf 1663115) (lf 1663115)) (node (lf 1351106279510458404) (lf 8412580074508629049372) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449747535) (lf 9150593984532266614870) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 936836689329520672) (lf 1859795) (lf 1859795))) (node (node (lf 5570224147) (lf 8456339467) (lf 5570224147) (lf 5570224147)) (node (lf 12282388643) (lf 8486322028001467220020) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631495) (lf 7453223270889304653832) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211535) (lf 936857586895552582) (lf 3211535) (lf 3211535))) (node (node (lf 88521223348365) (lf 123156845821996) (lf 88521223348365) (lf 88521223348365)) (node (lf 12684992669) (lf 8412679167994082541622) (lf 12684992669) (lf 12684992669)) (node (lf 6510338137) (lf 8191048000041778364428) (lf 6510338137) (lf 6510338137)) (lf 3293511))) (node (node (node (lf 1597603) (lf 16644104312) (lf 1597603) (lf 1597603)) (node (lf 99517413499013) (lf 126458870415456) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466157489704943750) (lf 8486466154184659615816) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 129757540335786) (lf 891795195497594902) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 385035) (lf 109955995090955) (lf 385035) (lf 385035)) (node (lf 1433647) (lf 1080949679992700956) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 1080983765792981082) (lf 16040845519) (lf 16040845519)) (node (lf 16577781975) (lf 104464611213348) (lf 16577781975) (lf 16577781975))) (node (node (lf 12147925139) (lf 1008926169741606923) (lf 12147925139) (lf 12147925139)) (node (lf 846776247694688404) (lf 8486403092794760036404) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1549291054346977352) (lf 101164197281800) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3244321) (lf 1071965570348023878) (lf 3244321) (lf 3244321))) (node (node (lf 10805829783) (lf 131953475846196) (lf 10805829783) (lf 10805829783)) (node (lf 106115691421873) (lf 1080963974583681078) (lf 106115691421873) (lf 106115691421873)) (node (lf 1153045214564843680) (lf 7305676342096147333132) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3514795))) (node (node (node (lf 13221601413) (lf 981870486713761803) (lf 13221601413) (lf 13221601413)) (node (lf 15503581351) (lf 8412490002516081475612) (lf 15503581351) (lf 15503581351)) (node (lf 48933166948361) (lf 1035937873914544200) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175194343) (lf 7674611231267590848538) (lf 16175194343) (lf 16175194343))) (node (node (lf 1695879) (lf 1008911876090232843) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 8486529180390187106332) (lf 16040583343) (lf 16040583343)) (node (lf 1080987069898670280) (lf 9150666050922397696102) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 17181802684) (lf 104465013866538) (lf 17181802684) (lf 17181802684))) (node (node (lf 819742003734659206) (lf 1117015861950873696) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802102669463) (lf 8412724202890844700724) (lf 135802102669463) (lf 135802102669463)) (node (lf 120410617757850) (lf 8191291192222633558024) (lf 120410617757850) (lf 120410617757850)) (lf 3440941)) (node (node (lf 106113677910173) (lf 14362001466) (lf 106113677910173) (lf 106113677910173)) (node (lf 9445602264933595545760) (lf 1008926169741606970) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 125909316706469) (lf 891789697939456012) (lf 125909316706469) (lf 125909316706469)) (lf 3539315))) (node (node (node (lf 9740205138888510980100) (lf 963864887317676076) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 96768164659336) (lf 8043600157037493141532) (lf 96768164659336) (lf 96768164659336)) (node (lf 1663051) (lf 123153758814284) (lf 1663051) (lf 1663051)) (node (lf 132507191877809) (lf 855777398426517536) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9731940489) (lf 117656804573260) (lf 9731940489) (lf 9731940489)) (node (lf 106114751766673) (lf 9150485875051465343020) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134419) (lf 855766401699463176) (lf 14430134419) (lf 14430134419)) (node (lf 3227907) (lf 12752191576) (lf 3227907) (lf 3227907))) (node (node (lf 981871590655615114) (lf 10469457948) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 16711622839) (lf 1026920777309962294) (lf 16711622839) (lf 16711622839)) (node (lf 69825364418639) (lf 666609716570521612) (lf 69825364418639) (lf 69825364418639)) (lf 3359035)) (node (node (lf 2886000675) (lf 136352327729216) (lf 2886000675) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 7896107289032050409536) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941383) (lf 7305631310497920057364) (lf 135805726941383) (lf 135805726941383)) (lf 10470088732)))) (node (node (node (node (lf 1204357) (lf 14630469639) (lf 1204357) (lf 1204357)) (node (lf 11611185315) (lf 125358687682646) (lf 11611185315) (lf 11611185315)) (node (lf 118210990497987) (lf 9150611986836148224064) (lf 118210990497987) (lf 118210990497987)) (node (lf 1621357445350457416) (lf 7231889371298733047830) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 95118293082253) (lf 864791188308672523) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915728511147) (lf 7896107269240841109532) (lf 103915728511147) (lf 103915728511147)) (node (lf 6375989319) (lf 1026938371241181270) (lf 6375989319) (lf 6375989319)) (node (lf 2023543) (lf 6494019616045590200356) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 1008923973335646294) (lf 14161191059) (lf 14161191059)) (node (lf 169328347856932) (lf 1026919677798334516) (lf 169328347856932) (lf 169328347856932)) (node (lf 135804653068439) (lf 747672310840082440) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326223) (lf 111063425810506) (lf 3326223) (lf 3326223))) (node (node (lf 846764701413228692) (lf 136350985551916) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 864796144030826654) (lf 981884782781349942) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690018337) (lf 7305631306099873546252) (lf 53332690018337) (lf 53332690018337)) (lf 3391821))) (node (node (node (lf 1409359877) (lf 1032203) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 126459138850916) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 8265123239698251857992) (lf 4899528773) (lf 4899528773)) (node (lf 1941677) (lf 6051252716781923729434) (lf 1941677) (lf 1941677))) (node (node (lf 647215) (lf 119856096297018) (lf 647215) (lf 647215)) (node (lf 3154468903) (lf 8855401011470265925660) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192781) (lf 9150612004428334268512) (lf 62128917192781) (lf 62128917192781)) (node (lf 2039929) (lf 999900283486847014) (lf 2039929) (lf 2039929))) (node (node (lf 12147925125) (lf 1080983764853276679) (lf 12147925125) (lf 12147925125)) (node (lf 1396180759362289702) (lf 1026919677798481972) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 6376087579) (lf 936853185225162760) (lf 6376087579) (lf 6376087579)) (lf 3211559)) (node (node (lf 12819095707) (lf 105565330604086) (lf 12819095707) (lf 12819095707)) (node (lf 141300197744825) (lf 1026926274868150330) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876195) (lf 7305703363693911605260) (lf 1876195) (lf 1876195)) (lf 3309929))) (node (node (node (lf 7231862348606289805445) (lf 1026906486276390940) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879637157) (lf 7379508363183486566428) (lf 11879637157) (lf 11879637157)) (node (lf 5436416009) (lf 1026938369496236108) (lf 5436416009) (lf 5436416009)) (node (lf 16040911055) (lf 104465953931290) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600842271574581133446) (lf 105561572507659) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416605713) (lf 8855473069064303984668) (lf 35737416605713) (lf 35737416605713)) (node (lf 8855446076609906933904) (lf 5460866824533992112136) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 210015244632158) (lf 101166881636400) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 7896026205551422750854) (lf 123153758814219) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802505322663) (lf 8486529193584326639668) (lf 135802505322663) (lf 135802505322663)) (node (lf 745501) (lf 5682263784414951669772) (lf 745501) (lf 745501)) (lf 3244337)) (node (node (lf 123705863938193) (lf 15435874362) (lf 123705863938193) (lf 123705863938193)) (node (lf 4765294659) (lf 1035951066443415610) (lf 4765294659) (lf 4765294659)) (node (lf 1062975421309026468) (lf 8781587004781436207116) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3424633))) (node (node (node (lf 9731907717) (lf 1116987273641295883) (lf 9731907717) (lf 9731907717)) (node (lf 1400875) (lf 9150404801462079504412) (lf 1400875) (lf 1400875)) (node (lf 14698537163) (lf 125352782102604) (lf 14698537163) (lf 14698537163)) (node (lf 1153054011731837104) (lf 7453277327278972731424) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10805715081) (lf 123151745384459) (lf 10805715081) (lf 10805715081)) (node (lf 16174686353) (lf 8855419034664868462636) (lf 16174686353) (lf 16174686353)) (node (lf 1720516) (lf 675614716802023432) (lf 1720516) (lf 1720516)) (node (lf 3449251) (lf 936856486981271620) (lf 3449251) (lf 3449251))) (node (node (lf 18143888236565) (lf 119857237147676) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711688377) (lf 8412580088802280210486) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195679) (lf 855766401967898636) (lf 123710025195679) (lf 123710025195679)) (lf 3506491)) (node (node (lf 11476967587) (lf 123158724870216) (lf 11476967587) (lf 11476967587)) (node (lf 15369543875) (lf 1026926274868248640) (lf 15369543875) (lf 15369543875)) (node (lf 1108016365720846534) (lf 999900282278887444) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 12080701492))))) (node (node (node (node (node (lf 548869) (lf 475147) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 13422805064) (lf 15235080355) (lf 15235080355)) (node (lf 1026930679425286276) (lf 8412679173491640680512) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870067985174806694) (lf 7674755343157132083220) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 106507) (lf 864790088797028363) (lf 106507) (lf 106507)) (node (lf 11745452195) (lf 1026906483658801180) (lf 11745452195) (lf 11745452195)) (node (lf 42336231399437) (lf 131949851967564) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 101165807894560) (lf 974899) (lf 974899))) (node (node (lf 14027202705) (lf 126452897726540) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 9150611975841031946284) (lf 3959857203) (lf 3959857203)) (node (lf 48934106587159) (lf 7231844327605877866504) (lf 48934106587159) (lf 48934106587159)) (node (lf 3227913) (lf 114361558040656) (lf 3227913) (lf 3227913))) (node (node (lf 18143888187405) (lf 136349911810076) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414162721943142426) (lf 981884780365316150) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1008928926708973774) (lf 6493947545257412608012) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3440961))) (node (node (node (lf 1335431) (lf 15301927012) (lf 1335431) (lf 1335431)) (node (lf 125906229436579) (lf 123159932829786) (lf 125906229436579) (lf 125906229436579)) (node (lf 118211393151171) (lf 1008916274136842312) (lf 118211393151171) (lf 118211393151171)) (node (lf 16040878283) (lf 891813891356016662) (lf 16040878283) (lf 16040878283))) (node (node (lf 774704907479523466) (lf 1008906378532012043) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 97318390243469) (lf 9150485866255372320796) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 8855446081551400173658) (lf 14966989007) (lf 14966989007)) (node (lf 8523800663) (lf 7674638258362913259556) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161240211) (lf 1080981567373705302) (lf 14161240211) (lf 14161240211)) (node (lf 99517816152213) (lf 8265006135112823734324) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108003719927611542) (lf 7231916385199915925512) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3277079) (lf 891820484265033796) (lf 3277079) (lf 3277079))) (node (node (lf 2214846491) (lf 109963242962996) (lf 2214846491) (lf 2214846491)) (node (lf 105015575691422) (lf 1008906380545622070) (lf 105015575691422) (lf 105015575691422)) (node (lf 141302345490641) (lf 7305649320498383061004) (lf 141302345490641) (lf 141302345490641)) (lf 3178841))) (node (node (node (lf 4630814725) (lf 85771235573788) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 136354877866086) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5973286983) (lf 1008916276150272072) (lf 5973286983) (lf 5973286983)) (node (lf 69826572574823) (lf 7305631313796454940698) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1433745) (lf 126450682773515) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 9150566931048665137180) (lf 12819243183) (lf 12819243183)) (node (lf 123709085573321) (lf 1117015861346893920) (lf 123709085573321) (lf 123709085573321)) (node (lf 140754200477880) (lf 855780697632538666) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10256777031044682629126) (lf 119855828156506) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101717107957927) (lf 8855401024664405458996) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066955) (lf 7674728314962298044424) (lf 122610245066955) (lf 122610245066955)) (lf 3162411)) (node (node (lf 8191210140627843104918) (lf 125356540198966) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557171361) (lf 119852807847994) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504007331) (lf 891817189219811340) (lf 15504007331) (lf 15504007331)) (lf 3309935))) (node (node (node (lf 581639) (lf 1116978478823964700) (lf 581639) (lf 581639)) (node (lf 12416508041) (lf 8486313007608072929308) (lf 12416508041) (lf 12416508041)) (node (lf 114912455598217) (lf 1026940568519524428) (lf 114912455598217) (lf 114912455598217)) (node (lf 7584210993) (lf 999903581216423962) (lf 7584210993) (lf 7584210993))) (node (node (lf 5435957261) (lf 1026930675532202056) (lf 5435957261) (lf 5435957261)) (node (lf 11879702701) (lf 8412526040109193527340) (lf 11879702701) (lf 11879702701)) (node (lf 6107586627) (lf 855765302187819016) (lf 6107586627) (lf 6107586627)) (node (lf 17248952545) (lf 7674728336952530599984) (lf 17248952545) (lf 17248952545))) (node (node (lf 85232590831888008332066826) (lf 1117018059967332363) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076626847213796245654) (lf 9150620987438333214772) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 6493920523659648335884) (lf 1826911) (lf 1826911)) (lf 3424565)) (node (node (lf 1008911880453079196) (lf 12885524544) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14161584323) (lf 1117018059967332410) (lf 14161584323) (lf 14161584323)) (node (lf 7449927719) (lf 6493947549655459119124) (lf 7449927719) (lf 7449927719)) (lf 3416479)))) (node (node (node (node (lf 548875) (lf 13422362631) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 15301640268) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 8855419045659984740416) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121098343) (lf 6493974572352735019030) (lf 8121098343) (lf 8121098343))) (node (node (lf 1155211) (lf 981883684142137396) (lf 1155211) (lf 1155211)) (node (lf 26941055131661) (lf 864776895462899740) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 9150566962934502342742) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 104464342777888) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 136347495530507) (lf 1812111379) (lf 1812111379)) (node (lf 12282405043) (lf 819754093328646196) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 6493992579054663139336) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195149) (lf 891820491110137924) (lf 3195149) (lf 3195149))) (node (node (lf 103914654638235) (lf 109962706092076) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953559197) (lf 1080963973643862070) (lf 12953559197) (lf 12953559197)) (node (lf 1008928926440472734) (lf 7453178237092054122508) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3211591))) (node (node (node (lf 1597579) (lf 16107233392) (lf 1597579) (lf 1597579)) (node (lf 12148056197) (lf 136354072559706) (lf 12148056197) (lf 12148056197)) (node (lf 8486430125394151096454) (lf 8043744296414825070664) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130857723248842) (lf 891817189890899990) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 385041) (lf 100064014286859) (lf 385041) (lf 385041)) (node (lf 8707709976289488486540) (lf 1008892084881031196) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714443) (lf 8855464095949909688410) (lf 16040714443) (lf 16040714443)) (node (lf 16712130791) (lf 882809991575666724) (lf 16712130791) (lf 16712130791))) (node (node (lf 1243008891726479364) (lf 117656200593419) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 846777897163571364) (lf 7896107282434980642868) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 66526963769431) (lf 882806691161735176) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244315) (lf 936857580050448454) (lf 3244315) (lf 3244315))) (node (node (lf 6375596059) (lf 123157382692916) (lf 6375596059) (lf 6375596059)) (node (lf 175926222913568) (lf 9150620988537844842550) (lf 175926222913568) (lf 175926222913568)) (node (lf 140752589668560) (lf 8781397853597086302220) (lf 140752589668560) (lf 140752589668560)) (lf 3277151))) (node (node (node (lf 13221568645) (lf 85771235721244) (lf 13221568645) (lf 13221568645)) (node (lf 12282290339) (lf 16644030584) (lf 12282290339) (lf 12282290339)) (node (lf 5436416069) (lf 1026930674659786824) (lf 5436416069) (lf 5436416069)) (node (lf 69826438291503) (lf 6493992588950267789338) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1695883) (lf 963875882433953856) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 8855446047466539712540) (lf 16040452267) (lf 16040452267)) (node (lf 123709085524113) (lf 9150666049822886068324) (lf 123709085524113) (lf 123709085524113)) (node (lf 2105581) (lf 882809991978319914) (lf 2105581) (lf 2105581))) (node (node (lf 100615985488019) (lf 1026943867054456843) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505339063) (lf 8855419039062914973748) (lf 135802505339063) (lf 135802505339063)) (node (lf 122060489244874) (lf 8191246156226359771144) (lf 122060489244874) (lf 122060489244874)) (lf 3326251)) (node (node (lf 10625612834976808796176) (lf 12885426234) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 141300197630113) (lf 131948912148538) (lf 141300197630113) (lf 141300197630113)) (node (lf 6778806309) (lf 999903580276899852) (lf 6778806309) (lf 6778806309)) (lf 3359091))) (node (node (node (lf 1630343) (lf 94561892663307) (lf 1630343) (lf 1630343)) (node (lf 12416589961) (lf 819740897981153308) (lf 12416589961) (lf 12416589961)) (node (lf 110514207752328) (lf 1035951066443415628) (lf 110514207752328) (lf 110514207752328)) (node (lf 132507192107185) (lf 8781650062872800903194) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3288604689) (lf 1117002667811340360) (lf 3288604689) (lf 3288604689)) (node (lf 12953460909) (lf 1080958476085575724) (lf 12953460909) (lf 12953460909)) (node (lf 1728659) (lf 6272568599774962565128) (lf 1728659) (lf 1728659)) (node (lf 3187075) (lf 107764891713604) (lf 3187075) (lf 3187075))) (node (node (lf 120407194820755) (lf 94568469331996) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416639157) (lf 100060658876470) (lf 12416639157) (lf 12416639157)) (node (lf 69825498701903) (lf 7305577262904345001996) (lf 69825498701903) (lf 69825498701903)) (lf 3408183)) (node (node (lf 1335331) (lf 125357211287616) (lf 1335331) (lf 1335331)) (node (lf 15235342531) (lf 1117024657037197370) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 693635712381304852) (lf 131407143526599) (lf 131407143526599)) (lf 3441023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1105996) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 1032268) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768226848774) (lf 1008911878103760960) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7584129097) (lf 6272631657866327261206) (lf 7584129097) (lf 7584129097))) (node (node (lf 42334217805837) (lf 1116991671687872523) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351106279510458380) (lf 8855301932278463594524) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5302214727) (lf 1008923972731666518) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 8781587015776552484896) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 981902375571374166) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 8855256909476329340980) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 7674584199774221926408) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244303) (lf 108864402554950) (lf 3244303) (lf 3244303))) (node (node (lf 103914654638229) (lf 125355869110316) (lf 103914654638229) (lf 103914654638229)) (node (lf 864795044384964764) (lf 8412697182392592056374) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6510338129) (lf 8781343810401557757964) (lf 6510338129) (lf 6510338129)) (lf 3342663))) (node (node (node (lf 7158066364012550996100) (lf 16643981323) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 131956428636256) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 8855401035659521736776) (lf 1646665) (lf 1646665)) (node (lf 130857051963562) (lf 8191246163922941165590) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 647179) (lf 5100748811) (lf 647179) (lf 647179)) (node (lf 3288719403) (lf 1116978477548535836) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 1117012562812010586) (lf 1712209) (lf 1712209)) (node (lf 16577781943) (lf 891802892078989348) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516339626117) (lf 1008926172627337306) (lf 99516339626117) (lf 99516339626117)) (node (lf 846777897163456660) (lf 9150485879449511854132) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1549304248956297302) (lf 999900281473581064) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3277089) (lf 999913472794493008) (lf 3277089) (lf 3277089))) (node (node (lf 12819112095) (lf 136351522422836) (lf 12819112095) (lf 12819112095)) (node (lf 106115691421857) (lf 105558217064506) (lf 106115691421857) (lf 106115691421857)) (node (lf 140752589553824) (lf 7453250294686092181516) (lf 140752589553824) (lf 140752589553824)) (lf 3457381))) (node (node (node (lf 11074183301) (lf 981870490002604060) (lf 11074183301) (lf 11074183301)) (node (lf 15503646887) (lf 9150359765465805717532) (lf 15503646887) (lf 15503646887)) (node (lf 4899512329) (lf 9150666034429723279432) (lf 4899512329) (lf 4899512329)) (node (lf 16175194319) (lf 765696604954247194) (lf 16175194319) (lf 16175194319))) (node (node (lf 1433759) (lf 1026926274868150283) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 8855464061865049227292) (lf 1450033) (lf 1450033)) (node (lf 1008921229322158224) (lf 1080990362862747750) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1720444884563640414) (lf 999903582290165802) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 963857191810515078) (lf 1117015860944044043) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015642841255) (lf 8486511179185817124916) (lf 105015642841255) (lf 105015642841255)) (node (lf 999919527894007962) (lf 999873890375893000) (lf 999919527894007962) (lf 999919527894007962)) (lf 3457325)) (node (node (lf 123705863954589) (lf 14630469690) (lf 123705863954589) (lf 123705863954589)) (node (lf 9445602264933595480224) (lf 1026940568519524410) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 130307497435301) (lf 8191246158425383026700) (lf 130307497435301) (lf 130307497435301)) (lf 3252619))) (node (node (node (lf 9740205138888510980100) (lf 963864887586111532) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101166211170440) (lf 8264961085922410414108) (lf 101166211170440) (lf 101166211170440)) (node (lf 12175202411205714526218) (lf 1035953265466703948) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 132507057660081) (lf 7231889376796291186720) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805715085) (lf 117653516156939) (lf 10805715085) (lf 10805715085)) (node (lf 132504104607917) (lf 981879282807177260) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698569923) (lf 7305586267904576503816) (lf 14698569923) (lf 14698569923)) (node (lf 3252619) (lf 122058542874718) (lf 3252619) (lf 3252619))) (node (node (lf 981870491076804746) (lf 109961632350236) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12953526453) (lf 1035927976698921014) (lf 12953526453) (lf 12953526453)) (node (lf 105784551419033653416149022) (lf 8191020978444014092300) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3391803)) (node (node (lf 3422871587) (lf 12885934144) (lf 3422871587) (lf 3422871587)) (node (lf 1613893) (lf 9150485886046581620800) (lf 1613893) (lf 1613893)) (node (lf 135805726941351) (lf 7674566191972782178324) (lf 135805726941351) (lf 135805726941351)) (lf 10470121500)))) (node (node (node (node (lf 1335429) (lf 14630871130) (lf 1335429) (lf 1335429)) (node (lf 12148056227) (lf 126458199326806) (lf 12148056227) (lf 12148056227)) (node (lf 127007083520195) (lf 1026926276613275712) (lf 127007083520195) (lf 127007083520195)) (node (lf 1621361844068073544) (lf 7453250300183650320406) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 95118293049477) (lf 900819990092513334) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292621) (lf 8043681221830785957916) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 1080981566769725526) (lf 7449731143) (lf 7449731143)) (node (lf 8523817079) (lf 855777398694952996) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403111059) (lf 1008923970718318603) (lf 10403111059) (lf 10403111059)) (node (lf 169328347856916) (lf 1035926877187293236) (lf 169328347856916) (lf 169328347856916)) (node (lf 135804116066455) (lf 855777396815904776) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195157) (lf 114361960693840) (lf 3195157) (lf 3195157))) (node (node (lf 846764701413228684) (lf 11543756844) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 105565935550638) (lf 8412724203990356328502) (lf 105565935550638) (lf 105565935550638)) (node (lf 53332689952801) (lf 7674566187574735667212) (lf 53332689952801) (lf 53332689952801)) (lf 3178833))) (node (node (node (lf 2483101701) (lf 774704900767711243) (lf 2483101701) (lf 2483101701)) (node (lf 56628540137507) (lf 131956697071716) (lf 56628540137507) (lf 56628540137507)) (node (lf 40136939708425) (lf 9150566955237920948296) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177957) (lf 6272613645666841002010) (lf 16175177957) (lf 16175177957))) (node (node (lf 81605370723245044590002182) (lf 123151745236999) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 9150548916650155622428) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192777) (lf 1026943868799320160) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147481) (lf 891817190964641830) (lf 8121147481) (lf 8121147481))) (node (node (lf 810733704834072708) (lf 1080983764853276683) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1396180759362289686) (lf 1035926877187440692) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 6107586587) (lf 104462732165128) (lf 6107586587) (lf 6107586587)) (lf 3227943)) (node (node (lf 14966579355) (lf 109963377180726) (lf 14966579355) (lf 14966579355)) (node (lf 106115691323553) (lf 1080969471201902650) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789635) (lf 7674638245168773726220) (lf 15369789635) (lf 15369789635)) (lf 3342697))) (node (node (node (lf 1105927) (lf 1035913683047514123) (lf 1105927) (lf 1105927)) (node (lf 12416508069) (lf 810733699934355484) (lf 12416508069) (lf 12416508069)) (node (lf 5973286921) (lf 1080981565829988428) (lf 5973286921) (lf 5973286921)) (node (lf 16040911023) (lf 999900282681540634) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 109960223096904) (lf 1187857) (lf 1187857)) (node (lf 62126769446957) (lf 9150666010240467468316) (lf 62126769446957) (lf 62126769446957)) (node (lf 1080987069898621072) (lf 6051162634893771505672) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1720444884563640414) (lf 999900284157935664) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1269787) (lf 123154631475296) (lf 1269787) (lf 1269787)) (node (lf 135802505322647) (lf 8855464075059188760628) (lf 135802505322647) (lf 135802505322647)) (node (lf 794701) (lf 5903624713299868942348) (lf 794701) (lf 794701)) (lf 3309873)) (node (node (lf 123708011454621) (lf 16107044922) (lf 123708011454621) (lf 123708011454621)) (node (lf 5033730115) (lf 1080987063388209210) (lf 5033730115) (lf 5033730115)) (node (lf 129757741613220) (lf 999876089399148556) (lf 129757741613220) (lf 129757741613220)) (lf 3449251))) (node (node (node (lf 13490004101) (lf 1116987274916986924) (lf 13490004101) (lf 13490004101)) (node (lf 10994466657705893576714) (lf 819740902544556060) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698504387) (lf 1080990361923141708) (lf 14698504387) (lf 14698504387)) (node (lf 1085498367919390896) (lf 7674638256163890004000) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11879456905) (lf 123154631229516) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607889) (lf 9150566939844758159404) (lf 132504104607889) (lf 132504104607889)) (node (lf 1720468) (lf 8191029983444245594120) (lf 1720468) (lf 1720468)) (node (lf 3547567) (lf 107764488273988) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236557) (lf 123155772080156) (lf 18143888236557) (lf 18143888236557)) (node (lf 1116998273120780468) (lf 8486367065097252634678) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 123710025162959) (lf 7305586270103599759372) (lf 123710025162959) (lf 123710025162959)) (lf 3522875)) (node (node (lf 12013838499) (lf 125357748158536) (lf 12013838499) (lf 12013838499)) (node (lf 15369576645) (lf 1035933474257207360) (lf 15369576645) (lf 15369576645)) (node (lf 1108016365720846502) (lf 891817189756682260) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 12080734260))))))
set_option maxRecDepth 524288 in
private def p30529 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19a47f2424580ca091238cc719017d422e02480f5201142260839087894a0372842c1072107129c06e508185d6037283fc2ed01b941f633484c2a0f7133434250798f1a1c0a83bd04903a541d61f084788e5f1cbc05f4fe9857a3fa2837c1070e251e3e3c787998fca1e62389c0930586037203bc061017e1c4c3f1870300ee00147f65011820607923c8c0bf2022051a38bc0bf0e261c5c3f187d70e061e448378410a0e70d6c1d3507180da0b1406e506f800e01da836c593098941ae19c83a6a0d303ac24b905aa0cb123c03083e120c9419e0309065888a104a831c79f09851c7638e80bea0c302fc38987e30e0601da82fc061028d41762cf8f68a0b7112c37bc0610ded416638980be9fcb3f941724fed9fda09123e8c7e70fa21a3282ac06120a9415e383875c80f7018403d5055807e01ca80cc0e905721d0a807c0610082115c03a4ff78b3e13123a1c061201e1ec43a18243002200147fb500f80c21c2c39490188e5f403c12447158e4a1cba378c017017e1c54378474d8f621d32829c1fd055d1e5e3c087969ed302fc2628f690e251c7e164867a825b00f403080e902fa01d438f812ca06340c40e747118e0e1c42828c569197d413e16383a2a09b06c47ea838320971fb43bbc7e70eed41263928734a08f06f416883a28143023c07c82a701413ec63ee87868eeb3ec43ba47dd8fbe1f7238dc71b017d4116183831e9f730eac7dc87749f9f3f3c18e50438d4e15b436d5041860e0c7281fc1bd074d40f623184fca0770c241c14fdf81ee3f7a3f4c7eb0fd23f5238fc71f0fca1c1281cc3a7036e0f6a81bc4a901b91bee07a86faa06b01ac0e0834d02a940b6183902c8e9309fc05f87150e911d1e3f18746a0670ea4172473f8fae1cfa818c7350e0f1f5c383502780ca409a817c063017e40440a6502d863a3ea41c1502b8fd61dd2814c0d9074d405e3a4901705c53df60258f7ca04f00f40394fe79fce0b8a052c08f01491c0638087e90db5028602980a0a03b022c03281f5203a09fc39e90258fca1d22807d00f0e7d402e0ef83da814b03ec052473b80ca407237dc08f00920282377c73b0e861bbc37d87030f2a402a811c717017d1bde05f87130e2e1bbc37b87030f22402e8058076a0431f5c3c8501f8ebe0b8a80ec1f50489406e1f0851308314066039800302891c3e38790178fca1d6a80ac0952027128c06e500da01a02fa392c7d70e494046392900f8fae1c5a806c7191ef205123afc6fb0ebd402e0038412a013023c0524fdf811e06547ef47218fc61c82379c0630de5401e031803f01d23f8e03980bf1fc61c0a802c461080d400e04780a29fe73fcc39d5001835a05127ffc2d106cd3ff63f1873a8e5b1f94396478d8fc61e3238ac7e50e291cc639881d09ff71cec3f1873082eb02440ba46f3822602fc38987150e2e1bbc37986f70e621cb439281d102ce15a40a34ff9822e0552393c7270f8a1d027fbc14500e63fd63908ff38fc61c0a7f8c7330fca1c7a7f7c6fb0e853fb63a180bf0df61c6a7f5c3bb073d05e604881789fd307d41214179823e05e27f3c0bf1fcb1d647f1c7e30e253f861f285d89fbf01440504fdd818a3f6e06383a68d8f0dd43634fd987fe13f23b9c09102f10e862588590873f0e8406b839e8dff1bfc3b94fa99f521dd2102c205040e1a6a7ebcfb51f973f2c3f44fd58d3e1b6a7d1cfa30ee93f4e1838fd18d820c7c7e7c7db0ecb1f9c3b24fcd8f0e0eaa7e5c7010fb21b027e4c2d707553f1e18783309f8b07141d18fc381b6163a7e0c12b063d0dce35986e506e61b227dfc6e10d893ef634f86c09f7707fc01b4fb98e021e0a7dbc4e91f653ed635486da9f6704ec27f4fb18e021e0c1d64faf875a0cfc7d6c7830edb1fac3b64767839a0eb237ec767075a1bf43c34fab8fd23ea63f587629f4f0c1418f47d38fa61a327d2c127024a1a6a7d1c7eb0fb13e8626985b69f3f077c2db4f9d8dfa1dc419f4f9b8fbe1d9a7ccc2cd05113e5e34787cb8dc61b1226fc7e90fd61f2a26ac4d50192137a7cac6a906790a860fe82a105113e4e28d851502513e46193811b027d3d961f58f649f1f0e2c1974c81822e04fa63dcc7b18ff31fc3048615190131fe642860b18fd31ee63d8c790c1e31da7c6cbcb17a218545e74f899f12354c2218d4c9f171b8c3664f8988b2111c6a54f8785c63e1639d87e30eb13e0e1c686d49f03032406c81e49eff01bc21786b508593df603480fd01053dee3c98f798f8a1c9a100c0cf01aa00da0ffc1ff04021a6a291c6b50a4601bc255842e9eef01bc255842c9eeb1ac42c34f7380de1b1435786b108693dc625a80dc9edf1a3c34a85249edb1b9436641ed8d5e1b2a0f3c1ed018a079a7b5c10306013da63f1879e9ecf0b243304f65812a12ac24045298a521a4429145ad8b5a1b527b1c5a70da93d8611885de9ebf149429186b50b153d6604a83e51eb1162e252806f08c20f8c21745878b1603642c34f5d837216a4253858c9eb701a4080846701053d6625184809eaf1294232842c847308e411380369eab0e5436a4f53871e1b527a8c20305113d3e34c8691037606f41b24f4d8bf23cf27a5c4c7099e03727a4c6d91e8f1f647a2c7eb0fd105ce09381729e871a8c3604f4189da13bc01b4f3f86120e0279ec2030596096a14ac2df05293cee25d84bf18e5) (ReplayFast.packedGroup 6 0x13f28c6c2cf0541462e31c86d4a31312d4330518781f6136a8c2c3eb085d460e34884fca3031b8436a517f8c7e1a128bec6c50d1e176a484c76b063915162b9854490bf217c484493b89d6140242fc85f0ab624ec8bdc4eb09fd45e635c8364a2ef1ba417d867ca2eb13a4280517387fe140a8b8c38b04620cda8b7c6e70da945b637384cd0b6d459e182833e918f13a427f4895861e0cca42fc85f025604ec44a88c722ce45ae3bc8f9b208945a62de862ea2cf02240458384a2cb077c1ea51638da61b4433d51618dd20bec1ed515f859a0e8a8aec7db0d81456e09c8500a2af17042df80369f6313ac2a741dd9f620eb20ebc1dd03ae037242fd15710bd456608181e2a2af158c484515582760cd214bc2df052d454e3ab877aa2a308c4197514f8b7a176a1c3c307070d453617783d2a2971f743605149894e134c06e438986120e2281fc2cd207d451e032879520423fbc811800d0489451604780f701b9450e07d8055200507a608281e89b7f03b407080eb1b7d45061f0844b227f41e42095133896206cc28a91330a9207742c4513d83720414841412d80c6144c0968f7b029944ee02080eb08ae01d289cc5c30c5d41e683c8074a14b047c85245838b0644de278854ea26b06ec08f8170a26715240b951318cca1794328512f824a05c2896c4f10af2153a895c1190366062c0b8512987c6146c87150e98c7643a2893c17102ea049c2a75125851a07cc80b512380aa4022890c1b703d542a62e590a8a23f17bc2fa869aa23b0fbc1f6869aa2370e4c1975119889617a403c83cf9fe609121e4c3cf07921b5288bc4a5085d445627484fc87830ed41e086d4a2270efc0db83a2a22307c482a8ff30485443e187832ea21b12c421a510b80d6070406e471180a2402204dc03b08a2122403a8711013544260e18154a20f3eb41d5510587720e72881c019200544062de85d8a1870af40fa808b00ca408c39f90c2a11f01ac847467981ae078a33bc6790cee1b5287fc5b90ba543f606d84d683d316a40f450fb81f2014c1539008a1f30b1c0e290849ee307147b850f78cc243d62e18634a1e7195c06e50f18f021d12877c4b5216d43b619c8248a1d70ae42f386670ca13dc616a8f70a1d316f431a50e78b86180a872c6390c69438e258842ca1c30c1c1c050df8bd2374a86ec4a50859436e18e90d98eca1e141d550d78b4a074200bc1471ef2005a86ac4a509ad434e2aa8590a1a3031c06283a2877b0ef436a50cf806a101a824c59d0a1a07448248146a19b0ae42f386671f0f3e1c12250cb8a260532398c7b50e61418e3da9062a19300c411d50c78262087c01b4715828e1c540b350c587c610d2861c24321830ce41ce50bf8bc210d285ec1ff047542ee3838074a17312cc1f1842ea16f0b5433050b5894a10d2859c2d5055b12cc06e42a9855a1b4c15450898c7a0aaa80bc2b7202e09fa83ac2d5074541a607b9008a0cf1c84800505f87520e7282cc70700f540c60d3817d007a40c2826c63d055d407608281e4a0371c1c03950198f120eb21f3c3e907ce1a6a803c1af0f693fde0398ff520013fb616a83a48fd71db43b147e78dc21b323f2c10509ad0da61b481568147014405143698d720d8a1b0c3610d260da2379c1af0de51f8e0328fec8e5f019439747df811a41a23ebc1ad20991bbe03386ee8fab06a480345238a4614923e9c4931fed1f3e0469074825b126480d410f821e04b23e6c06f21111f260d4905e8f8f06a480c47c58922419a3e0c2bd203901ce030807280f3018403c407580c201d2121c065048509fe045827e82cf02240b3441580ce1052209c06708250266043809888ef023423b441180ce104220cc0670831105e0338416848f0194123424b80ca092a124c06504910536031814c828f018c0a3414980c605220a5c0630295051603181448137021c04d428181160a0223cc08d08f11efe3ef87d28ee31f7c3b8479d8fce1e723a9c7e70ea51bd63eb86f48f771f5c3dd47b58fc641623c5c7e30f811e263c587888eff1e2c3bf476b8f161daa3d5c7b50f551ede3e687b68df31fac37c47818f021f223dec7810f7d1ece3c087b28f531e043d447a58f021e923d8c7b10f8d1ebe3d887bc8f5b1f143d747378f8a1cda39cc7e50e711a363ea868c8df31f3c34645658f5a159200bc6f9002d1bd637a8016a06303a403090309fd301947f450018226018c80050b18d5e1b12857c6b10d913e660498f989f23015c7c842a181260a827abc06f1ead120604a84808153023c0544f4d80da3d3212dc06d04b50a2604982889ea3024c7a8442f80de10ba0aac06b02a9056e035815a82bb01ac0ae408380d2020a053c08f014d0566035815882af01ac0ab4173812205ca0b8c09102e105de0488176886301bc218443380de10ca216c06f085942b63578fbe9eef0fac7bb4f3d80da3cf2051c195014540c68188072a15706d47fcc06b1ff142a62e48036a14f0a643b487578f9a1d5a813c0eb204d429603581b502a9428e03581b502aa428608b812309fd427e371909d8d621b1284dc04901ea400a051c08f01ee028a21ac06f086942660dc8590a12f16342c7909589e215521ecc10509b10f461ec86d107a11e6e3c0879aa12702440df9084a123046401b508f836a0372846c4250a4d3d6e0278f5a9fcb10dc26240bf817e)) (q (ReplayFast.packedGroup 6 0x385270dc0d501a201bc035858f247e163270ac823102214b440d4cff80de01ac8dc461f9c560df430f8e2b01a603441ba83a51e45187e75e806b1e0a38e49218cff00d601bc71b844901a2030c0f58e1501d201ac0378e3700da386c35e80d5018601ec38585e90f5e136c331861ea4870df47154f059c560df475e850f1c560dd403780d101a60e9478c4cff80de01ac0348d5719fe143c6a74ebd80d601bc294881a9c574904035806f0a5201b47848f051c563af428786cb0d5e17a4492524181aa0344037806b0b1e1634358923f89e2149a91ec1eb071e079291dc0d50186135a91ccfb5246f0eac91ac7890fe148ce10782d704e948c6037806d245f16ec301522d8e121e4c2228411000e01d2915c62b0c5a17f2914c2b90fc51bbe37782449f5f06b47d752278d2a1a64106522587ba10ec208522383e248861608244a43f130485dd0bb0f41012602480f5010548760108029005e00d490dcf410a014866100842ea42f12cc21752158b8618da839c2d120e5484e1f284808a9315243b95211835a044c0a6520f80c606c438d520b87e61a6a125c2bd04951a0e02c8471080d19fe33f86cf0d0547a60d6811302fa1c528c6c7810ca143d620280570bb942d61ca819f034604643b9508d80d6055c01580dc9f0713a476fc6b90d353b1e3758f829c9f11bc85a84728d8f1acc363495f8d7214924a5c1b7236125163698711833e1c440ce49318b7a43a48c6862e924316ec2ec491b8d721482484c313026a0cd21fdc3fb080600da461c055015122f604a809321e921fe35791e88f7324243dc42a99056023c04982ef04520aa243bc229066d214e1ff846e905720ac43b88c310ba211c2ae8852879f0f3c03a48778ab2214e90488bc90570f2c42986eb10561b2442bc0cf019a0254049868f0d5e378a415c85310ba20ac1e5887f10ce023c0488911012e482443b894490a720ac429885690ef05846c4485792b248242ac894490a70f2c4a5892110a60e3c37280cf0196023c0498091241242bc0cf88770b123714766828f1dee0efc76f48539242252c1e586e5241242bc42980cf0196024448d858910ad248604a80910ace154c1e586e512961b24358891b124215ac498494b92be159c4a58de7812a02442a9495f8a0a0f2c06780cd01960e9c2c78ef69297257c49b856d1295257e2b4857312bd215e0b08e5e9057379c41588572412379242bd209109f215c2ad884e92a718fc36a482b90ba0e3c04a809321d220ac4a98e418dd2462a6f3d2090ab2207a6f1c6350c6e18e433047fb8caa19f21e5c3cb0ff60bbc6f14de58ac6157447d4de3871a1ede047809320991da63db8768905718544154d99871a023c04982f724053606047809103410f2e1e5880890bb0e3c04780912415210e35a908c8797210c1bb838f23ee0f2c1dd8d8110ba023c0498ec7052636ca42ec377071e47dc1e583bb1b02024c74f809501260a2c00d802d10b936061458095011e006c049802d241a21746d2484386ee0a2c04a801b012600b46c083cb0776210c6f18e411b31378e1dd8093012239047294d999bca393c42ed0e90475210e04a809321d2210c145808f0036024c016823b10ba085c6d28e9e9b031fdc015801b06ee04fc1458095011e024c01680911b3239046f18de70ffe43a411d882b042e3602720d20902c2207a6f3c28f0522061c72082691c79378e04780911aba0a3c1488de704d2378a906c291051a36ea6f8c7db0eca41026f2c08f01220a441468d869b4b36941478ea29b33024c6f28d9902fe060c6f84d999bca023c0498d6502fa3662905c1df033d482604a8091240d393e047809301223604726828f1c9d481e27585549cbb058472e4df3872237ca901c641055d379604780930122361471f81871bc9450624b91409be708a41584de99be637a28f3c6a3240537ce8f38df30306366a902cf9d0fdd37a66f48e44a403480419f5203867e1b04900c6ff0fc147fe87b8632a3fb02540489094a3f71a8c184831f0fd60cfa8fcc6a306123eba8fbc08f0122067a8fac02b019605528f9c18702fa36428f8c7bf0fdd47be1ff9114a3db157445e51eb8d6247a637286c89bd337a40c38d8aa3cf05f40bf8d6a9b43060c6d042098412082c34d51e5814a0e5480151e38b1e031426d51e1892e0f8420c878f8f1e11e28efc10709b5477624d83e10bda10628edc1130f21476604684990f69145e28b83ed08693a9e07580ed1d4d475e0de8170a3ab1a9436c51d3820647460db80dca39f040c8e6c1b901b9472e2598432a3930b0c14d91c783fa0a228d4cf4123514716026808298a3186430a8c509897183c309860b1895470e3238c568fd31fa43ec51c189e614641f7869aa37f107401b51b780d646da8dec485090635b28ddc1dd1e8546e62748526a0f341e420851b780de14a2343c10501ee35ca1a1c491088a41e420b433b86761a1c1a1474f8f021d3a8dac5f904b546ce2d484d6a363024c16680dca35f04340898d5ca35b04943b9479180c61e428d5c05b006d46a62e291a78d6e1a6a8d2c2b703e60a3413f51a3893e1794209470f8e1e0b8a8d0c1bb023e05728cfc4b1086546162559184a33b0c3c1c98330873b06f4166839ca3370f6c87c85b6a3330df47b6519784520cba8cac4f10aa1464e08c8170a3231a542ec518f89d6) (ReplayFast.packedGroup 6 0x49aa14ec06d00d2347415c82c11a56356414e8675105e0dd430d883499cb00a4672843701aa030c01484d700d216a48db8d570a26206a674c2110256231c034806b1a3233cc01492511a69169e69480d50186006426b84d923ca45ba26ec1b10653144c0a340298b4e01bc88185a7042201bc014832919d233ac10885a709ba04ac21b806f24b6367422f80eb01aa030c037806d00be3b1479682b9204e1c0c8d98d7f1e6536768bd8f589aff06c48ec44dd80de01ac26e4ce98b4e01bc39c43b185be0ec2014c029086e01bc674925a805301bc09584370052006439c840709fe1a5413485da8333066436a4ceb8b4e33ac037845f1d2535462c98e0899d70a7406980d100de01ac6bf81a91c4e38bc67583b3074533ae6bf81a900d601bc0d58e37042204ac21b8e471ec633ac6a881a30fe935fe21b80d50186135c2d3821101d200f46bf901b0e6935fe2c985a7042203a4068806f004a07440bd8d9d02e23632675c06f0422169c6ce8187086e33ac6948dd108aa3752675c06b00de35fc7b18dd71baa46dc6754d9d82f636722d3c2110b4e2552704c59f2495255609588c71035169e034806f1f122554108812b00d201bc0358cf71a9a14342988d4f106a169c3628e058d2213fa4aac06900de01ac67b8d4d0a1a14b4298861f12a9354636780d5018649a426c4d1b80de01b435a86029a13191c8ea48938d321a4c29548758d421b02108c29d10ea112c43a806f00da084422f8ec4842321d4037806b0422137622f8e348423137443a806f04220ca622f8ee884230ae443a80eb042206c44498e470ace46dc3a18339065233ae286881a865310dc0378e051e2e0ca449386d519d334a439c492781a6034437583a4923b03ac15c87b50f221c0c00180729127346443ac06f00d2224c723821100de01a443a8d4d00d633f4289806d1a3a159c48e8329236e10dc21e85e91a92249469486010daa19c4371892690eb08442b3891d065246dc21b8ce91a52111c037806b00d233dc36a850d0dc61b9c43a4ce980de01a44b5c44708a63512194c6d1065216ca48ec06f00d225aa1e3c6eb0daa0f1c2d944dd80de01a426e891d12d733a42238cea923b1374225806f1c111376108896b053a01bc26e91030da2159c21b80d501860ca42d984d689bb1b442b391b7086e0354061806f00d601a468d83290b66137433a8d511a9a33dc684850d0b3a24726a8c06d00de18042b391b700d601a42238cfd1a3a38e428989249a3701bc03488929a3301bc881496b92d60a72672c06f00d2112c7c4496b886e0354061867709b1249e1088567236e01ac034844719fa144c43ac9270c3624aa39cc45708be3c9a14ec29d0896339214ec06f00d23e22108c21108960a72382c02500320e4443a43c583ea1f8a14ec21100de496c91d82111a32346c21b80d100de01b403585a91aa23c0c71a8ec51d2603a422b8f271a521b5414e8ee90f8e0ce478b83b31fda19f43008f350bce199c4b5429d80de0f141348eb7007e01bc0368ec501a6030c03987030e0a3ff439c829d060219d479a85e724450a760f8828b053a086c76c860d0e770af439d4d5188be0842694c0d50186491c26c4d2380763fda68cc06f1a31346e037844b19ca169c68cc45f1e653396037925a842301bc03482111f110ca601280190652065c09f421180de01a410888939a62111c69a4211a4763394931843701aa030c037806d00d21364108844708a6346c6a29247112619d43008d510bce20b2449c893249a01a403780d301a20e8c69d489380da495243dc7390eb5084603780691a9a49ac03485a7018610dc06a84d924d2338c0148019080e169c9368329004a00641088875872a04fa108c06d00d234740378d4d0bd216a468580e3010e01ac67e81a910ea34a433a86011ab209a443d88930582127c68c82110fc521d603680691a3a01bc6a685e901c6021c0358cfd0352034c01382b910ea0a3c1448d2290eb198c02f887b1fce48c443a526d80d201bc6a684370daa491c935c43d1a9149a6061801923ca0294933c6410da934a603780691a5149361958025003249347b14d299a52111c69552658352074a931c06900de353c2238d5690eb102c43a48059fa62012930c3290da948ee91d8822a4bf1f6c92ec7651f4d496e22e845f1e5d3396672806900de33a4704c45f1c0933966728449118e382406a80d122f61642672c8c700d201ac672925119d507de0fc81f70df14946287881aa477164c91d524d871e04fa91dd2510c3e492c926843700d248ec6a952598b76176a92bc6950d1e149a92ac06904e9494e35a8cfea4a3492c21b806f0896117c91d8f2e8c0b1d9419046018c0a1a3c300510388be112c7814efd887e3bf2723c4372475367606191029b1b363472381831b3936360c3817d1b19492e22e924aa4631ad4918524f8d3e1b5a925c61f249649362998834a497110c034806f1a9949260f89228a48f00a400c863f080d476e0d691daa48b034c06883b30749490e7158d30a4831bf4822513f802a001489f523f8c7e176286dc38d05ee0f6a715c44508a23bea70ac6430da9187e70a861f1c56490403780691aae11147994e2b8c3e12dc78288109c2b187c25b8f051c561ac470a4f0580de01a42384ebd860a436a71cc06f00d235642f68d4c8c3f490430f4e2b99fe))) (q (q (ReplayFast.packedGroup 6 0x48c0ac533b820a07ac99cc0d909b54cde279869aa66b41a4999c05503414cc636786c4a65f0dd4365532d8d4a30d2995c2dd05b21c62990c6b526414ca61288602a527109494953278d6e4c82992c63f24b14c8e31f85dea6431094301531f8ab632a2834c19d20d206828d3c5bb234d4c7611985dea14f429c18e531b847a4c6618286a306794c5e8558f5ea62b12b42c748e38052204246fc8df0abe238a989c1330a014c4630d861116cd46462af8b40967313f4367919094c72ce4531530fa012068a59cc55f0ab22ce2986c52f0a6627ea8fbc0c1019607ac8fb530b93fa14c450d4e8d9d1a3c842d28e909d1b16742cd8e8c9ddb167c77653099d1e3c7c2cf8f22a60f157c504530585be0eaa981c55b194d4c060978ff103a13f4634f8fd0a5ff1adc12b85bb0bfd48de91b86d8a49f15cc92752fd8c0617fc259842ca5f748dc936525189d2494295ec2df25794be63f08f42a5ef087415852f58c8a19f293fc56b24fd319e2af855918cd31ae635855b0ab231ca635cca90abe31aa979c2650c01325635b85c70d352d262b9856b19292cee59d8ca90aba2b4259dc5590ac22b1a531cb3b0ab62d22530ca6114c615745a44a618ab2158453052f18abe2e42977d2ef17f6156c60452ef8ab2157c5fc4c6d98da156c65152ed9e8213f2975ca910ab22a4a974c45908a6111c79252e78ae63242972c53119214b8e535856316854b861f292df80b2101a96ec4eb09fa0f94203805909fd2a662b08a98a5b7170411085daa5b3157c56652d78c7e248296ac6b50d354b4e2b08a6aa5a34b4455b855f15a14b462b1856118e52b4e56985958b461654923c3ad246a3ed2569cf4323761f642cc924695632b4c2af856115614b3e095917aa59b4b24965cbfb0ac62a4a964c55f0ac22a3a569cc6d0ac62b2a55ccab918ea158c5694ab98abe158455c52c7997e157c63e4a5f94be2cec2b18a6294bf157c2b08a5ea58b2cf42b18a64a58713ac02d92c180ae140295fc63f07e54af610b8ebca4eb49d4290515d860a1f448ae52bb839a496a95cc5131aed1ebe3d78794a56f0c1435586f8a56b2d843068b66a5670bec1e947698ed20c8238fc71f0d094ac635b8366a55f1ac47df52ad89e2246a955c2171f9f3f3c7a152a98dc21b1a83fc2fd20fd1ee635a84250a41174e10b85b9060a1ee42e952a7842e4a96182831ca4170fc490552a38dc219ea950c21706414a7e266867aa53b014c801529b85ae0aaa94cc27b252f426c1595295894612bc3405271899a49c2949c6b50bf94a4634f86a917493f3e1828fcea51f0b54340528d843a0aaa945d045063e0c145ba5289839a28ca910c38d2441181630286c0a50f02547a084fd09fe0f940998036a50b28cc941c53313fd4a0606c83a4a123025427e84ff07ca424293fc56d1915452e34f914aa4fb0dc41b0512ba25616ca479c02911e523be01488eea4f70b3493cc1bd074549de37186d4a4eb1a542fe527389e600da938c6e70b5d49be17982b2a4db1aa436c4fe184ae18027d4cfa921c10fce1f98fe0a4d7082c0fe85daa4d31a543478520a4c73e9c92fcfab0db1496e37e8fa6a4ab16ec92651b385de46ca928c6b10a410a6e13c829b04ed493635785fc8c0b18143ed524b89ea1a6a923cf451f69418e0799062a48b1b9c2da523b85ea0aca918c0d703d548b61c38fa920811fa63f486c0a4430bbc159521f9e8a3422906d25f1e8508de11b85dca3cb06cc06e4889805222228f1c22d0bbd474e11685daa36b0bbc1e851b3845a0aca8b8c2f1056545a681d913fa0961b62898c0ed243d3f5e3548fd6a18f08bc8635049835641226a8c0ed1aa1440e076922c9b4b48346d250db894e478a1a1c0ed068504b60d8812ca0f7127c898473988961ce2498c6d3126131463058c50a0e70b1c8e9454589c61512813c6e720f5026e073809a8fa703c43e94ce9837e33a280dc6e921b53fb60da81569f9707048394f8985a646d27b4c1c51fd907a60dc81e89ea318fc8a74f3586ee45c2796c63b22d115260df85489dd31b8c8574ed985963d42762c5590abe23e275bc8590ac623f2749ce471189392e2f686ee9c8f022404583869c7312d416780dc9c6f085c14c4e35870a2212713c6910d891c5e38b8001001e41e2704d13f048d375e34b86029bab16f431d85da9ba31a641b340a781f6029a377d13f0ddd368625a81c50b19092e0fa824a97c718543078be2830f061c6d08e4a9b3b041c08185b09b27185c308861b199535fe7c4844b24b5312e30486170c2a314a624cc4d189631221d0c5150741152609385489aa3116c2d284c49a570a141584d1d89d6154268cc1bf2325342e2e3803699fb0f8c86e4cf38dd21a02675c1270a9a1dca674c4ad0a961632672c11f2069338e1ca89558dce499a1a4c11706920552493c1fb04b51fce3358f6880bf17b4910402980be00a4225806b00d2111c67e45a79f961b5a206c5390b11102e32a8600853b06a4077879080bf017c2258028830f061c0be8d92842345ec2c4405f8052017c108850f12a9017e014805f081a102c41692531035017e0348211025633946858ce9005210dc02f83391a7e0a7421e8d490b4e338c0c387f5248a068a14ec0691a16354c6a88823124e16da02fc7f3035201a4086843700be200414e900d01e2038c6a98ce30b4e) (ReplayFast.packedGroup 6 0xc1c7e8483b921a208a405c8231016187c358945a9017233c41a88df120e20ec4054907a8ce208a41dc6b9236e159c41d88010ffa01b4034890691b73eac82248cf919e236c30f8834920f48e4919934a91b7237c46780d301a201bc036856728be236c35986af0d620e944928f170bd23b0246dd1b71255233e46f8947120e159c41191b7119e15b446d49479046241c2cc869d03ba1b02483c7e9107523d62ac894691bf208c48388df11ea519e297881a91eb208c48988f50fd2241aa32c77728c1518e3058826922f156448b5461860e0e0a47ac82311be517c2af88f4a8bf208c2b689138abe244aa2ec15f207524b6411892d0ada15ac48b545b907624362b6881a920f466441a48df91be1ac4411855f1219237e35a882311be24062af890691bf00a446f882301aa03448db858d231e0ffc2af860b1201346e92b8d1aa8b316f431d83ff0bb1515e34b868f06cd4f4e35493d2a8ab0c2419e54538c821ba417b867ca8a30ffc91f544f87fe463aa26c63f12430ffc49051b3871a46caa06c63928194dc61c59370a82b190ca0a4fed822e3fb28d4c03523514036031900c9f5f069c7d746f381121bcaa25c1a927d1440e228804100e91d063a0870900e600141225079a20611147bc87c90026000c83c51db8112476aa24c2f3045209ea174c2f505d20372a23c04b0105465e1c89196a88b176496d83faa8870e4436a544186260cc2a1fc105206d50f631f85daa8770b248e7523b813a48ea459c63f11660e4c11885db0d2e45529ecc73927b23522a1cc1510a4e4f8429254378da21a12a1ac36504be0daaa19d3bb278950c61a7869aa85f024404a80cb212e379aa16c53d1fa950ae1308366a29f1a443498128916718fc459822d229d50a62dd94278d6e095c97e54258b7e0ff42ec4b1f8c262c7a5e6c55b17994fb634b868f06c94afe127820c91e71a5427e48199032156c40f48b38c7e16f42ec85db07fa10141078221257e13aca128889005223cc9f688b2a84b48249d954238bee1a6aa10c38f03be068aa0fc5670b6550760e283a2a837153c2aa8583037e0372a0cc6b70c05505e27584ef0ee550562e082250bb5504e0639230991f06cc3b94b499692323c65454098b7a177299bc6b9266d04c61c981a3033e04c4a04525fa4be41021aac3550d353fc62bc9194825f3fc40975411851a0eaaa07c3fd2439503632a8630a8170a3487053eda73640b4820827d02be1d8c31885511e8a19142b386dca7cf157c5e852bfa7b64f9c95f81fd27d9492e35a924aa813024401b54079db24ffa9f7c09527dd5016368867c9dbf4eec76f5403a12a154ca00c4a70b1d4ffe30093871eed4e4e0b693929dbf13c476f53fd85860b2431853fba39218c29fcc2c305114cfe062933ea7ef06ec0ab4eed80b61762740ceed1d014fd62c6891aa7e706ec08f8154a7e306f43b953ef87ca00da9f6c0db05114fae0a3800b0f694fa60868146a7cf16f431f86310c6a195c95fd2bf09010fc61f88480a7cb0d9c1b193e38382055a37ec6fd06394d9e06293668a831ddc3e8854107054c5698a8554a7c312c4217416982d206740da8128a7bf1aa48b353dd8a26476a9edc5bd0c7e3cb431a81fd27850da61b48360a7b310f46a653d7a22e485c33f53d582260a729e9d2a50fd6459a9e8c16b0aa138a67148d351dba3aec3e38e86a77b1a149de867ca4031a7c9008fbca79f1adc9dd869aa79b0f8c9df530d8c7e4f0c796530ba61a4c2a9e5c3672793048c34d53c78886117469853c58d72492a9e1c6350cb20a229e0c131006d4efe1888313006d4eee18a93baa72b01b40699394a77b12a426b53bb862e00da7a4c69f1e91169e34f85a6923b019448e53b985a6096a9dbcef30b4a3a12647c56d191d412e36d904b0709256e4848335062200da496c95b128e15a449653b58d7213d418b869aa7673d0401b813309fd4ec634c8362a27f44fc1c24a199432289c2b98a1aa75f28c49d6c56914491c5e0338716a7571aec34d53a982d615529d3c38120961b729d2c7710fdd4e8e08d811d0d354e8606480d903d54e7e18b8362a73b06e42c7539b9f5241029ccc307060a2dca9cbc5bd23a718f48e9539580d603441d18360a16b075c06e809d21694e4e27c8550a7230274157538f8c7a3b1a9c6c4b108e14e2e7a2926ca7131a6427e53878d6a17fa9c2c6cf0b65442629391090a414e0e34f86a317694e06305861516c94dfe07d9122a6fb28bc2ad8a14a6f7031c06283a4a6f3020c138537787c610c29bac279238a09ca66ac60d19a94dce2668470a6e30ddc8b0536f8ace3ed29b6d359065d1a3610b86a9254e4d2c182876b0a761a329b5d2350db14da635787caa6cf03242c847018ace1c029b2c52f14394d8e2af8b3ca6c340240cf535f8d2a13b497e535d8d6a1a6c685c5c51a154ca62e39328a6b7156c63a47e98d3e1fa2959c6e92565452e821914b0fdd429e18290a6a6b3087c1178036a6af1adc12b85c5083e180a9aac7530f094d4e27985c525a94576351915ca6a31c643d68576a69f316c2b98c74a69b057c0ce487f86fa21fa646c56b0ada32329a5cfb51f564a92853c217214d28662b5856d14314d261808274a68f106c1fa53458276068a2c4c4ad0b110ab603782aca687447421a53418192163a7a4cf490d814cfe06c84d6a67b)) (q (ReplayFast.packedGroup 6 0x38848d28e1c9a230104a8e8d111a4e39cc71e8e0d01d63fda693c0e900ea1c0c390814b1c31344674e8e711c2e39340778ff69a0f347c688951d1a4e546c683551d8ba25462a8dc0ef22495466514855b141d545e24885a508821312a35c48328d554261608076a89f54241584e0f8caa513a706ce0f1c1a544e0759124a85f1634a1780dcaa230404a2348578c721b8436286d52a22544c42b88e30dc21a3ca8a91490afa1abc35986910c7213f47ac862f0c6a19d479e84fd1eb60a8413a55158c724ff432c867caa271ac4253933f0b1d544647186390dc21a1433d871f0cae1b1436686910d62215c8e7947f1eea163c0df855525ba09a46ea532d8d4e4cb2a87c129006d4b564fc855f13f929c65c0856314e146ce2278f2e9f4708846ea4df389d24b526f7c4610bb124e63c483aa926f095c13c4905812a024c872488b85be3ee2427cf431f463cfa0c3c08f012637ca098c1871bdd008e011808f005e006c01692091bca222c098884e91ff24142ad8938911f482444748fb8c8646ca447c88f11fe156447d488f8ab6157c49b4819a4122062445c88f0ab6222aa84c01b005a5422a86c69909fd36061c9813b1b01542e09d81e49bd703340658deaaa130bcc11d542f819e50baa83c6d123ed541604780930d9e1b44158550385e619f2a80c63d1179485604a8093242953fe34986970bf9480e0478093240553de27192b69bd70e9ca7b4d8d8d5e439a670cd8d1bd5337ea7f8cdf051a3382a7fc28f0522343aa7bc3cb29ed375e3498dd6a9fb35842e88d6ca9f71b3c8ff4911819a032c1d1486790ce158c4884de3819e033404a80931bc553e6017801b080d53de047809310560e34177914d0d9e0aba8a6c38d229953d612b86030d2e0d8aa79c6cf1179523601a803306314bae320918099570e2c4844bd58aaa52342a74a85950a2f542b08a82950b15742ac8a8495932b242b08caa98134bac2b0855d181153c62af8563150953be049809521d108de3218405046d400e15880f9200553b61c8822905554dae9b583ac919f233c1d654eb81fa4712a74c60b1489539e7fa8148a9cb4e045ae860f16bd538e1dd8f68848f07c412354e183be16caa6fc2b90489537612d8270a9b7040c159510381da440aa6cc60f147d535e4db821714815356a1d867aa75f13443424a1994324ebc51d40bf81e602faa69c63d0b8618c294dcf3f075609f494d54d186c60d9c0e093cb1f06055aa67c4eb09fe53362aa8d190a9d532e2b18a0ca19f007c86754c98c86176aa63c0fd03c950cea198036a87712d4a1d54c586fe09ca1f8c4f107e133de030806300ce33daa61c0ed01d239faa60c6d3033d415e82b9054a60304340d49300990313a446384fd00b23202a5fc8c7297b016427e540d8b865032a5dc119023a1542887c36f221d52e632a91389d733bc42f48eb8a7631a449d854b78bd251da725c49f1c953ee67dc8f3e9bf316bc08285b29bd737ac6b74df5a1ce19826f7cd751bde05fc6fc4deb9bea05fc6f554b5807e01d20b3c72d02cd52ce018813e94a7156c52954b18226051aa57c38f0c761b52a53c5bd0c76529aa56d3a3027d52ae0898166a953197c1438630a94f4ff484254a5871e067aa51c209051152862569212a93f13fc2778156a93b0a3c15b82e0a9370fa4203549984123e6282bd05705c1525e2f486eea92b118467e54938d461a845c15491818a036426c548f812e2672a44c01d291152360df8170a917070c0ad4d85811602246c240bf857602faa44c033080d521e2039485806a00cc18c83e694eb29d42ad8a72a0ef06a483b8144a9073d6c2db532f8d664cbaa40c3950c7a49daa3fc6e30b6d435e07890d6a6133a3498453f7823e4fdaa3ec04b190151ee07e81eaa8f312ac1f584348f7b179c91187450f7a1872a3bd147082651d600780150fc551ce4fb8a3b039a26229f4c63f22ed237e31d88de8683018c03283408deb1c9437a84e527d151c608b8158a8df07040ad510b86e20d8c1b3827907320be4885546d85a6249aa35c48f098551a602d823aa8cf04ac46354658d621b2a8a5c52f2295517e26686e70c7219ea8f8c5c50852180a568d1f10db52a4e34c86930a492486549892123322b42490c9210c76248456586390c2a2b3aa27c5c30bfd497632b8630a4670e6c1e8507d871641f2902c4bb155d451623f854e92432484549512984ae09ca490c921159a4664568860b0c262b2c5508aaf0ab6513c560492190fe2b448418acf0c36185455089211595432e27a8526a1071ba417d87fa86db0db47e3507d86da443a830d02b0705404e02d93ee9a0703ac0798d029fa31aa49028fb49a4706cc04881052025251e0c681b302e200948a2494381e641f2496c06120c124ae0d8850d27d12496248850f2449245e0808069038a420a489c49707c21042486c4612251082e144820b0c5d241e0d6814687870f0c1db86d491eb06c486548df8b7a18c2467d4650f0922e60758074911b1c2403a483ba2d60e0a3fec88d1076233c3fe88b90fd1233e44688230ffa14bc8bd8916911b20ec3fe888d1256187c45cd17b12592236411856d0c3e45ec2ac894290771ff4411917b11e91ff641187fd122503860708d22900b49743f647fd907622343fe861f104620d4353852f02562012446c61f0256223449588b9120e) (ReplayFast.packedGroup 6 0x35cc0818d5f006a06a4064842f086a10dc2828d75296a169438187090e421cdc0a592651ad60ce41d4937aa223123c24884931ae235bc6bb851928f1441604582bd22221f5419c8493092a35a46b58d771af2417e1dc8f68a0af0adc146905f20ad42960d881af0356356c6ae90a51abd43c61688031024a43c434d93c50d6a096a878c03105a217c4710825aa1771e347108f4d1e7a35bc2f08cfb082d4176249905c8f473d2c3d1908d892a35ca3d1c2bb086e164c7a58d730cd213143d18650a0f744146b4506f9ad2097c6b050339a3e35827f5c013002a051c39382449fbf1e4c3ca8f791fde051c775c01104891e7e3d0879f0e4a4faa773c06901fe0372688c0b1017612442478493092a35bc6b88d771af20254a3c943b1a22359a771c2b9057a359c8378d649dc30fac7ab4ed387ce46aa1a8cd6906a2356a767c1c302ad3ace01f91409d6312546bc4ea39ee24ae26dfc49d1b7e35da74fc50f1ae93a7607680749ce7206407e80691d3a0f846b88e9f1ce612bc75185e91ac60b4c757c0dd1d4f06dc6b54ea381fa39c40348491082e14246898d769d3b3a7474fcd79128639f274ec0fd1ce212447398413082217a4282850f0a12358c6ad8d7705a606d425a908c9ce7206407e8e7100d212443ca90211fde1e8474e8e7b1ace39cc73b4e9da0421e847388491096a35dc2cd8e771cfb359c73dc26f1ad139de079866b098939ce2cd8d770372037415a82cf05a635946b181f50bd20912738c4411ae9393614682e29c7b0d446b447af8bca35b4a7e843d23461ebc30e474f857e09fc3a786509c474d0c6b74e21869635a21e2c08b0789387e6b2839d1ab9348670b8d209c3b005402f4e199f0a092270bc0f3058211147254e0d851a1f02703c8191ee136fe24b84911ae235cc04a89169b77199c2f38819057243ac24f84950942126c6b78d731aee35c40e28dbb000a07d46b282cd122e33746bd807504921c2c19c875f20660e926ddc3eb1aee179c15c82451af633747ab851509fd35ee7fe870300f5345e33385e7057207bc0068d17048907be15c80650fc63f9c0f781f505163e646b24d278bce0f3ca844d2199ba347e1368d688a8f35cc4a18d6f1eca151c6b54d17a31a1d123d1c7b10f45151e6b989431ade0fac03781a51032345c6ae81ad035e356c6bb851b0a8e51e40ab815b003a170c9e74d178a9635dc0d88d5b19ca35a268ac1091a273dc46b543cf800200341e74d118bc206e4258806f0bf2358c15c88190cbe44f406e8d7301fa337422e80771a2235c203bc08d091e01da688c6231ad606e416a83c30745343e8788244928719a415d80f30886124483d878b0f3e250a683cd67057603cc2228e4b1ac6341c686c25f1ad1341e6b384450cd212440798d61007e01d438687a51287250c2af84c49a07111c6ba4cfb889235d267cccf91abe3fac6b54cf9834e4fcc6ae4cef8bda0f7424f841899bf45aca304bdd872a3e62549c395013a068a28fc2fd0d0a040413d4403880635242228f28880710e421f8d52807717e4259803b086a51e41f790e4807700ec20181c506ba070427485248a2f190417994ec88073e24103803b037a071466f90e4807717e416984b300760fac8c29479255e18e4313840319de1b9c33986711526054c28b851f040a3e22549c5f90966189ca3c8a9317ba1ae41a383f10d352f762fc94790c8a3e2467c8519038e057c9848cfb25222f7267dccc7197e182c6614bdd8db21fb43bb8cfb20762f6c5f0860b17b933ee5cf8ba50c162e8228cc5150a32081267cd479037206cc66fd1951ec92a4e2fc9479230a2a4c2319114952717e4a3c82d319e245e466f8a9299e3249c13d4cef85a617e401d83eb230a51e431c862708064abc2748f65231e16142a8858b036616bc9848a33147233b63058a3489873d0c5d54403819601b42ed923f0806249c12f84c2839f03a40e74cdf8b0a3d924a3c51f0d351c8e1cb86d48987054c244d3bb22f112160a9895e807700ec24244838906381c2438d72890712242418d70890b17e425983ed886a431402ac3ed09f900ee31c85f905a612cc03686631a0e1b4433986710c6a1a5c34783ef040e10bc12d833902a645e4a1a82670556349c01d80551c1a3ac421b8505034a00fc03a8d110e061d1c3908485234a052c70f44859cfa06e47b740559a4233e42618d14807710dc1f786970d2a00ec02a84851a3e130e28284c319f648443919025234a3492261c1bf1edd12166788cee80ab02340d280c5007e0154076848f00ea24b438687a5098612144a382b71b66448c76749479b76448c77040558196337c0758dbf1dce530c7ef8055128e543a66fcd031da500ee21b850519be3a9c6768eb3011a123c01d4ced9d3e0adc751403b80c206940628719125a3de401c8003007640240a68d7a99bf02340d280c51a1e34346768d171a260adc031848f01e63f9c8918cde9a4f0fdc2394d03a24a3b8a680c0ed217651aa67dcd011a064492678ccf11a4e33ea706c0eb01da3baa693c0f32249341e28281a50bf20b4c259866321d218d434a86970d1e0fbc103842f04b610dc19c815322f250d413182670d0a162c29281b9037e16146834d1181d201d438187470e42052c71191a51c3d341e6838d111d5e349c73b95131cf5349e01f80e900ea1c0c3a387210296)))) (q (q (q (ReplayFast.packedGroup 6 0x178408f8d5d01120bd420b8f7b99f61bda20bc02b004a004c06e81af034e35dc6af8687239e341a17ac031056a0bd47bd8d79235e096c20b8d5b0242048c2f84417a0ee35bc05c810b082e487674f8146882f00ac15a802500263dec6bc803105ea46bc12d865d01ba178483b8d6f017a02bc3958f790f2e1c248ed84431d3e105a8edcd7302023374225807aa35f450417a4eb39ade096c12e85e125e635847598cdca0ef0bd483b8d7122263dec6bc5113806600c47c485f90c4e0c5c8894f7b9ef60bd283bc2f5228241da889d3c520c5421e012802b0202421a83bc47505ea0ad4018825b1f12170c89c86370c7a0a227bdc2bb1d4505360a68f7b122517c62f8942285eb358c15c8d67002600ac15a90771ad6009406e82bd1aca00c47cc82f522bd41de0128d631dc635cc15e8d650572359c6b582c11af202bc15a810b002612d46bb83a722260e8c19c83171abe0ea41dc86290b3e4f2c1af90771ab53b8e1608d79002612a4771518d99f20d346b540778bce0b0412287450f4a1e0403b5037892a127c24d8d731ade35c404a87cca00300fc68ac25d1ac10d563cb8d6d01da004c2608d6f0922545c49292250cd2356c28285091af235dc3138157291635a418b812306a9130621b85a5098235dc2498e76898310dc2d28e77092a34546bc448381da12dc6b88483091e130268ac06f1032345440c806f1ad602047b84d15839212dc16b8d149d4f12cc00982c910323b9a73dc2c9206d14d629a83e32439241e24a81a900c603b42d2866508b21e7c2624535896203c6463842c8027241c66e80f1086e004c6b980c50106013c2278d6c8653116c6ba40f1802635cc0d28ea71abe35ac0e081bd038a356c8d78d770b3e35d42868535028d03b607680f106511ea6045808d2002359229ac72b0f5214d2009c0131ace241c73d8cdc8027241c66e80471abe004c6b181a5057203bc8ed843708ca35bc2f4918d28ed476ea48890719ba347c8ed8f5b29fa4c8c4ff51dba3b635d42238d6f118e33f28edcd6d08a635d2483c90701d23a9c6af51119fea01ea483cd75222235dc22f807b0e061c846b581c1037a356c6ae850d235e241a8d5c62b1ac9349e1608d26a343170c31585fea31b12748888d76a00318ac6b8494b81de03ac194cd5f008e3372009cd6b231a1c8480081a5038206f41948d5b235e35bc4a581471af2004c7c44329834a07040de81c51ab646bc1948d76a31b1c0c8c690b29f0b0aec7c2518d9d4603ac8bcc07b22d7117c6ba50019a1a358475180f319ba00fc19c80eb00e61c0c3908d6b038206f48008d5aa28338846b55111838a35aa882c513082d252e6b581b71296357a859c0f319b93a8e8478d66929703cc0e28d77094206f46ae8cdd01d2252c7515001a0023572847c2631ad13e1633382e49297036406280d119ba02bc15f82bb1aca35ac6b3894b038206f40e28d5f1ab646bc6bb825d1ac200fc03987030e42194c3e44ea3a3b6194e2868d748ae301bc40c80dd23620ad416882c71aca358c6b381f51f0a09143a2878121d501de160848d0962129425586531aee35cc6b8845d01da01dc2b884c48027080c6b281fb1ac200b4013908f0bf2004c7518d6ea11f141401a90631d3e35ba83cc5f920c712cc21a4eaf857e35e415b8d67002641e2739c44b017a02bc15a806d10320f8473985e11e7a096c4938d650062358415b803f1ace01d4381878d082214147578d5b0a2641e47b88d769d5f07040ae4e73815e450401f906e9c13112c2f48e089c9b12f42b181d08f5f040c84743dd9ada0f743d7487b84ca250c6b34047808e03ce1338d68808f35d485980471ae6206403480f304370b546b540f39d4e50fa023d1052166206407e80691ce635bc25990631aca3abc8598d630592359c079866b1a3e07d415e8d6d1ac253f4023828d1c9a21ec10d50b3a16644166ba804f01fa020c7ad84631ae639cc6b750b39ac635e46b691051aea114c68f90b2a20b199c73e50b39ac253f43de5063896603f4034894b1ad53e1640c85e90bce35bc8598d789a4319a407982b505a20b346b18d651a42358439d8f851c99354604581f524511f161638d6a868719a483140138bf235bc06f80c9018a031c060801319ba040407e8ee71ae6357c6b3866b056e0a3417187610f4a545c6ba40138bf235bc06f803f089601d43818747002646946b34013820e35cc0098491092a35bc2fc8d788027040c6af81071ae6037c06480c50e421e3401f85e1011635446b7844506861f1474e850500261c2439b910501720afc6b58d790be217dc8888d5b0a2605146bb83391ed2163c1d4859303a544461ad815d02424f22882c0610faa1ed46ad81a71aba35ac1ad91a09aa3040c6af81071ae600fc22e8e9d0bc21c0c3868ffd0f4a44146b185f91af219946a88d74a20b07cc15e82449fe73fcc03a507981fe337401f81031abe041c6b980df018e06a48828d6320f2123c24891111ae235bc12d9479067214140398ff5029541e606f80ff19ba041c6b981031abe44146b181a9007e032406390791ade45ac12d833900e61c0c3908d6b02960d5c1ae8505268541e60818d5f01fe33740d4808b00c2041c6b980df0192031422290790a2652d42828d770e061c343da87a5057e35ac6bc90ef0cc641b6836858ea2d7037c07f8cdd020e) (ReplayFast.packedGroup 6 0xcc121842f06aa35cc2328cdd08c235b4020811f086e10d42828d5b021609246bb81b1028e3de4384807884930d546b98025005609246b390f91ad509260198243085e0d546b9846519ba047c6ad80250056004c4a582490352357c6b58687098b3dc43e743558066090c217811f1ab6009401583550ca602ec0d48d5f1ad641cc6b38cdd1aea03b421b807b0cd61c343d285a10989194e0198243086a047c1aa8cdd01da10bc21b85051ab6042c260d111028d0d560198243086a35d42178505023e356c17a810b008e357c0d48907028e35e43958ea70f4a13046b342498066090c2178437086a141408f8d5b05ea042c0a387911ef200044464243823e356c17a810b091a12c425584a51aee35c46b981b1011a03b43c8811f1ab612c43298d768293047c6ad82f50216052424684b1095612946bb8d711ae606c404680ed0ca640ba0a4c03301e210dc0a48f790e120d5466e82431ac609246b38557929601ea241c461201e35b2194c495222635e2124c02b00260ca416287cd206e155c6b9424386aa33740a48f790e121ca47f7843705ea09241218d6701620ca21aac1490e561e9421b804708ca118c6af8d731ada35d42d2848306aa359c1948ea71d61090e21b82f5048601d2124c8b9048700141214149886e047c6ad8033002635ac3d780ad017606c40d481ad1aee357c6ae8125024e1e8c6b18149086a092488f86870f9f15c46bc4149823e356c0858505029109261948d6705ea00cc00984350bc2447c1248d790e8a19a43d2906c8f4702b416887a28f5f047c6ad810b02890ca63e2811f1ab60bd408580250056004c06e87cd1dce037c0818d7319ba357c0d48145201a3de40008709065201d23d1c02b004a004c06e811f1ab6042c01981b1035206b46bb8d5f1aba011c899812519ba1e3c21a842f0a0a10dca73807a8f37423c6b14557891e35e48898d708247096c21a83390a0a484208fc123023e11de10d8d78823f048c08f84758f8a359a08fc123023e105e6b183df85a235aa08fc94b07be047c6ae8089082e35dc250847519ba179c4a584768a8f252c2f68477a49240ca23ac3df22d6349a20bc2f50026105c24a849f093638f46b98d6f1ae2178428d890d1dc235b466e913b0e063ff4124833902b5105e032894b07be048c08f8d5d01120bd438d8fef1ad6036c06382cd1aca07d402f81ef1add0f7e09180db018e047c6ae82f5004a00ac05680bb035e069c6bb8d5f1ad63dc402382d11af233746b181ef1ade0a0667d8e4a83df004c2b84123804a00ac00983df01ba0a046bc81231ae211d46af81050f5e359c2a3802b004a004c1ef80dd08ea357c34382811af21ebc6b38669092a037c6b584171ac6047c6ae80890aae07ba23ac4751ade0a046bc802b004a004c1ef80dd01be00cc2ab84770942125481b8d771ae6359c28d90dd0f46134486d4557850235e420b85e71ac511de08f8d5d034e105c6b182811af2179c20b8d63023e357404482f50056009400983df01ba037c2ab8d6a88eb0a046bc802b004a004c1ef80dd01be105c6b1811f1aba0bd42f6849f08ea357c0d387ce88eb037c023868706bf39c47258cdc8247004c6b5812302a20e9a091c35f1ade0a046bc849b08ea00ac012801307be037406f8d6b082e358c08f8d5d02460bd401984350bc21e6c8698d7686bf0a046bc84171ac617b467c42818056009400983df01ba037c6b584171ac6019408f8d5d0112048c09082f50066340c6b88e1d06be251c34d8629074e359419c815103ea3fa439e873f204a1e64811828102c611da1afc01306be35aa70ec0130242048c6b58d031ae2178488f8cf91add340e313835f0d3533e6015802500260f7c06e80df082e358c08f8d5d05ea125c3e781a71abe011c3438e710dde33723e7cd0328ed1e6e04481af0aaf41ac39744778b8611e483183e11add0d7e1af83a687bf0f7c20b811f024603b47598d73094e128c2ab8d5d01da35cc2518d71094e35dc2a184a51af218046b180ed1ae612946b785ed14550f7e6b583df1ad20d3467c43df891a105c6b18065023e357404482f50e36408c38e8fef20421e6c3e78d7907be12ac2518d6f1ae617b470e848d1ce2104a1efc11f1aba022417a848d082e358c032871d0f361f3c6b88d79091a022417a80650e3a1e6c811870720421c6c3d88f2d07be150c6bb84b1094e35bc6b985ed07c2194420984bb08ed0f7e2468033003a11e41f083df1ade35b4203843708c63e4e03d8cdc8f9f123425984b5095e35bc6bb8d710a861f3a4a3cf931aee127424c8d6f1ae2418c31389469f27004c7c98d6f092235cc83b84971ae141de33084d30c4e1a6c28e858e9f27146c8314f7b8cc2178439d91aa9d670094015801301be03b406e84a91ae538f6090811f0942127c24d8d771ade35c47c99478882f38f420b46f7893e21ec66e84450bca1bda20bc123024200c412d84171ade1e3e2f985fb0d35105e09181210062096c2f88d790bc2047c6ae82f50812105c0798cdd0f1e3dec0d78d77095a129c6b88d731d66341a3c7c49f01da35cc25184a71ae235dc1f0854308961e3c2094f7b8be203cc66e8d79093e17840448f7a882f048c090803104b617c46bc80250056004c06e841719ba21ec0808d72882f00ac012801301ba037c09181210062096c2f88d79093e)) (q (ReplayFast.packedGroup 6 0x44ec3818ffd043603742688f7a823f041c73d40719abe337405880bb017a047c03680711ac6359c6b48d6b20be0ce43a1411f9032004c08f82c9210901c610d801300da01c46b1411f9ace35ac6af8cdd023e358c10d812522f63682092ccdd028212340098f4b229235d487785f90bee35bc22584970a1e27ec6b883f10a4d047e10d801300e31f1c19c83a71ad5003e01980711ade04a46ae800f091a127424b82491aed003e0948d5d023e356c17a810b004a00ac009800f1aee105c09382111af21ea425a80dd024a35cc34390931abe0a746b34125824e003c6bb812d082e04946b180711ade047c6ad82f506be357c0d481498bd205221afc127001e35dc09680711ade011c7388cdd06be1e5c386807a86bf01c46b78e71042235e40078d77082e12d40948d5d0066244c124c2491ae10846093800f1aee00940948d5d0422359c8498d7300e235bc0928d630bda04b420b811f1ab60bd40a481a91abe011c1af421180e235bc0928d630bda003c6bb8127025a105c08f8d5b05ea009401581490352357c023913d19ba385c6b94127882e04946b180711ade049c10d8d790bda35ac16382cd1ace3594690873b1ae61d143cb91dd19de35c47ac8d6c824f11dc0948d5d001e35dc2a58d710a72105c0928d6300e235bc2f691e0824b0f7c0078d77025235740938125023e356c17a810b004a00ac0188013025a105c1088d790be21ea425a825b01ba0ce481781a91abe35ac878858f03c20e8a108c211082233740388d6f211e341a20bc0711ade047c74f8d5a882301c443d8d6e865312b4124c54b090108460078d77025a01c46b7811f1ab6009401580131ae644f42538d5f01ba06a40808cdd1d3e003c6bb81291aba01c46b7811f1ab60bd408587910e2e023421f8d711ada152c7ac412d804a00ac00980df01da03742538d72801f09246b1800f12963a8a007c1291aba35ac0078339207e35940458210801f09246b18d6b05a2047c6ad81b100e235bc28981291aba049c09282f5021600c447a872b0f2e04b4817808b011a003c6b28d710832178412d862d06ba1a6a096c0711ade3acc6bc85e5025909261948d6700e235bc2088d790bda1f140098249025a0ce420b44118f520ca46b382c91d660842194c94b0493047c6ad81b100e235bc28982f5029217b46bc87a90423047c6ad82f5036201c46b7851302161e420a4d14728ea1062094c129029235e408f8d5b035a02240388d6f05ea042c012802b00260b24759821101ba041c6b984911ad24f748068d770672090e82f8d6a842305246bc811f1ab606b404480711ade018c17a848d095e12d4254871d1ae235dc6b9879707c2144c7388410825304a46b5833904220ca2094cd67042204a46b180711ade047c6ad80250056004c6b58243091a12446df80dd0d0e33743e38d5e8487359c4a58242842311dc0a4c1291ac6047c6ad81ad00e235bc17a85ed093e05241248d6a8293004c0a482111296359c20bd07b1ad508460388d6f093e04a46b1811f1ab606b4044806305ea1c6c7f782111ace151c02f8cdd06ab00147f14211823e356c0948d631ad201c46b7849f035a0bd404480630e363fbc2f68269244635820a4c0711ade127c0948d630bda047c6ad81ad01120bd419c872f025b01c46b7811f1ab6042c012802b0026037c07680dd1ae6129c2518d77025a35c2094c0711ade047c6ad810b004a00ac0188013029204a406f80ed129635cc6b382c520e239ec842825b094635e46bb83391ae21794096412982be0524094811f1ab606b404480711ade0bd41088d791ad2099c66e85e520b50846044811f1ab606b417a815f029204a40388d6f021600c4169825b06720842094c0711ade047c012802b0062004c246849f093a35e46bb82d304b6037418b812909f213d49b3414982be047c0388149082e35cc0af8d6b05a20d5408f8d5b035a01c46b7810b004a00ac00984a901ba476c38187212439105e12b908f1ace057c6b582d106aa178408f8d5b035a02240388d6f00c60bd424886f70e361c746bc875f0f2e110c335910505ca35dc1d48f6886ab01c408f8eb30291090e0388d6f023e356c04481ad02160bd4108ce9f205d05268a794ff0bfa1a5409440719ad6090c0388d6304aa0d52038c21119ba090c2f081490672047c6ad80711ad635a405681a9035a357c6ae83bb073a359439d8ffd0e0645e2038c2f500e2090c2f08d6b04920d560a483390653004c1d34249858e0b346b38d6512960f12108cd6b01e6004c1218071023e356c0238d5f035208448438d7301da17846b4826f04da359c6b092491a2e02246bc8d5d0bea17bc7d242118bc20b1c12a82cd1ace358c6b2894b1aa101c60388d6a81e703cc6b1407180e233742468033004a00ac009821101ba0b544638d791eae4232108c081020214d46b984931aed01c603880b122f101c603880bb091a052419c811f1ab6042c01287030e423ff40a38505042235cc2478495092634446b88d791aee0ca46b182491ad635a482f8108842300cc246810b0176047c6ad87030e42051c282842d002635d42868d7706aa133c10843558e063ff424680250056004c06e84170493090c2f0802500261cec6b591b11ac9090e08f8d5b021600cc1218435085e14141aa8d7308ca337412480bb0162051c7fa84828493) (ReplayFast.packedGroup 6 0x3b4078804719ba018400a894b00ce358c15c80071ade12ac6b884b11aee47643ac80791ae612cc6bc866905ca0ea405f8d650026457c6b540bf80f235cc03b80071ade00540338d630572011c66e894b00c2004c04583c52046178438391031ada0f8c0769217085e35e406d80bf0752430c6b540ed808e337400a8437015901e603c80071ade01bc25280131032086a058c1a91abd01e66bc8d6b000e35bc25281ef00ef001c6b7806f002a019c6b1804719ba252c009848d1ad646c46b280771ae601e40588d790b1635b402080730e063ff42f3873a80ef01dc6bb8d6b000e35bc0378495091e35e46b880951ee102c600980071ade01bc03c8d79093635c4246801500ce358c4a5804719ba35ac8d88d650bc2231c39d8f771ffa1c0c241407980ee35dc6b580071ade01bc70340779ad6001c6b7806f0026124c25084991ae635e46b882d52029001e007801300ee02ec03c80070a0a055a03bc0671ac617a400a82b9008e33744a58cfb0ddd001e03c806b00ee125c0038d7080ef00540338d630572252c0a4400780ee35cc0238cdd0026405467d801500ce358c15c804719ba252c7258d79059e17a46b2873b0e8a3ff43cb8703082a001c45c407980ee35cc204801500ce358c15c804719ba252c0098d5b00f217840588d7909522064093849d1aee01c42d48d6b1ee2346c2c740b1808e337400a80671ac60ae44a5828080f300540338d630572011c66e894b00c201e46bc85ed093e217c1aa87e280f300540338d630572011c66e894b0bd2112c3ef8d710c5635946bd873a80ef00540338d630572011c66e894b088a1244a4b406780ce0b2c6b282d31af200544a586671a1a44946b0406780da004c0338d73202a35c403c80771add01e60338d7300da004c252807880ef019c6b9806d002601dc6bb84a700f3206406e407780ce35cc0368015008e3374009881901ba12a46bc85e505761f7c03ac0791ad1019e036801505ae011c66e80131032117406e8077042235bc4a18d7900ce12d4257825b1aee35c419c812306a2144c0a6891300061e5c386807480ef011c66e80151296003c00980ed1ade17e425884ab085635e46bb8d7104ae09440ae8077016103b600a89430cba35e203cd18d00ef06c46ad4015802a359a03ac4451d3900563cd80151032004c2f385e91af235bc16482ac802b011c66e807700d601b40378d5b00f2358c6b7844b01da35ac6b482691ac207c401f80750e061e347fe8015048a35e405e905f220a35da076c077008e33740378d6f089601b46b1806b00f20ce40768d6104d235a2076c247007e3fca03bc79b01da35e440c801300ee1f1406e4077858220640238cdd0026036c24680f3024e35bc3e68d730cca01dc0fa8d65239207c46b0412788961bba079c04719ba003c0098079024e1e547f790ed02a903b640c804719ba004c08f82c91ae60374076845d096612bc6b78d7120ca1e5c3868f93008f39f468f83431af2206403480471ae6040400982f5094a03746b080f3129607c4866828d02510d0e40c8069008e35cc080801305ea129410d42f5808e35cc080881900d2004c17a8d790952086e10d80dc85eb35bc0238d730cce347c7ad83dc808f03cc0238d5b0493003c6b590351ad1011e15c894b008e357c0d482491ade124422194b6849309246ba82f5008e357c0d482b900ca19ac4a5881900d2116482e8d770a6a02041a184951a2635e21a1c2b900ca1fca17ac0471abe06a415c80651296023405b800d1ae20fac2558d7508b239dc3d0879f0e7e141485f82448493011c6af85a51ae9019e6bc84af1ae212d46bb808d00ce03b424681fb040635846b282b704921c6c3a691a48493048c85242119ace19ac4a5821103f6080c6b091251ac908462558d71096235dc2598d791296003c12d8123216602c622e80b0824706c41a840b180c2023415d848d068624b48de803907c60802057d08f1aea116c258806d0026359c05884350a3614646ad85570e061c841ef81231aba024405780dc81630f8c6b6804107d635c46ba845b0cd63402057cd671ad235ac063825f1ac2037c009834b1e7a415c6b2405f801e004c282850f1ab60d6c0ae40159ffa1e3402f8015234502b64a5905880f320644a58d6701da35cc00982110f9a35bc6ad8e9f1ab620644a58d6701da35cc00982110f9a35bc22580b1015a02bc03c8d77210a01b46b185e91fd63f7c20940799ab620644a58d6701da35cc00982110f9a35bc22580b100f2049c882806d0bd2358a03cc44b0f261e5c7bc870d09ba000c03c4211929611d2093c01301be03b46b988191296359c73d8d790f9a03746b784a3024e0f846b8412d8c7a0aca093c44b2345049640c84611ada3374030806f0026358c77181251ae2049c6bc811f1ace44ec3818d6b00262064037811f1ace252c25282d5287e03747a58d5f09a204b46bb90ef084a436a096c1ab23b1049e0928d7100de358c66e8819086e129425b80130936049c06e87cd01be1a1c13c8d271abe06a40d38d6b1ab633946ae41278936004c06385711ad504966b18cdd08c235b40928d79024e11d46b185e719ba44ec3818ffd0e7604a66b282cd1ad5049e2308d6d0082206421b84a500de004c06e87cd01be359c03a87030f1636ec6b5412580de20642308d6d19ba1294009811f1ace))) (q (q (ReplayFast.packedGroup 6 0x1d943bb878908224112209c5670b3246540af88ce88230eb48f48382881337c47de43fb8a663ef21f8c52f10e90f86a0b819a87bf42a487243dd85f20f6a1e7c28121dd0f160d481d0878719cc33786d487771a5c18b831507f648fa1b6c6e12a050d7e37586e306fd0d5e4af891b02a246fa1aac06f27990d4688e842c869f031c33c434b894612021a1c19f00a2067217bc05700a6068217ac11d24e50b962bf85b1094a14a2165c6e1215d0ab61c6926685031b9c8c54249a77e1a6a121cb49198d001e0038d93048618643098cc88487364c1218cce848f15f49e842438b9a364c66a421b8c8208ac937421189d213b4a1341ef8c7252e4a068f652455074ea2292db22ae0fec98e41cfa54a3eac936415d8dd2190417b8684829b1964879414b871641f402b836c829310947f041458b8a10a42fe41298d3e28c2093c3910452443a092c4e90a41048e0198021027d03ce04a84ad239903c636786d307a503b62b48c9e817f329c6468cb4817b06cca6340bb815e13fa05cc55f142902ce0df858881633e042c740af8d221a641b240ad8dd60e3c8b2407b85ee0f4a03bc40308a2353203ac6391e5a526c3174071857a0f12033c39322a901860778fe680bf0cfc2868fb4808f044c38a40418d223f6201fc1c50b1d00e6321822d24b1005616a91d080270e3c1eb400f859219d4180400b87160db2003cc4918a2312c62b40058cc212bc31a40039ad6004c6b1908f000e0ce40098d63008e33740018d6705760adc0028d791aca35bc79e8e730bee48ac6b840078026358c1248d5b008e33740058003000e037c00780391ace0adc0028d651ad635bc101844b00f6005438190671ab900e60098d63000609246ad8007007235947578d14807335ac0098d630492356c0238cdd0016001c06f800f040600546ae90011fed00568eb8a931f31004e6b480031ad60b046bc800701863b8c6b982b91ace011c66e800b1abe02f405c80df0026358401f90550e121c3439b87a508ba005482f8d770b3e1f4c7269130802b000c1248d5b008e337400380df0026358482a87031ffa1c846b580bd0172032419c834f068a052c1238e090a0a1784711401380060ae41348d668017000c00381031ace35ac15b8d65057635e415c8d63017a011c66e80051ade002c38190bb00be35d2005c015000d00160018d6b056e359415d8d790572358c7108f4c8007001c002804100061a1c24984951aee35e46b494e31ad5000e002804700c2001c084800b1ae2357c01c8d6f0492356c66e80131ac6000c38187211ffa04947bb91850a0a178477587c8801709246ad80470936126400540039abe004c6b182491ab6011c66e8061000e042400280391ade037c03980770906000c6b6858b19fa178428287411ef21f22009d06f008e33740308d670082001c06f80c7002641540338d6520ae35aa033c70b0ebe01846b38041000a00e46b7800701be3d346bc8f8507524dec6b540618082001400380c70026041c81b8d731af2124c6bb82431ad1010600283392282358c05d82491ab6001c06f80470e86337201cc2491ab6001c0238491093e12746b98687001735e40388d76800b09246ad8039016200e407687030f1a1d1c1248d5b035a35746b580051ac6002c05f8d67001e01041ab835d00c235bc0338d61234a359410191d71f322f740964067800e1a1c1248d5b0186030400780751ada24946ba4061800e1a1c1248d5b036235dc0d68d5d008e337405791330f1d010600380390492356c0d68d5d1ad600146b1800b017e359c06f80c7008e337400780130082359482b906e8083475c0ed839c807335ac0028d63001602fc6b382491ab6001c06f804719ba01847f180390006010401f900d1ada358419c80ac801709246ad800701be031c0238cdd001e004c0458089016600040058d651aba01cc10191d70e063e64390863d028a2a4c1e190c0800b35ac1248d5b000e037c0238cdd00ce0ea4002870901e21cdc6af81a9039e15840e94005800e037c0238cdd00e603b4000800481e30eec6b440ed800e09246ad81a91abe005634380df008e005466e400581da359c1248d5b000e037c064804719ba01843da90231fc62474381873f000a141403d8245086e103c2f084331add03b66b582491ab6001c06f804719ba040c6af81a90e8635a419c83b9017e022c0448e1e817f09246ad80070206357c0d481071ae6037c0238cdd00c21ed43818014815b07ec00380c7018603040238cdd001e096c2f0803727de0f8c6b887df1add01de0238cdd0082001c06f804700e6337203ac1fb1da5019e00390d11ad500566ba845b00f5001e0038d6f00ce005425880751aed00560038d6f00ce00546ad8d6b00ee004c0d68d5d012201bc0d884c51aed005600a800f0026055a03cc3e3085900566b5806700ee001c6b7806f002600546ad81ad036235746bb80910989005603c8d7300ee001c6b78015008e337428d8d751aee116c2cd80ad0f4239da033c0791ae601dc0038d6f00de00540338d630572011c66e894b002602fc6b280ed1ada0104228892d011a35c425591b11ad503b605f8d65012601dc0038d6f00de00540338d630572011c66e894b00c2004c1f180ed204602346b884ab01ba0b3c6bc80f10bc2231c1e784371eed03c60338d630bce217a076c0071ade) (ReplayFast.packedGroup 6 0x30c3e988050d460c243688391123a18644a5895f1faa159c2d981c9075a47e43c287870eee1dc4393833c92bf2d8c01c8b6892970c243f687ef0eee1dc44a3c33d0e4e0cfa48ec28b0a0a250c46d80c30fa606141ca839114ba157459848058722182c309939716651f4e351830923f60c7c3b187650eda40ac3c2931920760eb41d582b91f5e044c07781470e4e1ca432dc60f203d030e46d81850da2030c84f870512860e541c886d30516519c48e8a8f118e13a488a849b0ace3f5492387ed03921d942db865b0c3618543e991ef25162c723e9cfa71631196e2b38fd50fe21e243f787710fda1d9491c82d7248e072440c85810a0a20143e9916d0cfa452458c865b163d24765f98b23120f496c7d381c90ec616cc7a2936e900b2fc459088051f69236e4a1839101860e540c2909f120e236c4a38567123a519c3e48a7d0aba2e6a4a3c6d10b660724a339241123b2c442ae8a588e0b1c14463483b8392491a242c58109090b1e1d182c7251d105e92083ad0f063d147ea88748187030c0c283950722105c41d487596a21574535483b8d7213a40dd88c7025604fc08b85250ace20ec43a87c910f728bc2ae898690eb25c42ae89ac8fe71fcc536483b90762622423c02b027d105e368887a83d309f4a6940c38da221ec0c28395018647b442340c38da2030c2db86b9072a0e440dd88c7222a32044a391b90b86162a061c417072a0e340f480c303c507a64af838d129643441ca81e90d720e4436886d309d206ec4638c810a4e048c4a393bb09ba21d448e8a5b17c629ba547cbd90aba2a32537cbeb0c162f9252dcbef17da18245f3495f882e0e541c681e292970e5420b838d0da21f1220bc6d10b02054c20b85ae928f4ed409f4943871a0e540c2892d925a2a442ad8a8e925b15742b18bf8923b1a3c67f84e923de455c08b852527c2495a486c65f2271122606693bb0911241e5b8855d14dd236e5ce855d14fd233e10e822b006d122635c8fff091122e67ae84169077157451847f38aba2d4a3e2cdf903c616ca20bc4e91ebe13f220ac1c9283d0616368818508271f144634185871a0e5445c84f10722105435a86b90826241c0c287f31076158420b94f11501105e20b84189077236c299856114ce297430591ef14c91fce4968185920e0e341c883951172105435c84130d6a1fcc0c292ca8fe70e341c883951172105435c84130d6a1a3c5ab91d30c162d520c2d399030a2b3453b860f159e45ec3f98fc0830b4e644928185208a49043b1818120c106160c48185119d104e48685390a0a104c5ad8be1182a2e949cc84110ace4654463815f025620ea209d2d3153214e42828561123a104c5454415920e1054489491d951629ac2088a7c882b247420a892d871a0e54964491d871a0e4420a891d177613c42a8856722f604ac3e48b26882b10541ca839114bd10561ca892d0ac21052496c4f1123a15442b3892d1faa0c1c3f68765259e0c7a496c395124b53c45e444158abe1054540491d872a247468c917a923b0e5489a84f10a49244e45c839525a124365718561198d241e1ca8ab891eb157c2b18ace91b7158420c8a5a91731b4484e488d911a39fc3338e96911b19ac3328e82893f13c424f487b86ea42ba43ac78f06d507760ee8fbc893f127c2a74411861210447da47f38d521b4436987630eca3d143c286d907561f7e32282d70cf91f4e18293df24720eb47ca831f289603bc15c901f0e511f3e4058cfe8f9b28dc4f981cd1309127e278849f23290d161a2839e8f93236c7ea47c782fa0eb23e2cff10af244aa393d03b07021cbc393873a8f6b2d2465b4589820a1622072c0e529391ebe1c7923a8f531baca7042ad8dd20ab20a2c6b50289003e083800e8f47171ca5447a18d6a47c23cfc4a3230d1e6e31d91008f2f18e4a5c4795810e36120ddc4e9297d05e60dd81788f2700bc8d4478d862e4f2a3c5c63927851d3618a8c948e9330bc620856d18791d1e67882788e8b118486a40b38a9602ca3a1c0571f751d0609f8059231d1cbe0d694b08e571194a88471780ae00dc11d83fd25d91c3e0de91b081330394387809888071a446e8407780ee100c22484410876351a03bc0770e2e11542268d4a8e2f3c9422d8d4480ef01dc7934715a4863c02386c6e30b5d1c2e09c81331a151c261f190048e0f0d2485746f78c823d52377c77106791b261c782f903b60f6a17fc6e905fe18fc9d7468789a219e623990c508e102c60dc80b08ce70e54975466f8dc61b22336c6a7075648d436d4653a142055a2fec6eb071e466c05645ef87f213f22d2c12b2699168e35a842524e9168612b927c89bf1b6426f866c824b109435a81248b1312a400a4571918e13a424d84fc8aaf51543e08f3e8a8f0b4c13c407780ee3cba03dc38d0dd201ea29acdf909b216ba291ccb702c22b8a290d41b08fa037428dc58527a1146631a862f059e198226ed4d50d0913160458748893f44d4291449da76e3bd224dc5af262e16ca24cc10303d51256a46911c8927149c08b9108891f09c4246c2d104b5120e19786930d9111de34892610d910d2627488c709fa0164203803307d20f8c2908527038605541a48f8288eb3eb419e442b8c76502220ccfbd0fd21f842cc9018882f13fc09585a32481105634f84130db61fa43f885a3203110467e887ed0fe2)) (q (ReplayFast.packedGroup 6 0x21d600c887489130064244470b80321c2a290c0190a41162600c85888e1f006438745fd803217f226ec01909b91c5e00c87169903006483f43df80320f7a1ddc019077503ce00c80f285eb006417a4c5180324d721abc01906ad092600c8248829b00640a64c4b80324052624c0191da5310600c9012823f006408f40158032005261ec019279d309600c9156982b0064a174c09803242025fcc019294d2fce00c92ec85d300641744bef8032348a0e9c01903a52fae00c93ee97cf006476f4be380324eca5eec019277d256e00c895a97b300649dd4bc9803242d25cec01926b12e6e00c909096af0064943471380321c4a3c9c0190f252d4e00c91b083af00640eb4b23803245224b1c019218d240600c8f7091e7006487c48ef8032421211cc0190471037600c80dc91d700647a54037803200da471c0191e81227e7bb860691130e4c8c54553a24e154a1b6c64106d920d618486a30f7d20be2b1855d184920b620290f50a01209e05488c300a2140207cd3fd01f20c0240dc01909ee451401b48118c3e1a6a3e7d2090c3f006485440d180324db2037c63d0da901b664781a280d706cc0c581e280d3006409b93c080531b9c94f4027822e055a00cc0d100320df40688f6d003100963758f9e803320d400c80d105f620bc471861f0c2a209a00cc019103601bc034846f00da09d401383ff28d218f40354019903620b4068806d00d2009400c827504f2083c1b8802911de222444f8fcf10221f3c8db88c7222a04fc694838f1ec5214e374917e80d70344763806a905b3c14471481b81a201b4034837704f1204640885311035208ea86833090171bac1c7900a8feb034c19a440baa1a0cd206ace050f95034e34c850081a3102c40580d11646034c037806d0c0203546fa86b706fe1a447d987f4902f08c46ea480b901620b2205c8eb1046202c20589009017205c42980d1101623ae4b188e290a7214c4138609105d205e40b883490a701bc034885311c5202e7df837b1015239676185e91e35205e30588170c1e23aa40bc60b00522d4c40b88e511e648fa5a9c60b11c60ffc413496380de01a49b948eb805201bc03488eb10a6258a5a8d4111e7d205e037806908dd20061ca82aa8ffb29bc719440b80de01b4205461f80de01a4429450f8c860ffc8f1406b901601bc03587fd1c3614a2068c8e30c3e20d4287881b01a24e5440047f5902e158c3fa450fa4a647bca31882c81a3034c0688339074a143a59cc6e716412cc628086990661143e0358b311c4a143c77a4b3180de3bc230fcf8b28ca208ca2d861e964701bc0368d8c96431904a214b1f94de38c258cc059266505ce2758172962318bc31a82cf29452b2e7bb8f2c95930ffc59c86c4958f19140e74183a74613ec3a1417d806600943ba90c7221d000e001818302fe37da001c00302fa367a55bc09123c910f621e91b29533021c0468d8e95231ae429392570d3229f2547c641204d29f699b943294df29bc289850d1e2d29be78c850f1e4513de27c84f7006d29b62db81b90b5d29862de890d0a31296e266846894b3157c490c563124128be2988a2084ff07d415e827e935b18f42e582850c6126264c481ad035239124c4ce0b034e384a4b8cf3d0c6121de1c8887691eb23d455a856118e1257e7b793869297024c71c49438112401a499d2e7197d24762b585691875244e7a18f4724d9236e66c8cdb0c12334a43ad3bb286120ee0e08154900b0e7c7794073a30a1ad4292403d807a03a403947f3a61628123e9c08b010e36d23bac36f2339019e34c84ed09de4d6403347298a1214347174705872a2adc2ad8395158e13ac27f8395158e2a2c1c88a6b01862afc09587050ec64112383c2850b964afa382d02b1e8a51840af8d1d15c6159c35fc6a70db511d6142820c882f13f428184ef027d0fee23a83ac839715745a741298d621c1a061c1290186244a0c2c775207504a60618185071a0e54604818528ce1f4c20b870507f6158482287632056391c3b287851e8a0a2c061861b02521afc51d87c9248251841d586d90356072c0b090e1056e12844998fe682530614a3387d3082e0fec7e9855d02510fee38280c3072a1ca43e99467082e41143b587e10e0a030c0c2839507f615645644705830a0e543f985610e091fce3f980c3072a20142ae91ef154120163f980c3030a47bc61e47f3818606141ca87f31596157465147f3818606141ca87f28a47157429147f38c161fcc566855d19491fce40c87f31542157461e47f389d21ad44119115118e0fe420084252652149c08b80368fa7030c0c2839507222982397d3bb006e172c7c147298c32184c565803915991c162ac855f1559196e2af8ab28a47156c5574417830a0e5454280c3a8ce030a15fc56710750ad625784808187236c4a180c30612427c0c28505072a0e4415a8875063e1d8c3b28f450eda40ac3c28f3f2076391c29186a924821b647da93df0756128415f93d4856b236c4a180c306120614368909f0e0a14141ca83910da60a2c35187d3100a1fcc48e877720760ad40e483ad26d6105c8fc87870ace05043b885af0a523dbc19e84cd084a37bc2f3938116b90ad640c86a3061214142d985b70ace16047a58fd5082e48e47e882b501de1cbc394865b1295247636887850fda0eb420a8fd4900b0a2c282894311b6) (q (ReplayFast.packedGroup 6 0x1f6c3bb840928160eaa63bcad50ac631da6ddcdf702921b9c32988191b76382626685af22da18e426e4e078c72409a04bc981141e025c4cb48c39186422c2394df98abe31da6fbcdf7146637dc54f4dbf8abe2f2a566cdbf159937de3058653146a182c329855f142137c62af8bfe9bdf330c6e8c55f190536fe2b18c6e8cb7158432d4dbb8c1618645004d2385f620643698d6b22ee12a46914d79803a40226bbc81906e20bec6bc8d7707a212a408284cd03b2037416993749b3f18e43424d9389d214aa6c7c613199924ce4998ca29b1b34742568d749b0b3fb41b0434386864024a52451b89e2146a6c0c1d507a935ee2e586309af31ba4078867c8417082c31947e589ae1f9408383d09aef1ba46b583d29aeb13aca66434d869a0d9a6b9c39b07a935c606293409adf18e432a867a9adb13ac34d4d6b8da650da6b4c8e31879132626484d101b9359e36994049acb01441594d6381860ac23c9c0210f250d36187834d02ae045c1984d5b8fc23ef25cdccc11735354609e8d5a9a53163c0df85549a47134c06e4d1b89a6132c06e4cc1a97a13fa64ac4ff09fa048c96f4a8f85e62a3a602c55f18092896512852f1475304664b855f18c52d5668d8c108ca705240e5c2570d6e383a0bed36316a9052635e814902fa072c003860b0c2a1af488a8c7f07f2194c56ec56315b9194e40c8d23118d173e305861519821af42af8c7e839705f412b87a11a222a8a0bec1490c2a05f4a7441c191d6325406e417d8b9e05f40bd82570d6e052430a81cb061e0dbc1b183670382194a0e5cd2903951d3608c81768b9f052430a817d063605ec35b8d2909c71574516417d829205f430a8a2082fb052430a8985029218540be89b50292185430c8a030d42185440c93570e9a3544516864509c6173c9278a4c8b9f1fb44ef8765060e41042e787d09ac33fb427f4d5f8802456a6a8c2570d6e20642ff86950e171c2c27f4d15946e14bc5104b59a3222d624b1c55f18bd052635e81491a2a258a691c1331ac5052668a86bd1aa2052268acd151ac2095c3d08aa38376101c88a41499546183c0a48d150d7a001c56a8d5f1a4632b26afc8190af2357c9c9841d1ac706ec3974aa39a2a186c6b08aa304ae1e8440c84e9118e06ec3858c3c9ac3344468a4d5f8af24ab26aed11d08dd258e4b18d5115ad345668a8a3e9ab704d401b4d158c1e34544b18ad50d7a35462b18c7a9a9b07841b882f907a1345e2db85b30afa23aa68acd170c36258c4ff8d4510320dc435b825726ae34546944d179a2e186c4ff4d4b952a15746054d1792c6345c6a2c9810aba28a268bc6b712c6052468b8d29a2f61d042e193a29a2f095c35b830f06de0d9c68b90d10382078c0ab904f0746045c49b82d51f8e3f8423286d10b6d349e86c90409a47156c63d496392c628fc3078a3c92c728fc30d881913fe4d5ca8c874d89d6348c3a6813917c51dd62bd847d0a9d05260a48a3282fb1adc1c9830f10321dd40be836f221e095c4b1836306ce1e849f14d2389d6140420083f91a43170c61e41498292347e2af8c789a23170c688414982921af42af8c7a953f157c50741498c362ac454f814913fd346e2af8bfc9a2f095c1b086b706c64e7ca7a881926ae10945ec815700fe035c062893704ee233c1804a9f8d7a206454f852f143a345c6884d198cce0eaa68bc70b118d0526521914b1e92287432281489a2b0c3c0058d0b022e0d9a689c78d27c9344612b93269a1b093c10f82769a172e7483e4c5189e631421eec1e107b934061c5828099ff0774502482f836e3f6c0f241dd9a1607746808a0713a220bc2758d0322f61d8c0958fa719fe269a685c1dd12ed340653881dd83ba34044fdc6e9071e462a294d0cf09f9126e23f862e83bb26fc50389d10936279429481dc8de71d242b58573186114a63f988c7025604ec4fe89a70f92167492041dd82f6077224dc9bf13a2340450389e50dce27fc29480670dee1bcc27488c7222a04ac24d85670f92269a379c9a7131e27ec10b93d30a1a4d2a0eec3091e863f5c48981dd23ce1f6c3f084a10eee1e2479f838307560adc37945298dce3f5c20a81dc80e701cc2944d019a022812681cf4520563ed42b38d029a0f159c0af8d1c9a07517468e4d019a0227fa0f4c6450eee07a487046f381de1bca680c61514052aa65548563185933fe09a92dd17a933f61bb887680e30c2434f89131e8646ec3ed87d90fc23f5c0d587770eda1e242508f3f067a0eac077807092730b7c49c45fd83be21742fe87a899f7197432f80dc913f227c89c4cf98ac630aa677c56318450bc641782f099cb25dc2b189f8989b13a46284c4391c613fa54fcc4d2506310a3fad4bb0e810bc654f855b153508d611a85630ac2309a11acaa10abe2a6a111c3910a021fd427784ed046a088c01b42e785ce0bc406e4cdd836a056a66dc0c901b2078a66cd17b09fe13bc0364cd58c3e18da65fc01f051101b603681a0987f1dcca524b859856156c61f4b81970a157c5c04cb784ee09cc65ac0ff0105329e27684fc8a8f0b242a342118d2a0842033cd810276019c27f4c0985f2302264ac1e10b6d060e2b08aa6803300640c14c8f8032486a4a5c01912952ade00c8ab69523006454844f7803213da53ec01914f91cbe00c872e8e8700643a140678032019a467c019119d) (ReplayFast.packedGroup 6 0x1e625880788e2b097c97e45c7a38a020c09e833687bb1bac1ee452d8e2a319477e8d3281db28e42968a22817f03b405f45c58d2e17142e38c939aa20cc2646c4b50b1d31a626a8f06817f324c6628573017d03b664680ed017d319671584391a5d2f1e06d9028807f071401f80db074d2bde26686e722da29b48ac4ac1984a2f647c14aad880a04e449d4a83994a31a42ac8c6e94b72b0455685610aba31921d0c4fd0dce13349388a5b14da0e82529c53114392946528856314a52946528855d15ed2a06540856315052a065e3855d15011f1ea3087c720892f4e1078298811f1904049808f289e0aba560c5630ab6157c5604a838ab62a0a5e2cbc50abe2f4a0a1c143067d3fbe8bd8d448d0f03243434cef99de2a724bbc97f0a6625da4bdc97f0a5e25ea7f1c27d1e7d3f860c48fa69fbf16ec6f94df7827204cc61242c5858a096a5c3c4c90d0929d65c38a749a1b26bc2af89a882d325fc0acc55f12f104860ac815b024205a263cd42508612ab663c8aac8ca7260c56686529303260494489ee80ab01542184a9986de34322c4c5891bed1bd60448a9880bf1a9c02f4521822a1bd2278c4f10a413f6e225949697f353bc5fc46078d6a1a5c3038bdc9faf13ec34d4fd38d3213bc2768b9d06653f067c984fc8047030406581eb00453eee10f822f0656310a303c4290c0d3ece1178059066d3eb66a88b9d066d3eae0198ee388523b8a7d2c37707161a642778f9f89da03427c9c40107f235446214f8585de09ea7bdc1df28420464a524f7984a209cc13b820d058602041804ba19742157c5c64c6d98ce31b27b8ca9f14653dbe9b28a329bf337e465c4f6999a2182c66b496392c6324a757ceaf17453d860ac947109de13fa7afd4e9147d2b86643856315c11ee627885790f7131e62ac8aae95af31e42b18ad68d431a843518b949ebb2064348932911c5256e1828b788447088c20083f90452256a7abc39f03ce071a7a6c6010bfe52548c14f4b80ae140a7a3cf2f17c53d0609f803707f2323a797c3f917e524ce93f89329e4b41049528b749e0b3cf4155421b872a027c10d4e4f85e619041c885171e7a08a47274f019a061d8a74ece9d14e53bae20083f917b92a5635a842509d22a5209bc57d190101a609b822f043e01a2773c1c50a553b8e279910897231a641899108826f0e4c88d8337026e2f72034c39300d22f741984a73972229ca2dfc1d90b7d2a5624988c694e729cc2af8a7691872ff42b18a94814f029c4614ee18ac64b6276fc5790ae132962ad855f19493b4e30c861318ed382670482aa9d8f50945f14b8f81ee0aba0eec6bd03b9138e2718ab50ab62b1254bcc010ac62a5a53dcb8f0ac629ea761cb411d67158c5344eb187fa0c446a84eaf8abe2e3a753c4471a7537de2c08570854f0a9c6fb4adb98fa158c56d4ea3a78e34cc2258f009d3f3c0c2258d34970f158c2ae8b86972315845c84e9d9f9e297a2c2c4e90a9e15546b68585225d2e462b18b8894ff2e442b18a7e9d071ad427488c7154610a42494dbf9d0626025edcdbf17b53a665cf855f17153a0e2b18a0e9cfb29e42b18b8a9cf71a7c36c4e778ec61db47ca4e738dce19f2030cf430fc21e2448984a123760eac0d58060964f031c12a9374964b2c9c2af8b249ce30ff45f14e6d81920c02727d29704e939362dd922f07c64bf2725c40507fa2f647c184e91c2e3092722c4f51c2d0526a1483fd1c8900560a494590029348e2b18a10802b348c00a861b0c1e052472583fd28522802725c0150c1e186c5008e45842213f2691c0150c36183c0a488191a4647bc88a840507fa30a45ec814f17c617047c1414f8ac62a9200ac01502921e6c1ff814f1c7b184c501414f802a052440c879b0c76509496d814f148938ee1ff84fd085613b42778d769c7308cc1108bf29c631bac7a94e2589ee153a711c231221d387e3218ec69a4716ec12b87a1276a18ec6914d778466088401b4d239032496496d8233006d23ce1198dd4877b0f542d988f30b6d0eee1cc83608767031c06d84da84b30ecc1de414f8b7610146b44015829218fc12c83bb204e0bf426680291032074c3738dd50cae0534134825d029e0d8400a81c50b6929761c9916e877705249cb83ba8b7f15f42da43bb829218fc12c88b3077616fc1cb82808bbf2cb42b18a5c8b1313a424243bb8dce20641b882fb27d235dc8bf82d50b120e6c69183da84b3052431f881904b24b6c0e9801d07fe238c9898259029218fc1ff8f611032074c00e92db11c60eec2ef8500877709640a48819077618fc0e98033289a0ffc88a8e1e9c4316f49da40e19432038270fd3231c9e09b431f85d92646393c347942a81c3377c6ab8e3b01c239b270ecacd182505fe6ef8e6d02fe3a6270dc657242516fe96d881906de0c3c11885db066616fc6a84e178d7250e2566c983039a28d212cc149116608d412c81491166184c32dc65b1599177e08b813f00ae177a704d29d055d37de8a1867e87731ba41dc92f51e91177e40c85df0bb61014612407ba8a605742c4807a9b770bec4294259829218fc40c86b725ae4c942dd805b04b236ec0a44259a84a4bf412c8d689b774b5c992805b0b7618fc40c942509d230f2533ca670ac62cfa329c56317fd05260a48df70dce206470486531b7627fc709c6131479382e7de87e10f12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13483e814b061e1ae413083670106054410f80c101a2172453e404d809a0aa4034802100160e2c22b8083018e031417c83a707a10136026800b071608a41778cfd1efa0f6c3679298809b07ec005826b009a0e2c22b825485a33f741e8425587a23f7404141fb90563e3c005838b066e012c5ee83110d261a647be802f03f609cc1e8848d05a23f2c1d384291dcd07ee005838b066e012c65a400b80163edc0174145a22a0f9c551400b828a41f401786b906ee0c3c12a836703f6002c0a5825706b50f760198e4486b7445409a91b907ce486212ac02f20fa1ae4187815109d244547c181ff18921754a7c414584aa08a412a81450dd60ddc017838b10560f741ed81d90e720d6c19886990d260c4c18885270dd60ddc017838b173a10a4652435b828a0f74415825500ae0e2c1bb86eb07b6076439c802f043e0bd465286b506b50f760a2882b085e0bac1c5814506ee0f74375802f07aa076406e857f0ae1100e88a83e3154509560a28377005e100c1548f8f0d261a641c583370dd60f6c12a90ab06b70d6c293440386ee05141548403077e0e2c6e2442f87160efc375845288070bac1bb838b066e3e3c188814507ba0aa418986930d321bac01783d52156076429380dd084e3eb21adc27b00ae0c9c10f87930be609e212ac38b091d05161bb802f23d605120dbc36304ba0f420a2c1450716388c0db8007061e17ec017414586ee05148f5802e82ff4f8421785b50a4905160bf814505d606dc1bb82550462001a12acf8f04ee0c4412d417f85520ddc017838b02fe10a42e28df306260c447d6417f87160aa401783770b8a37cc35a8b90828b06dc26a8377005e0e2c0bf83371e6a087c67f8255028a100a12acf81178e0f420a2c38b066e08bc154833117ba10a418986970d26087c67e835b1db209540a280771882161422e80f121ed11766d0883b1b250d6e1c5833106261a5c349833709d245d4620858506b603c4588435b97ba0c4c41d845c82ff0ddc1ad8311064e09c43e7848d02fe096a3e7c35b027a0aa45ee8693026a3b8c017435b826a04f41548377005e0e2c1978c4d043e100a0dbc2fb07161ba41bb83d307b606dc0f280c11f0200bc417907d0016052c18786b9123a05441ad84e929a21d0c1f787cf27e9247635c836703f62a4417a911d0f1e4f5a417c38b0dd20ddc4174739a15651040aa467782261302229c5b70b66041c33b84a709b1113e227845f08a611646a34451a7b21ce44b5409b923a026c21f84511e2924767888d39088a3c3a48bc5c30f25239e4808cf28f27492c62880368c0f484c28c45fb8b8637ca2dac0d91ff111763498607085236846c94457a9d62472017c067005d113e22e844f08ae354a1bccc57185612f4622402f86ee00ba1a6ca0313f212f44fe40a18d3213b46a88334813734ec21c8d3c805f0e2c01785c701823e9427f8135013600d418880d081370e2c01785c7018a0be407e80c107a201f40638c93074e0e2c01785c705f203f40608fa506f213f41fe9371061e1e4c003402f871639041c58f6d1e5600bc7d9809b195641f47c78dd504f60aa4188835519fe4fe417582f9014235fa04dc02f046253e41c5802f043e0bc404d82791f663cac64985c9069a100c59391c70c6a1b3c81c80f0869b1724019838b061e1e4c624835d07a20f4c07886eb1f021462178cfb3012a0f94649409b84623db401782eb05f2026c154838b043e3ecc64983e3006633fc8e48ea301435244625409b84ba08c47b6834d000d00be7958f6d07161e6c017907d1f1e0cdc13d827705521a641888cff027a0bac17c8c9304b602847bb847b09b201da017c38b045e087c04d82f1080600bc04a87f2880709e46528747091a1bac0bf402f84f21e6c201802f0182033c21884d900ee239a201c00b026a0c3c1c58fa51926187c1fa869b122e0d74078862e85e3026c13c821f045e3cac1c58937164e0aa47d28c9301423ddc23d847f1c5601dc17840a18b860fd42fd8917294618da04dc21f045e1e6c7b6838b05f2100c04a8f77192611ec26c807719fe100c1c5821f045e0254649847b0f363ddc17c84d900ee3db412e82eb01ba35cc23f80330142002c1cd91c906c234cc04d8fed1d9e1b3c2da4d7391d233fa201c2eb04ba087c1178efd0716002c1a68135239234cc36784031fda35cc0ab4403861e0d9c201868f1bc6377c1fa8c929e5708a47c24ead9d5a28dc25d8a0c9dfb0aa43f94ddf9eee377a03dc07b2035352692e848091db0d7413c48e984ae0d32473c8e711da18244744b319496185c520482f87b620bc1e947f39f4a13f204dc38b166204d4076858702ee1fcc2198f811432026a3f9c58700ee3522076c0ed0fe505fe0bf83d099272f746494ead897212fc50940eda61603b2715c4d507ba13626e2c6eb077933566e28ead05223b32625c4d90952312c0678cd49bbf472c31b4d99800a18c26a4c6f31e110b3e16782889a67311c7b380050b920802697cd7f19fd311e3188633012a187a1bcc38b06f21b941ed491d9efa0cda22ecf2908ba352248bc5f9239516b62d6901c80f7366403d448f9f1e0c44247417f818e035c0f2409b9aae3cdc6ef8f2b02fe026a3a4c9170b650d361c5830f0d6e0d8c1cd830f0d6e0d32379c6f30e9224746234ca584f212341e9448f891e0f4a632c4a70b65) (ReplayFast.packedGroup 6 0x4fe4063937889af17c465b42a180460e4426b8231045e087c19686d3054211b408f850088db101ca448beb0b9211b2150c231045e087c19686d3117a170c647948917d618d448682a089af008c36886cd09ad115e30f84570126311a26bc4d72a1a0cca26bc5b5009a03b426b45b58b6a3754003437986f23cec52545c581b603246cc8301040609c22dac023064a17ea2d8cde70b0713dc2a845478a8e01b22b8c5791035134616493b904e50b4e22e82c909a20b4c1384547a01203143b94535aa2216da26bc39f1de9127e06d9280891b18e48c044838bce179475f446d8a32036c0db445d818e032433044578c3e18a431080cd03f5008e0338022887b17240b442c985920c02214c469095210a2217c5470cc239b43a3442989b6020423744278d521b6437787ee8837315462c860b189d0fd6974843d1e52110c79343e987d6106c28c4355a0060aaa1a7c63901520cde32a8028866315e424f432f999e334c6848cca858b09ec16282768627117446d42f18c12292a0a5d4710e9a161c7ab409b873e079c189407d801e11b2011c07d0136087c1178023064e482406780cd019602540498823009a052c04081e322da0bc42c894fb0b650c9e4718fc085e32a5427491151f82118c8fa92571bc5052e7c583271032052a08fc6951bc6238a011c07d0136013410f822f023e0cc418d802305e10c4e4c08e848297354447183f9085e052c23742f19e5e354208fc699064e13fa04dc07d009a0cbc48486990d260c4408f809b09fa3f0406080cb019e4824a8281e30f8a16dc2c884612211073651c81cd13e9047e19783110d3201f4026809b09fa3f0406080cb019a078c8b6830104f609cca4194f304b5026e03e809b065d03fe482814d188d026e9c4888f1dd501f604d811f08ae171c08085b1019201f406280c7018203fc10f8c9311c613f417883e9045216dc36782fda38e18d207fc337065e242434c869301fe13f41aa811b221216420bbc1771661047e08f804d073e482404888090fee397440f41778c36186451f411f813605dc114811f0dc6120a08fc09b02ee2ce443b91970d3204f427e8355045203fc188831317d61a5c67f863d0c5e35fc8a19491023e04b20bbc8230136013409a813d07ea13f421384070236433c1f483e307ca05dc66d834f05120bf484c82810c6a1b3c29a42fda156046c77488b91a5d05de04d813507ea13f409e8427080e0f941f490cf02360bf414084290dc605da214c00702ee1b3c31a890d051105de2db85b326ce05da213ceb122a10fd634c8f9e85fb026c7748e830502001a0bbd49109b2036c1448c4a8137223c04d411ba5ba35d207fc6991d6213f204dc09b045203fca24809b232e1a641888877027a324c1548693009a1a5c31e811b0d9615c207fc5c7009203fc096411b89260fac21384290a3102a6a0685c30f2e1954a03409b823608bc118821f009a324c05486392302026c2e3810126f605da165d285148105de2e4816919fe0fac0aacef108863bca04dc0a90c72460408d821f045e324c471804d055215c405482cb0236087c1178c930b9200cc4718231009a0aa467f816905e211ec1f5809b066216d4349933f02a9026e10f85c902d20fac0268231059633fc11788e3064e245c04d80c705fa1d1a04dc39f013505a631c878b0c5d026e2e483f502d2026a03acbeb0f1601d20b4c47b09ad02a608d821f045e324c4718583045e08c402682a9006605dc0548168855300cc1544177873e00cc2e481e7064e123434d81770b0e15c43578a191cce3a443e689810c1206044c14571873e03b42b84583809a046c10f822f0462160a2c2c0d7018a0c022c1cc930066160c1988693015205a42e4847f0b0905a61cf81e702ee37a40b445b5873e026a2c1cc930b92238c19389170d361ac400345718b0e286479144d1860253720aac1550b1a364a247c0ed1de9046e026832f066e0c446a8848d073e046c2c38a191ded046e19b813d065e1a4c34c811b22120d5488a448d88fe35d222ecf690c1e18546664377817e0ddc30a8c9d20a232c21c5ccfb0c010dde05f8615126506de1448d98809b06dc680804c855311fc5ea404d86ee06dc2fe804d0462087c1c582a92412138c47f8de50c122182154c2a900160ddc68888e88553013410f82a90715114e4c3856314290e2e0058f930fe506de1bb81b70716208a1adceeb0a0106de1c5800b06ee0d6c0db86e905f64584959839b2a1613446cf41b7827606da1d3c587074d0d966c283d083f7172462382010cc106de005813506b607ec026822f043e06dc34884fd07f2223c01b41b786ee23a40268327001606dc1cd815706ce09841b280c1019e136c33c4365843e002c6858c491ab906de0db8fed06c907ee1ad804d043e114c22e839b03f511761bb804d064e1ae410f8365036a07ee0fd80c103c9114e114822f026a1ae4193821f07160ddc0db83991f32114c1ed86cf03f6025406790f7188d10be1fc842e88a709ac35c821f001620646858c49085f107423743efa62a15421d3c0691e110d6e154804d043e0ddc005838b1f4a04d42f78fac84ab11f42c14243997a158456c41fb86ee002c1c581351f5a0fe488a414b883e0fbc9d540699692090c3da8569194101361bb8f8f20fa0aa40058eeb271100be2b48c6280170ddc005802f0716)) (q (ReplayFast.packedGroup 6 0x134011837b02e200145258313034a061c0e68609175e2c2c18482df075648e43c287830eee340c1c1853d196507363048bec830f0cbc0c38b06834b30843048c1c830f24e43f8400584520e4431e8909030e088c191813d0852187c4d68285000905c600781710c1e182c0338ad682e3291430a806718ed043e3268fe681cf087c193400f80ce003a050c24701b9003e073809b001e08a41c89501066a1a641ad400f8046003c40c8fba801f0134011809b01ce04b48bd80a70142197c32e8171021e06940078ed90bf243dc909846e834b45ec137839f09c62a045288a75125a3694445400f813610dc011837b009a0c6c0078274821f1b4c205400f873e003c2c282c91ed605d42c88d9d06660ddc0874171873e3ad46e68a8114a229d4496829305223ee2050c5c3242a05c41288ed90c621b4c05084fe82e338142ff412d8d6a10945c885fa81cf04ec011809b02e2099c2e180e70e56119c8c1860281cf026c011832b064605c4133837b04de426c09685c31be6020402680e7049a118c300865d034a07349048d7507be18ac10641cd873e484c19984770d9e081c31a41a58136008c0b8826708c618041958323213609bc096804d0b8637cc0d284770d9e22f41ef820d04fa18ac6ba81cc849b11a4211918f073e170c6f982c5049a0cce0f38a390b0e3a32162c4690846463c2e18df3034a09362098429041a081e13e81cd89c62a045288a75111624b20d2cd150c2a3dba073c39f2136073423185e11e2e3c7c6e68eb51dca3b04248808701ce20640f89229034a0e2a0e6d18f08d23d94126417180460c8c19585c3013601340b88135027a07341fc84fb08c21a6c1039501058a35420e6c5c31be60134237918f083e108c0e684cf0826354416283328827032c45e81e30b224e12199c5c304a208341439348849b0e7c1268a151e263c742438dcc849b351430a84e2839b477c26d8275018209446a84171809a008c191832b0b86026c1bd8df3026a04f419983f909f61a0c34d878f223e1a7413a921505ae00dc1068287135a09f4180858502e2104c6ce8567049a10f42b1846507561e143c387830eee3d140e686db0d121a2c53f8835151911964618615152d10f650789e71f1a18547dc89ca88270fbc9668a731f722a121efc3f91aa10cce239809a864b461485c862e825b0e440964311896a1642162c5c304a211d2126ca4f139a48e44fa4207849a081c13a424d8b86094476c85f717d618da103c00f0c0107361c08974829707344c340e989fe231c348935e8137008c1bd817719fd01f652b855d15fd008e01184ff10323f4a01dd1c504d603a2011c023072601f4368809b0da6052c188804d073e0ccc01d8f5b08c61a1413281e7093a3ae470e8e848077013401183930622052c369809b06661b44196851f111e09dc162827b1e7a081c01d86750c6100ee2389163007605320a5c02300fa1b4c368809b06220cb402c8325029614d401186d30da2026c188832d00fa01641268325a5b6147c04182c4849b433c162414b80460e4403e809b219e223c09a80591aa2046e5f5843c80fb008c196809b26460c441c986d10da6013409e807d0666093488a8cff0a3e020c16280350862114203ec023072604f41c886d101361b4c196851f026a0c94188804d0236445403e814b0fce0f7a0a5c6d10da619ec6b3846505da052a1efd1150d76195c32c93430297445427e918f08d21a540a58de3099101f6447827b04ee187c79e90e5188e51e403e411ba64632dc0418f3d111e0b1462383df006a195c08d848086672bdc813431180461b441c8809b09ae2a542e18655281a35bc76c8f4c8463013c04140e989a61a1204dc0e904621004199802301360cb410f82a1823e13fa04dc0e904621004199804d00461b441c9809b08ee3e2c1c886d306220c9409a84fb09a2104c150447781023d6c22b409b80461b44366804d00460e4c074833304620ffc04d92d1085f4b3455c8a7315a633b2199c023072203a411883f90da622f42e18eeb06660cb42da4333809a0ccc7bc8d5081d3008c23b80e9065a034a074c477062211dc074804d0462008c36983930da210bc04084fd231e1a542768457098e0d2c28c445794da078c2db442f804611dc1c886d3009a04f409a84fd231e0a8434a84ed0b8a120428c4429827a0c9a087ce031d22399c0878d4081d311dc07480d286230c4419940d381a6140410f822f023d03a6011832d08ee08c43698437009a0e441c99115027a13f48c781e728e21a54276811f0e9a03a4040842f0b8e09cc83c842881d30e7c4c485870b8a286421a8e911c66399c6a080e914de19da150c4570541171e21786311db209ca268c5cb08ad11de2818023065a0c9411886d30722013445e85c31ef20b4a217d3fd06010b4e09e8bf2854306dc9fe82d28463008c150832d09ae0e4410f822f0a0608c4369846c85a70b4c4b88270849b1b44369847709f90016002824d0419104e34d85c50d76104c30342a189ae0a8401183910da601341888333027a14d465b82c5085e3cf46bd431180460e44369804d0d2e0c440db80c727fa13444b882728a6b1b447be853481a7034c19942fd8b86243417e44d78046135c36988bd0b6b3f4c27f44d780461b4c196813d07220c9426b8251196d135e2e188bd11c6135c3188ed90512) (ReplayFast.packedGroup 6 0x1b9c1f28407024a31ea264c005002a158c6ea814f0992299453c8abb0a2f2b6c6ea814f1a8a0c148bd812b241a3e9c26dc4d30ec5135e980833e81cf039ca0644d39e8a1db402f44c9800a053c6ea8ab11baa053c6a285790825053e00a814f0446132453992cd15722b4c50644c9829e157c2b1897e829f053c26486151425132600286150ac6156c53d84e314d22b848bd812b1f4e1d8c5628d031511053e6ea860b0c32053c2638c83039a30b2263c6190c1618e42638005167e2e346148a8f005226443228217039d053e30c8dd5029e131e0e681dc829f206431c86e7029e126e26684918052409c32b8a6d1901053e30c860b029d122631c87fa890f1a542a84229952a3452111c223045215844bc422384460ea44908a0c88ef18e48418a108453088c1144475850e0832111c01504450b4e37586b9222a16240dd88c707f204fc018802b022e0b4c244857f0381088e00284751baa36fc30a847714f6138c570917b02563e9c4c287630ac6088a23bc6151d85119617c82eb01ba136423244759baa0bec31c902722ee195423a441b8d7a106c30c8d8e88eb1af47698cfe87bf19541ef42a989d60aa220cc63b083111b62ac852288cb1bac2df404180822b2222bc3090e4d10f69c38f4c885f0014a62406380c61482215c005217910a635492628847379c40d441981b62982209c7f522f50f7e1ef8e40881f18e433e440b836634721efc2fb1acd0e863bb90e0814321743ba80a084ab18f412a4393899a35ba1c8d18f07410cde19b8334871748242758c3c87071284398437b97d638921bbc34309f90dbe2bd847d1f610da663285b686c753bc2158e2106850d6e2de863b0c6a386c46f434d8d2a37dc2804343880a0ff4560406d803a04e40364337a7e20bde6bc82f6866b077c1c783428667163ca0084b50d010c3e46381bb09d2048c70b813e85ef077c7bd8c3e85d3161c7848f031e0e34d422286f28593070c68e41d583aa48ca163c2371ce1095628d87af072a095427882e905060aaa150c6eb19e616dc53681e1029908be5d18bdf1a063312114c3a914b1088e6818bce843f28bc5014207a74613fa0e6c639066d061e46f8f2d0512036c9094135818a4ce2029c13500da014c2a34145a30a485c319413d8b86227a09ac2f720d104b65db855f1775008e01189d8824f026c2d7411f91d616da073c27d109d008e29789d4800b00141b7830f030e008a060c40f1409026e9c68678812f0b54128404d8182020a011c0670136013404b802281a31a3c34881cd04a1026e8bd804c8047008c2759209055204d45ce82c8809b025c011804d025a026c9978867222a008c27484ff027a04d418783df07f2087c06882290da60b1c2338a9881a70ffc215409b812e008c02686b9061e205c0a240759a9205a2026c09700460134187812d00ea034c09a813d0446187c08f86b301ce026c96840e7812e008c069813d026a0134111861f00ea039c09a80970046049c40b830f009a443c369820681a7025c0118895043e08bc1504075812e008c026830f01a604d409e82230c3e01d408fd4d10d36093c08f4075812e008c09388170666034c09e804d026a088c30f86910a5201d427e433381a604f40268097004604d4111861f102e0c3c199821f023e1a6c35980068667008c093910f0da632dc08dc24f04a606da069c0970046049c40b8fc7112a1b4c10f822f01a6046c236432f897e481204dc32f0102026a197c68701350c8e1918fd6864f100449d42f58c6218cc2e4848085a700dc17a81170a490b2e756834c858f1ae4187804d006e034412786d106c60d9c0a982c68237101ca44811a81c3161c07042c9912a04d409e861f061e446c02684eb05523544127820d050e09441b48361038644d468e42c584a6094693c941d0aa1093662380930c3e126c01b422989d213fc09a813d061e443c36984d11f05088e06589111bc6055c9f64207840e093ca68820d0d2213f430380d922be0da2103c13d026a13446f182d307be11b20e6c2d5059a18c20c3c6b704ae170ca68412d802a001205cc4b50a31025e1b7800480c326542b0896e800b205c0308005012e0e4c140409780460dec229800500c21b9c590800500c218e452e834f1b7e025c3058982812f182c691406180460dec05c8a39017228ec0268005012e145c13e80b913da0a2c331806113b21a7c51989c51e7e0c243bc877f0ee21fc43059455067e3f54936805f146a08f40a085670c8a257c50d40618fd23d247de84a10fb61f843bb8789075a0eac07782bb05c61d64030884f070a22944a1406196e622fc46080608173008c1bd80b9012e001428b828504fa0e44011837b009a061c299852f19fe0734103812d1449081e2b08ad300ce25ca0e6c005009a27a4096c067025a393a0c3c2f32406061c20c92f1109e278a0c3cc050fd2159c96692ef04364e4c40d40a78caa170c949409780ce008c1bd804d000a4b440c381cd073e029c21781e71302025c6cd41cd8f2e061c32a940d1db218047b291a10d3a170c949827d039a28948c784010e1219fc16b92cd14e62b4c7dc8924839b4a4c36087e10f123d3433f82d707564b320c3d2d1030e069696e94ce830f33fc30c89810596271c8dd8d4a82e346147d893e12382467a04dc4cd0dce115a007cbeb09f9001640b800f0136))) (q (q (ReplayFast.packedGroup 6 0x38c1e882fb05d616dc2d988ef0386168400340e3807a0dc40ec80e30d6e095c2d0939f02ad038e01e81d91a9a0dc40718f7d010600740ab80ba81c700f40ec837301c6053617d800681c71bac1b8914d01c60d84138815701cb00c400e823a81c70dc412780e184f6012611d94691e9500f61b98371007a0124108800680930dc417d86e90dee1ba419b403d86e603b41b883a9067200f40248dc301c20e641cd94c71d0e038c0a685e10d6e095c2448ebb01ca0a2c1778edd05720b82072c37107520ce41448ecb04961cfc3ae80e51dba09ac7558291002a26720a6d4c7000e1ba417d9161203605340808d6a81c30dc4247403d86e603b41b8803d000e1ba417d8ef50736038429a83331e12104c50c40e181da3e0405881e50866041420982e8807b0dc435b82570912169401e8ecb05363e6201ec5a507360dc412b8ebb1a6a0ea419c8fe90e7e3ff43ae87030b6a3a1c01e8dfb0a52009c8c9813f0e82014407045b5a022079407b8edd01ca370a2d2c3711de913162c38a191a6e3a2472f90311bf908de8af904f055d0896112823709f90af61bd93a9191907d60fa82bd09890d361ff834d0bb1160e0958a928007000c724800323e637b22a3c38d077e151a197caa1065e2b3a112c6430b8208942ee42378d2a08dc4714547971e382224cc1b30931132e06e84cb11ce4912232c6b30cdd082e2fe820b061d0eee37586c710f613ac10585bd0c760dbc4168465099e13fc09f80270062046a0e9c63b1c6105be2d2863f03a6007496d82ff27d20bec2a383bb25660f441c7923d01621e6c1ad816f0b050eee37482fb07320e6c5c341839166060a08dc11b077606da2d2c8b3055218fca1293e925b6151c2de80748a8f18a4315930c855318fc17d86e927d245fc9de84a905521f9408088ec84171adc2dd92ff04ae506425985471812082c726879a8a8f095c2dd86b70f1a50648948d7707c61e6a28fc2911d910aa6275863b0b7a35b4154882d17b10b1634a82c927da0b14a2b4491847651a496043db8d6e147a1e9c4cd0dce12421e4cf4f282d0a8631c84cd22da0f241504337866e0e3c1ed83d303b60e640a6420b8736054c1b0414d8c7203740a69295041514d636786d307b5102e058840a8a470c542a343c1871e0bbc17c83bf0782505c9f881191abe4c3a23dc139163214021e0c2ef05f20efc4a283c085ef11ec1fc9346815b02b41cd83ef02da187c1cc852308fa11fc06e8037049e0bda291c39b07de0e3c7208fb101721b3c1ed818b22f50bde1c78e41000a1b2404086cf05ed0b4e00282d3118e06ec294813e866f0e3c1cd8d80864f31ac06e847d1f62159c48086db0c6e1fb43bb852327ce14d217bcd99066e09c2056c139064d0286375880b015a1b24175839b01420bda263c4c7255218e43748f5308a5131e26385a485a717f4169830e8b4b0dcc5258609148d131e12b86b70b86534418a887f0b4a4d5c26345a58b9a05dc50245898d2a1a6468942c9a7ee0b241f7457f99823d1a108c2110d6e122412b80e90afe13f429493e5006e0f8c6eb458584ae1adc00e807f08024f9413b8699258114a618b81170a5115fe00e8cc10d324f922bdcb6b0c122d9a2a3c21d0e0d0fbe27583ee8a6b2f84a308b5a8a53095c958452384fa0e12290c05704750cde96183368a3f4ac408b93e485ab0a1416a451789e600da271c24f043a09ca036c09f00d9133e0ec9232898f1adc2e18d6929a21a6466044a791c63252170ce1905c10d5e06e857f08420d5c934869914f9017604f822b00fe100409c805c891300c418a824f27c9040e0818ab6883f1d943bb84c687af170c67d9292866f07f411d40b9817218ba114c00504510b569c98422845308a49c785cd0726186411481df0dd620641c781dd004b1ea401284a7099e0cd40df81c107ae2d4c16a83370a9205b42a586371982187a114c393083e08a4117c6e90ded08a630c86150b9a0774114861527061b043ec8f450c3217340ee85cf152a12242af822e891331c4643904318bd107e1c989fb0c3218542e681dd083e08a61148f5e883f18545ac8615083e4aac757441f891226421ebcc0907ad0fa620f83e8898f41142d294608913157c580422f845e4c0a23bca9503b9028627580a085ef0cd417b8772872717340028125041e0e4c24484c708ee185453992a50eca1e142718c0118e21d9c55a44e3824a083c1c984770912131c305861914e64a943b18fcf060a138c28b8561184e31d405384d318b5145e5578a9b0a5e029c55544e3824a083c95287650f0a2ffc6378767156511de1c986150c1611dc50944c78726049430a8a130c16131c12e8c828913297c1c986150c1618645a08b3f039a2cb21c9c125041e0e4c30a86190912138c2b188f5046a29cc053897b1f9d138e3058ee08913049410783930c32185440c860b0912077428b85c30ac6138c53d8ae1231e45ec18292a51f9e0fe400c876309a61ad455e45178c2a182c56e4489824a097431c81250ac6156c5528ac3204e0dbc26686e7103209ac64085890cf10e4e52f86150c163acc0928a6704bb1b9c24483930f2e19542e1825d27fd13262808057219204fa203c30712b5053e8679468824b37540a78ab1000a00540a78dd509922cf45c581250a2e3172092cdd5029e351426486bd1dbe44540dd912d0af2) (ReplayFast.packedGroup 6 0x2f9ca3c8d1d07fe35c48e28d7f002a060c62240bb8c7e02c4071867f0c4e176c91f80e119d20ffc45980ba81c7375411080e30a9a2e6a071c63f0b7a176c31f83f3012a03ac36880e301d903ae1e1863f01d503b62a884f91aed03ae2de93fa81c70bec2a58dd50c7e02c44a9867b0c4e0a9404a923f07ca001426e90fb072e35dc099819a81c302c404a863f0dce45fc33d871f095e189c91f85db2426016c070854b02064912070c1370aa2088427b40c1a39219f205dcd1d09d62e6c113841281633754110879b0946484c27580b117363472058c5bd012a02c405d86e72a2a2c8a05dc4a30f36484c31f85bd017645ec1f280951baa006434e812b116602c45fc805b0ace01a4a008be701820384322867112a60cb4061899f131a10a44c540e19baa16f431f8d6723a60382060c06905160304070d18b0ce2471c31840c18256083c6b3832d0c8a03041908a5e81831d8c7a286d7157102ee2de94508163128c3cd92130b7a15f4a28933e80a7173435e8819002a1864a0680531c1e080c0f78cff09d615fa029c5cd0caa18e435e801504521e5ca0686911c0a04ec09c813306fe014c12692dd03fa080c300903d04ed014e32a8e0502721e5ca068f650c02080c5ab4049817601240588057003a1b44961805280930124049863f069901264598048817b113c88b8450809307f40028048817707f414491c90cb2103a058c1fd000a08ea057d0e90832471a056c21721fd028621286b50925020607582b91fb501fe9d0845d2462198203ec7290ff901ee0d18499034101d6905848080d3031c87e404f8e7a06b40898166807b00f401380750d6e07b424480ed074e02ec0278529198201a427e404f83da013a03ac03d004e4cbc0768007074e02ec19c8cc105920d8412890d101ae0bb404181eb1c5101a6164837b1f8a0d82027c0ed00e900f600a803d004e01a495480ed0c820e9c12b8075009e086c12784f7231e04cc5ab82c5057a18ba027c0ed009e048c2188f0280eb45ec1d34069807a4aa407683a7049e45ec290819d1d55013e07681e71d0e27d451180c1159900f612b932f000d00ee2548660804f0dc4013806901763f6400a8027007a1bac02780750c7e00ec7a8407586e2009c01e8e1f00e900f61b9837101da00f403d816e807b0dcc1b8803c809f0dc40138069009e387c13c82fb00eb02841dd404f86e2013c00f8221196d01a60138e3b002a093c0138371009e387c0508371004e093c0278e1f00d20bec1dd4069804e093c027825306e2133c034863f22de346c6b5406986e2093c0278e1f0775013e1b9837101da0e9c275918f19820ff45f182a9007b0de4634402786e2009c375803d0bfa013c03480bb198204fc018811706c20e641cd811f077e09cc9c7852080d30dc401e80270bfa013c375837304a601a403f826504c204fc2678223023207046c6887a80d3009c01e825704a61bac034839b11d6049a034c25704a6093c1b885fd009e1bac8a685210446049c47581d91a2e0dc42fe837310f5013e27f85030d2213bc20084891e81009e01e802700fe0dc4034935704ae2f641ed804e80d300f4013808100fe0dcc1b8804f00d20bbc17d82eb04ca02ec03e836128ae0e6c604807507820bdc5ec83670d3a00541cd83ef02be0c9c189407da7ee3fb4a3e908b294901a61b8803d004e01f403f806909c63d1a034c07d00d20dc401e802706e6013c1b280ad029901f60348371007a009c1b9804f06ca01d61cd919307de01f2034c371007a009c027807f049e094c13088e300ea0d747a38081073603741b983711f02464c29a83ef00d20e3494c40698df65264092806880eb093c03f8f4706e20f447f680f100fe093c4718261024602c405e8551015e0dc49f6824f1db201d41b893ed0235013e03f8c43049e02ec27f4027807a0dc401386b704ae24dc24482ef04ee161411d402786e20384027803d017613fc0ba839b1812009ca2b80e3038647240ea847d0a9e12d431b41d587360f020e1c0e106e209da0bac37105f20bbc1b093f71fda0b2408b8175071e04e49b0417586e62cec09f8057044503860ba824f007a03841b9801506e2131c121407d802a2cea034c58700d2335403e419da9ae26720bac37322f6053600a8c6a809f0dc4027827881771a442c4404f849e00f405d80e10176013c1cd80e3a3260fbc52d40bb809e0dc405d839b01c60e3c0ce83c909fd038e1b883a922f605d426240bb809e093c1cd803d06e20edc05d80e304f6015c7a3863d0299038e290827a8177013c1db839b007a02ec127837109fe0f244718b190a0502ee7c081e5020a19e2027c37107a2013c9d88d6106c1013e1b883d1009e07542058a5a815f028c910404f807a038c1c68371009e4fb40578253049e03c41e8827b045602ec0a681db0266037417b8200829b3e042d6867881770dc402780ba81c70dc402780af049e124413d40e182723d1a027c37107a206d40a6403d81c2038c01e86eb009e0e643a485b681c30dc4070803d0dd6013c07181c3076a0ef20e1c371126d05367f6949e81c3038c01e8373009e0dc4375839b0732053429a80071f42132a027c03d01c607841b883bf26ea00f40f080e11efa020c027850281c300f4071837103be0efc12780e082af049443d40e184f6038411584a681c700f4375837306e2)) (q (ReplayFast.packedGroup 6 0x128415d876d01de0cf438e87310f6615742bb85110df207dc2f587e283eb03046ea41af872a18f402e8f47050a4bda089d26d0fda1ddc81d81af1e7e1fbc3b8923728aa4dac19f80ef04fe044c0fa874b0aea1c940a341838c7e060a16ac4e90afd0b4e02c8b5b12b231cc1698bd917c22e940958fa70ec64c7c5d28d03198d0b4e6398b5b0d2e0c0c34c812b0d9e0f9418f8be10ec640ac2ad8ca90aaa057c1c3827d0c690b3e02c932285931bb403742c58ec6179c9c542bf939e26f44fb8f0120890af63078e3c8553083c09241598ac20562152c55f13a50846002811e83b3521496f41a18abe28e20c3c2cf030d047e686811f03b206844d389b50c2e26c208fc11f03b20aa44da411f936e047c4d881d9054a26d20ecc211135106860d089b7023e51644d841a1935201040d081d88423157c4d780e11362047c4db81a1a33226949b4821113720684954916d24e20afc4d04211a6d20842154c6e300820aa485889b2855318444d3411f8c2a26d4305811f13650a963ff861b1c76269a14dc3ff22e60a4602b811c81033c747728d3f1e2e3b0424b808085133bb42ed427b8d4a48da13cc45f1d4d03863738dd523160384498425d942a523c4c340c18c72030446f4121a8e24cf4090423b800a2c5a028c0510232064409f411f8b86072c11d943d023e26c211dc9b90b86195412e89af229626ac94989a70a6600544d0940d04fa3d0c3ed87771e7e268a010c035004208ea0f0d4e503c109de04f82ae84e71fac8204271a54e1d943c286a9060a1d8c37c876d0d1a073c75e93d326963e541d682c105ba06c428884a10b324d42131c1ad0981095e694858684a30a4c15d86670131093e29c8f58808f06b4023424b860a39dc7d34243941e28543058a10847308e4a6c8a408473182c178411d827e047427e42278d56191c91b42238ec63e9a10dc63d072a0acc844809f05a907be10781e585be3af20edc6cf072a0274a6d8a92838740b4a30820f0eee0aac3c28fc883070d34459407d80fa2c7a069cbd127362d0a034c18300d2070c12f800503b6001406981e083b701040d0c9b1136618244da418380d2098c133800503420dd49578183099a34320ecc55f135d060e33f818308e106860348819038606840028b4303b2076c2b18a6a83b713a40028d5f06fe093c7a341d9800a070c0348b4303b213340ed41d980d2098c33f81d9030612cc1a3835326850766133847080d3070c0028069166e4c4495a8b6b11660014971406984c6097c002837500d207640f781e480d300143708211287a45fc2e08f9700d2096a108c9a7136618344d841ef83de2cd43048b3283df185c3088b5c83cb2d7c50186170c1a2d920f0c57b16c1076e2af8b5a83b3097c6ea41c3800a1af40d0801506fd068612f8371038608a46ea81a083ab007ca5941c386fa00144db41a186fa00145b083710452097c0028dd51361066e1848b1c83073e2401a907882ff14e42c34175a24624ea0b7d4ef000a009c71094ef000a009c1b18d77000a53bc01386b909e618ec2de83f323a62c420b3c371000a206401385fd05a5053609c88e282933ea482241458d520cf49d28fb4827b13a43588127a22a13fc1fe817f0925046e2dd86af0e29040e8e18c5281db040c0938bf5023630cc61d813d028a2a749f48f51041e05245c192a50ec63d14815864501da4cb45e0903b0dbe057c0b085671a3a30ba0a4c13d2552005461c4145823630cc459813c80933d443cd804906b504f60938bf5023630cc677813d0dca52ba09ecc37187203b43078c34824f30ec5e080ed265a046c6198307024e497c36c820f0fda1fc43bb878901760e041d58a9d04fa0b5c1468af30c862002093c11b186603b461a86450c8e30dc2de88df04fa4e6c107943c823703b461a8c3b265a2f0408d860b1872182461b86e1024e085c92f8d270c8a04de16b840e824f03b461a8609186e2bcc0768c3518762f0408d860b18724aa4320836d170619140e7926d041e1fb43f887770f1202ec94d83951539046e0768c3517ea46643058c3881db046c0764103800a2cba076c0ed020630dc61986151871046e357811b184503b60a480ec8237157c3e58c3081db00e45798103186e03b461c887f17ea2e0c08d85bb0bb603b461c86af2661046e16f8005165e083c75e40ed970603b43229493000a3754597820f254a1d8c7a286d91875040e32a80ed820630dc0768039015103b60818c3701da30e4619811b023f014c1c9411b8206072c61b410381da30e408186151865045e1078dd48207237c2e18103280e3cb2081c63d007203b461c81dd0d6e095c09e40ed81da30cc35785c3000a2cbc43f924d0bfe2fd47bb825722721e5c5c1863d186e4af457940f18dc219f2076cacb24a903ae34887cb03ce1b143688cd8809b006c02640e3a9423d642d740bb8f121dac3bf87c6816318fc05883f3017612043cd8dd5095e0d6c8e4867e817718fc05880e30cfe189c2ed923f00b60fcc32a917f0dc2025405d80eb09d634740768227049208e46a886bb0a3a453a076c0b101c645fc370867f0c4e48fc1ff88b30c7e0fcc3158655028a02ec07585db0c8a214c0708d1d0ace0ffc1078ab90dba1fb43b2917b02560c841bf81550bbd03ae31f80b101c2038c8bf867f0c4e0fcc370923f0caa02ec2ed805b012a) (q (ReplayFast.packedGroup 6 0xe7c74242a7818645ec88a83ff000a023c20082d50266146c07fc641050a26b42e580ff07864e42131d11507fe0014061808f0c82003c1c982d5050a26b432c823707864e44278425383ee030c16441f7801e030c27486b11f7e427436788c7092610840fb821d04120aac7b389ac83ef030c88a83f9080200148cc800f213e4274463802b0d6204ac3678be301be04649d18a5b212a18b41aa820f023e0afc0ac81f6805700b401580de846f00d40ddc63d0b9606ea0fdc63d005a024c066920903f6055a0e0c09302ad06ee142815682a74b7c27e40d38412358a00ec8b3027e015c167400f89d2007418a83170376003c002801d0d2e0c5418b88c7037618f435c80c309d218bc31a8093050600dc88a834307c60fe41a4806f1236149c09f84b502a6252c04e815d22e218f434b863504fa034a0aec5791791034e10786cb002a0b4c2af80d282af18c415a863482a3347452d401d803a231a085c2ef0f6e233a06fc03723ee04fa00ec6b9000a3e0c00e80df0c7a0bcc0dd820a81bf030c27487b7102204e406f401d89d204cc00e84fc81bf18f43db81230e86359409f401d8666054435c90cb01be427c08c8ff109ea1214292846308c200ac00e8031065a210c18b80051c763d940e0815d039245b42db86cf0da2042c1ab91ff046e0b9c08482a302ad042e129810b06d5070618b802b0382094c885415d82a21ae4865811901be3fc419980051eca00ac71d909f09ea12142928461003a00c4196884302ba08dea34815682bb1ae401593b5213e054418b80c3151e0b9c31e806f0b56042ca1a81252112292c314888c82170f3c8af863281bf0ccc0a886b92196118c015801d00620cb427a8525086e046418b8337000a0ffca349435018607140ae932f01be18f403786ed20ea0a9c11b40df8d72054418b9435038a042c282837107324ed484b8c150c7a18b406f85471a0a390c1318e1082bb0cdc19986b902a213d442190cb000a0ffc018946908c20d1c1b9815d04710d1e997801502950cde092932f25a10cce00e802b006613d469083dc82ef05dc013414d8a0613f4913814c865b108486585170a4d0c9e35a8faa863f12c47b94313a82e067a17cc11f029202ba17bcd7f26ee113a178cbc7216d0b164ff853305890ba682280ae858b4b944ff42bda08a2762152c55f0a5e282211cc239148a28f413fc615148d089e274849280b7016c21541f5a08227620f7c6e103e903061ca806e815f008c0f789db0082009c05789dd0c22277c002811f255203044dd40af815e008a0f7c02303de277c30489dd015f4da405741ef80461b84002811f255242c44dd89d313ba278c2ad89d722f604ac12582c51f4d03066ea820f00461b840608ac713c5008e4f0802313be185413f40a7800a0dfa011c0a713aa278c4f0802313b6182c30c89dd004e07348a589d88047029c07089e11baa083c011801513763f3c10840a793c2029c4ed8015054a277c0f7865513ba184c11342a593c2029c13fc9db04e3186c113d459004d07be0fa8f2d0dd20e7c05840a793c2182c30c861513ba009c05389de82273e6c087c117254902be15289d8807b009c01e93690c1a266201ec6410dc63d542e6831b192a1a443e54027804e280c01e827f13fd00f601e80af13ca009c501863923020e3c672403d807a2812057c005015e00f45028a07004e280c409880f023e043c4c790ad140216e41388112821f02bc503828b021e2742089d2a9137d043e08f80271406204c40783071a4e41049cd902d0dfa1d8c13e82b7034e03bc7a2940d1402043c8ea40af807a281450380271406203c002811f042e084c4c7836d2552274432289bf060e1aa49b58113246e03bc80b93a6807b009c50180150c160e4c0298a00804f08440138a05007a18544ff403d822e281c0138a05002a26fc952876320561db418286a30cc60af44e880ed128d009e01386e5007a1b1c4df403d940e009c43f8a010016047c30489ff1baa083c952921f0ec5009e4f28027000a047c01e89ff015e182450040af8bc22794002811f004e281c01e89ff257a263c05786a9060a203c4e88667039e044c9d38e0d028902be31e86a9044e48dc1d58a010c8a1e142e186310eee3f8c4e8403da72e263c0f78dd4804f2794013898f05be001408f89d1131e27946938217015d009e4df8005023e1af440a802706ea0ba4061846500790ba631e927725a904f6020911505d204f2056c76901590bb6351916684ef0e5413b422587fe0892036c39500d90bae2dd94c8835b06b4a5541fb8b8607ea174c3ff1c95070637581c081ff18e407f42e1a3fa15c214ac5c907d1082e2e184d082871ab40a1416f8ea6237c13e82948207045c75e40ed860a3f3c26d92a4815f27fc0578027a65e05bc00a8b8504fe33e4478831b01da0dc4105802681db13ac5e18c5917ee040c095904519be1d8c0af8f450aa23fc42b386bf01d9040e2758aa7155a23c4501940f118e2f6407691a70d4e291c081936b1a1248dc0e487ed05be107c3828af482df09fc0b786ed05c218ec36a8dd5126208cc1108b5685c309fc0b786ed063618ec9cb872284ff22cc0708234815f27fc0578a0301c22e02057c9ff14e2375411682210466198c5ab80ae83ef001408f89c5147620944108305254a4d2c35493d3039e3af43b186fd0362) (ReplayFast.packedGroup 6 0x22c6db8dc921a21c3a039c09d00a2021c04680db0dea49e46e4405180e6014404e807501b6036425583a300f605e4059409f8ab2252203ac07300a2027403a86b10d661abc1cf947900f605e404f407b813a02240438d8a80eb01cc028809d1eca120403a803300f605e49f880b384c6027e0438dcf1b8e35f4289891f125e15ac48c407b813a02240438d8b068a3622039c09d072a01cc0df81b9033d01ce028809d00e612b42c640739eea1bd48d685490d361634043808d096a12c42e18ddb1ba6179442f40518ce602741ca808500e613ac04f816b02da02cc2a7847f08fa01ec0f5934500a101ee27580730166153c060863d072a027c0b680c701a6140403d81db02963102069c4eb0a9e11fc31e8673072a04e4211820b050a0ac46cc86af0e85014631e839503d603740d1813900a2082c9fe40b38c7a0e5404f816d02d613ac6b880b304ae12d40f589ad034604e4126409f833e34740dc83ee813b19cc0ae8255013e0abc069809d0112022c1598e551cc60a8c14f82cd283a086a159c0850112022c25f84bd11c2245445b83850efe1fc48218d0911ee217c28d83d6855f1e7c09a9402855b001444342a78abe233204fc255013e25444ae9207010a022404589d9070a1dfc3f88d0910be11fc2e182a70b6213dc2b38c3d1f6a229a153c63d0112022c14287a31ca6507468e42a58ab224fa0aecec502b9098e0bc8f650d62224c295807501b233aa12ac191010a00dc27f41d9a902033400281d9023d094e6c185e71b2d090e371849a83f721b40fbc6a920950766043808b101a1fe44038e470ef61d5c71b829703a720a40708830835f0a5c9aa83b0819b466406680ed81da2192066c1af271e03320d7c87d019a021c04581d312ce00140b38897214e22b20aec9350ab623f209ec85f010e022c09e8da91b5618ac2f28dae827b021c2f385e91bb218ac3e9412d811a021c86f8dac82171584084c55f1099034e2af890a819b03348cc80d281db158c48740d38abe243a066d19912ad00de27784eb09da08dc03680368187030c049855f132a0e4c11486bd0c7a3d543058a3500a61bb2061c3930b9a1af430a824300a6284a049c0931572024c30580c31ba2030c0498053019a0fc402985cd002a185430c8477193d033600280930fb61d9400a861516da4a9c5da40c38c16024c66180530c2a3312049c093017f00541144093802a024c002812d01264bbc592821720821d8c68189bc8127025400a80050c2a182c06180bf019a231c8bd82a514c62a0c10b80530125033600a80c3000a1a7c09580cd023e4e644e282170496337c92f8d270f9203b403282b901123ebc29e84a105ba4d42066c55f15a62702061c9d90abe2b4c5b740bf9c16047a04ac0150725024e05f934b1745006e00d8846811f0ba408f4083857a047a037c093012a033406791fe80b30a0431e80590266082c03795011bc501be140863d00b204cc105939709f62f8c03792df046e15440c881ae80df26b431e82850c6a12bc03785ab046e0ca4123819f013a03749fe928c81030f8c96f401d84f20202003c4e909fe03fc039813b09d213f4047801d000e03fc0078108803b003c07f801d00e6030c274847b010613f4047863d0266082c0698deb282a0b1a084c6b503b1034e1cf80a71a5a3bd4048c45f004d023e27484fd018603fc00e847b010604ec0998073001e22cc11786f7014e030c04786410c3e33fc96f83e507c618bc3388ea281073df404180f5033d01ce88a88c7001e13a4358849307c604cc8cc8fb701fe04a437195070e860764175813c803b003c274809127e6231c09c81330322007435891150a4e0f8c09480370e861b3c069401d803a231c0c58191026604e404880ff001e030c31e806f0c3e01cc37681f7079a0abc15988fb02160a0c12f826d19fe135408487a109e21dcc06c85190c0e0fac03b4073918e04cc04881390c3e18f400e813b0316003c9f9911505ca01cc1428319006e0b849a9860680e7003c9f988c703160b9409980910272187c061863d032203fc274904d0c6a4ff4039858102b907de4638133012204e430f863d001e4fcc07f84e903ee18d4674807283ef030c037801d0dda231c0c5800f207e46d200ec2f3118e04cc15686410276064409c80ff001e030c0a582b300de1b9c370801d014e07dc6208091006e0fac23f8cff0ee6031499f94470a5907de463813b0c8206440618139026602440a58037055e0ab4007839d00de1b8407f801d014e187c14187970c5e523467f825b0ce24dd4062877302e205520ddcd1f1975014609c813300a2052c06f4129818603fc70a812881ff003c54a800f03ee03fc0dd822903f64e3c96841fb83ee003c07f81bb0452098c63580ff2412095416a41bb81fe445420083f9018613a412984ff026639040fd82d50376095610e825484a744541ff80ff271e2ac20a5d053056503fe07f825304c6052a129c0ff03ee094c131c0c30c7a25544638005222a10041fc8133041607ec16a8285135a06ec31a84af1ece3fc4028904c84a7231c0029115080204fc08c8ff1001e0e4c43d414b81fe231c0029115080204fc08c8ff107fe351207fd11507fe094c0a58ab1222a0ffc00280c3011e10041fc84e909fe0b5409980ff0a3606ea0a5c1f704a6098c6358263001e029c15381e70296))))) (q (q (q (ReplayFast.packedGroup 6 0x8a441486e905fe18fc0708dd51ea64a749cb8dbb27d208843cd85bd07be1d140b4946d0279025e0288075012e000411480a5271e253c2af8902816702240458388814b4e5c04b409f810e022c14c4097812e21b43ed877701163cfc4374097813e001404b409f8fb61d4c04580870532083c3bb8e47000208a46ea88c4812f000411487db0ea6021c045889117a6375203dce93112101460008015055a0c6c44e805111ae044c3bc80b280e701ec6ea40518002014430a88d880a3014407088d7000a221c03a889d013e21c402886e700e61bdc4244075802a0002028c00100ea045c46b80c3022e235c00081cb00a101d6044808b000a221c91688b080a3182c42f4001819a0144039800080a3014403a87f880a3014400085611049014602880870422022c04b829726d2217c3a88f451a1220f204bc09703a6027e043808b214d025e40192a910610006000809f0002025c06088630c720292060c001010e03344248075107e022c14b87512056391c42240a58002014404280e1048642b442d884b0c1a217a04bc001014901d604b800100ea25242ae88688167221c72388b080eb01d42ae80970ac623e203ac0010166216406087ab00e9030602886e3012e000442a8089011a1514094885080eb1df403a40b3812e00042b0855910a9025e04b80b30ac62452059c097000221a2052c10b10b102760028898812f025c2b0809c813f0014420409d8002042404bc001013a025c422409d8002027475b808901160e143bf87f11a12217c9b48050813b084441893970c7a01440008085013a253c12181a4813b209431e828b00a20214121803c812f158c45b407b841e48b203ac0010112022c1c2884480e7158c466405181da000641b80cd03b2025c03d805100e601d41cf8089011a021c0458001110222bc81d8e611b921dec0c98757052e12344b6400180a201cc03a839f01120234043808b070a1dec3bf8e611b921d5c3f88191031a380474580011f6a1b6c04e86a5052e217c85688aa8003022404583850efe1fc42b38001114e156482188a3226e2282000c08901160e143bc877102f61aa418480ab0002166426b4075811222c446e88d5113a40ec3bf87f10ab23ed482188d30ace44dc4684073800a025c41e80730ace02240458075110a07dc441407580a201cc2b3883d012e027403a88070112022c825922d0d4a1aa4107821710be189492c88a8813b022404581fb10dd025e04b82a711a9025e02892a9012e201a03ac07319d202240458075073e394a039c0730116027c04e83751d990276045839f1dad01ce039807b93b2157c45b407380e6217c04f805100f65034060407b8112022c1c287770f0a01ea04bc08901160e143bb878501a60eaa03dc5990abe0eb44664073813a027c03d80870116025c6d98087011601cc1cf40978322231a03dc5e1013e02740288087011651e4052807b016624bc2b489490a9a025c3e985091b71025e2b489490116063407880970b3239e2078c08b1cea167476a40b38112022c2b686a5227e22ea052c5e128f2027c052808b0bca3b42052c09f013a1784a3c80a50322014486881bd224633ac28040a5810e022c3e985ed1b52411c6d9409f813a49ec028862b0c4a029495180c1013e0634984409f813e02cc04e40a5813e014404e80a50167021c93d8dce813f18b4028862b1db2027405980f101ee03e40a58051018205ac152815d10be191c04f414b8c5a18ac76c814b02bb1abc2ff414b99d63b641d994a30d6251e409e40f98c4a014431586e10cfa128c9fc8107006a1c4c0b5834a81ef189431592a301e2027402880c124f6021c07b859b1b9903de0438dca81e302cc316862500a218ac04e818d014a4a8c06080f901e2063407b859b01a639fa07bce951d0219a4152816b22be3a3a078c6250c5a18ac95180f90b3a3a04069c7f9101a0b7c41840b3813a021c028807b0c5602cc06985991b45034e028862500f602cc069818f17de46041d940d38c56021c6ee859b1bc102ce028807b0c56063405280b30b3e167479c40b39d2e166c74d409d813a18ac04e80510112021c04586250c5a034c6ca8e6f0166029473592a301f2396c334896d054a23248ca904b0d4e24a2052c62d0f3e02943709515197d034e04e862500a23b64044808701a603c49fc82c3020e007c18090ad10be029412940f181ee03c43cf40f7801a02dc05a8089010e360c6cb8d8701b743ac2f38d0e81a70144044808701a6364405980db1c9203dc0ca91230a05036e044859d1cd102ce02880c10dc202ca069c09d0c4a01440a580d3018202ce0f780b281a7034c33d80da82971b8406080d301b725b4152856d232a24a2069c59f097a21cc4668087011606ba060c089010e022c06d409d80a20224043808b0f2a396404e80c11caa034c72b859b01b723544ec887912a20e148a9829681a7237c02886e10b2e02ca060c79f094618e417a84870c6102ce0448087011623544ec8879129e0e143bd8757052e38dc4a88889023d0276044808b1cb21e54028809d0dc21e7c72a86450112022c03d859b1cad0276322879500a202240458623033238fc03d859d1cad01ee0448087011623544ae89d910f244fc1c286a50ef6217c3ab90ad052e254203ac08b01120dd4728407386ea36c2028c073013a014437a8087011a) (ReplayFast.packedGroup 6 0x1e1468c86d8814b186c013860f0d3e029460c85c3028608f43e0932121c2301c3bc877f0fba1dc43f8805f0d81050e98c842703d21dba052c60f014a1f0498c84270ee2199c7e640a5a1c23ee43bf86670fe239ea043c9b517ca101c0528b050c7a021a052cba9136a306c34f80a5246e050c03a40a5983626d45f28ba9080e02944b0869f05b20b7404481431cf6497c3f6828d0741050e11e8c1b136a2f945d480a51992170c7058645270e050c64d87630a621ef47924089884e0fec0a284a10ca206ac3d88088814b1a7c35e814b05ae0b740a8815d224a09cc98c40879752258460d80a5010e052e13d83ab0bce052a043c69f0d7a0b5c0a882b702ba109c1fd8145094203bc0d5808682bb08f42f3842f041e497a0a8c6bd21c24e6c3bc820f0ee24c6c21740a58d3e33242e1815102ba43840a4884f0ef21dfc3bb87710fe21e1498c82ed0db23f5402f83ad0572043425080a482bb09f4318864524be383421341518d3e48dc6938fb9247212840f9874e82971e1c3b89318828726d464d8ba9080e134a09ec6110c36291a096c44d004d04a6304827e82472c2430a8b0c823b349c3ef925e82171dbc3c287ed1f2a050c1d58fb524da0b040778575016d042628880a48177342405d87f081f309b42ed40f795da2f9416f8bbc81e31d8c95240ed8246503a06dd0411f9e2dd2069c2291561004e1c7801307aa0f2c60440cf800a05f200ec04110ae0072066c07d143e00ce24188e4803b007431f86e122fa09a4366401d8c7e1b849cb94ef22fa08cc96d800501c2007438b811900662f8c0a8401d819a010437086c50d1e18fc34290ad247e162c33e917d0d9a097c1369199255212a4070917b277a484c9bd801c819b01040134051873e0142065c0cb019e163a060c1f5023d029e9368fb509420c143c4876b0dfe0eac1d692a51f2a03bc0d580a681733ed420a83ac80b72d44952401783fe016c29085008003000400b40b780021cc205ac00126a1018e00080628167000437840ab80024caa053c00124910296000829c813f0004907409d80021e4204bc0010e390236000871881170004811408980021c6a043c0011fcd021600087d480f7289c2af8a0a80eb441c98c4057851e0a4c75040538d5245a2011ca150046290431d80528047293c50a8005023e014c31e899d004627d40d08167139a4df40578d030ec64a9a029c02313ea158c2af89871c6228e2014c12b011d008e9be8a4f00460004002811f10660c1c014899d08a605ec0298a4b00ae0674693902d20824e6c37e82d905ba1d8c13e81a71e8a50345238a150d4a47542af83830db5015e41c818280a72674002811f05be349c1078dd5033900a62298005107228542af8a3909d6091c08f836f05ce00a413e828305f2075c2c180dc805318f41ca84eb0386422413b815f043a2d5c2aa401b8656006c02b802903aa2fca014c32b07fe09b42eb85d503aa003402b813f1f22006c09193a30052014c26a807500f635fc2fa8f770c5d01ee1ff823480eb0ffc039c4d500b30bdc013405387fe175411688e3015205a435d8875016100a61ff826d0bae1ad41ee80a704b208b4014805181624f6a014c3ff046a13546bf817114b5003619580e1053600a402985d50bae0034028405386560a42028c057065604fc2ea80e1274600a402886bb002a291c3088a4a80a30cac14d802680530cac14d826d01c2015c09f81d50036238c7c88123041e04ac2dd93a31ad23f7c34e80a71c3e097c413863b04b20f1c17e856721c64ffc32280290bbe0c843b18f450dae2aa2014c0290c3626d410f8604805309e412e8dcc801b015c195811d027e04641878ff1014e0d7c1e380e30171000600080150052232c04e808b00a222bc79f87791f3600047dc80530d461dbca2a80ab001a02d402c860b0c2a4a9c7c34059811622bc79f8779022625a2014c02900b20224045805100021a7c89f864500a61fb47ea87db0f0a3ef41d583ad05ae199c2ce88ab114e18e473940598112022c02880010d3e44fc029876f001a02dc05a945501b63ee2014c001005218ec31c88c50c2a2322014c0530fda226c9368645000200a44ec80c30ac2231402c88448053014c3f6889b24da1914000807300b2231430a8619119200a445a40598b7a3cb446f828907e649ac02c407380a60004028889b0fda49b43c28393118a03841d58667119101660428be280a7014c3bb80890116001471a40538eee391c000876500a64a9400a889a80a71ddc72388b700e621bc000831b0f3a02140468087041e3754092807b006e0e5427e83f70c16122c42f855f00a6276446484bb116a0fe402c84fe80e70c6c3bb8753010e022c71b809f022e01ea028c00100a201d411480a5000a01cc4488883110a22644da8087011602cc3bd877f0eae1fc4684885f007237545e9886a80e7001405280750002014411480970002022404580c110be183c4b280731191030600080c10d3e3ef42e180cd00f6231445489650ef21dfc184861b0ee21fc436c805f03ba19149498922819b0224043808b00723754107922d113621bc089875505310306044808b12d201cc46540a580ea014406080a527d236ec9cb863f1baa1e6c2de83df28da0c949bf885f027a04b2060c00100a208a405289ff0c2618e4841885e814b000400a80510002)) (q (ReplayFast.packedGroup 6 0x36ec99f800500e22ae431f91770c8a0ee42d385590162159c2a9804880e33d4410780e1023e28ec20489d88027009c29994cb12ed002e7ee87e4800f001c30c8026800f002c4f78a43138e0014003811f250a004c3ec87e11e8a1db40454007800e009c038834f1c2501c635e8176800f002c0038001800239f2003c027000e021c00987d91e8a01c45d58b9520862e7c671861b1751021e0038a53004d01c601386130c360e54003800b000a03440438955058a004c03887d90fc22c747a280a681a3009c30d8be9193a106c668853101cd022e9068fcf008a0c1435183410f1246ec48987e92402029c1d58f9509420aec0d585eb047e03bc045806322b9002e00582292a31002e114800b250a004c3ec92c704522f6c6818e9880273ef4261400b81a2034c11480270dd63b7c52984eb0016040c1c78775048e077c0098fdd066a057c086812b02ea068a086d28b19be1dac6ad8be8820713ac092814f0991034e9c780d3045e009c9c782290c3606ea068c00b023d02a674f844708be34c2052c5bd0c7650946ea94ef1aee029435a93a3118d029631d84eb1baa029496d8b9b05f902966ea863b0b7a0a24a12838b25b653bc6bb82fd1eee02a427582070da216c405280d101e3055401340d181a21bac01f40a59ec6436a02fcdf118250126024805f13d5027e32384de80934664024405f80be0842049c611004d01ee18286fc80bf28c402f807b1326085c0248093145a079499789c2812701ec4c982171416207402490ad255228ac4e185b9060a4a9c0e78ebd26964f4c37e855f0ec60aec32680ef035602d428892b680bf01ec4c9804900be28a408689c3003a083c0f28a2c80f7051c024948100f5017e99780499462017c0788023028e024c0528103051601246058b97013e32b43098027000a2d2c089814b19460b5c703409f8046029404981030516051c02f8049172e2f5c1848639281a195489c85c304fa3b641c0809f27fd044e0a3805f004603c40498103051601240528c0b15a62e5a081c0a50046017c0a3810319c6044c651914b000e322a089d3970207029402f814700922be2052c05f0046024c0a380c319c60294305834f15f502960a3805f0046024c31c80c314ba0294671834f0c162d32052c0a50126008c078805f01861b9c31c869f042e182c30c811d004e073460640a5804603c4049805f028e030c31c8a5d0dce2dc45dc8b1b01724a9a049c015004501b623c848a80bf03c401180050206017c6078caf127a2d3c0368afd0126085c00a8593173228c49558ebd039e4f4c9a582d905ba06c428684a1016901b602f8147020632bc0118237128201b403ac6191e8e009a02fc0230206001407880150c2a183c6058b97169628c465686a3060a170c0528af905be4c1403a92370f0e1e0c11e86450fba1dc47a293870d82017c64540a5804600540818615172e00145a580f114620c1414580a517ad040e0788023020609c460741038046040c0ae80151731040e5188023028e4e5c002817b02a224f45a78afd0226040c3c387ef05ba0eb49368fb5035612840558737022e4f4c7e7859d0789054601186a3272e00140a8810315ca4c1491b8dd50f0a1914107816e82a34e5c00282df15ca044c3f7866724d905060ab8187050e471a078c15102d205ac651814702d205441c78281195e03c40b38b9681e3051c0ef815102d22f5c0028b4b004628c434f838f083e1dbc3ed87ed0c1e4c6417686c11f6a49b4656823d028203c42b3864512be322a0b5c15118ce05a605f802282a318ec479814729de05420aec2710045054696d8ec681731d8c3b28f450f0a02e20a3c97d0ac6282a086cdd5145103c6353850d0db5027e18487790efe1f743b887f11f7a3ed402f85670b46322a000c3390726230c000833907262b6a04bc00516c50226077809680030ce41c9800502ba000431c809f05ae03c41088089047a04343228168821b18e419c83930cfa19fc37381472296043456a8c9928ce4aea0a3ccb9021b170c21e4089860a0b5c33186a302a2109c1fd864501de19f404486e7129903c615d82b9084e0c140cd409f8cc60ce41c986a3247248dc1d587870fba1dc47a1809f05820cf419d9319060614345ae85fb1689027e25086a30ca21f0c392873f0f761874298809f0362051c008830d048a3e5204fc33b067e0c2c122400186720e4c002815d0d46027c91c923707561e143c387830eca1f743b88f4301e2192c96282ed03621a8c1828ebd1f4e4c64176834109a607c4022810d000103c619c8393000a021a000cfeb0001027e0ae809f1e86244c3f491bb0fb2199c15d81ab094203bc3b68097812e194204fc33907260014351809f01e2050c33382df1cf6295457387f11f4e1e240c483ac81e3027c19c8393000a05743518961199226d458285c3060a0b6416e8089047a05ac3229387193614c426987bd01e105ae00289b502d30aa40e7409f800a0ce41c9808706720a2c1c9800502ba1a8c0a186671cf61fb43f787f10eee1dc43c48557075a2a1c7f08b1c812f1e043d88097013e019419d415d867205742f086a30d7a00140b49237075619143c387710c26179c013931928be07820b4c1690c26009a0b4c2d70c1e0ce41c98e07147d05761c98ab082a30c1435183fb028a4c642ce86ff25f1050e3b187651e8a) (ReplayFast.packedGroup 6 0x1acca38812b1f2e1b8c2c5809300ae07242d483d9019e127c053809513e5029e03e8c9e812b025411d924116f1025692380b90ae63e9c5a340578dc60da400380932a22136422e8a3f00ae02542f280a71ab1015e8e98056819f16a4082806b0159015e9bf80932a221b8c2c5836909b2031c083845d26f6033c2eb827504b6080c02b899a819f45f412f80328037033c07283fd080a206431d92db17c6310c00d8dd4819f033c003800081cb3e2c01140e383721032027c05d009d009e21c802681a7110c01340cd8882009a061c43f004d02ee22280268163112401340a78896009a052c455004d027e22c8026812b111c013408b897e009a044c43b004d01d622d8026809314e42c840438a721dca012c55500910056352809e8023010c128400b8016158c00280b1002a01d405386a7019a13ac012400b800a004406684eb002a01d400586a7004b025401240878f0a042c1d64075810e01d406180cd0f720692043c0c3222a13a47ec83fd0662033202bc0d300ae36d41468dbc80af015c28f4075818601d40708087019a13ac7ec813d004d01d600280750112033c00080cd2412030c14083970542001a044c08702520002043c0890ac6022a03ac0cf019a4824071801500ea08940008c7f0ac618240444015802a158c0434075804e009407180c301ca001470f80a4804b01d42b18024814b033c0738563011602c405d80a481cf04f404440e5834a0332071c0c3019a038454781a481b711a41fa802681a73a846d3828f1d49004e009811e81a312e4013400180022902011c0010045033e0008a46819b000443d40c380024b4205ec0010a6d02c60008b42814f000463040a58002300a045c001190902260008ade810f0004644407580022f42037c001176500960008a8a802b00045714011800229aa005c001157d001e3068026800300440128007002a002ca2c800080cf1544024405d89d60122008c011002a002a008c06700222a3c02e83950c7a00dc27e84ff00de0fe40998f47119e0332033c011072a143c07f800700ea2f6c7b7863d010e1a8436087db0fc21d943bb878900ce036c107929b1d31021e0088025072a47dc02e85231e8d01d6012800716a90046a2c801100ea51640088067014e5164003801118da1a7c0524067800e033a008c067000e0014a2c808701122c7404b8007000a00540088b12811351640128007010e0224024917b0256005494587630eca3d148158785075603dc0588a428113516400380870ab62f2c044801517150226003801118f9021e012800717fa2ef40458007000a009459490450ab61d8c0248015183e340c5be4025802a002c6f580891c761bac04380bd03be0e3c01240bd800a001c0928d451fde03943a040898016516404480071465029e00392c6814b13ac04ac0a522f502260038a9e810f001c9cb938f1ee101d60038bda808f02f401340078112001c2758086806f13ac27686950c7a070401b4007802a02540238075024a0e542e680070186357c31e80a7019b08dc142836f048e0b9c15540bf825602a204ac0892412021a03ac819008e087411580750129029e2e68f47000d022630a85cd008e206400a863d000e030c1e98a12809f153c0244047817e0054053809502f6022402382170c2a182c2039383063a1d8c3b6902b019a2ed46438bf11e7e515419f903b0ab6013c39d40cd814e02240238615042e101c18e876320563d1405780b1a8c23f540af85670a7a02b668e8048811704ac04540a9a2f60122053c089014e185457840a7802a02242e6861502462bbc0088aea811302542e68015000e030c033c6e70c721b54266839122da49c4536819722f613fc46380e30d2a0c443174047812a019c08f40118d460c2402380a90ee2515419f87d70022029c029903b030a0b043bf87770fe21e147ea83ab09420222008c6a301521dc4a2a823d0fba0c2419f8fbd008e2b4c0af80ad009202c42b3850d0aa246543488695143e17fc008864503024daa058d24703020042056c771067e157429e853f2472491c3df80ef03f20f147fd94de81531de43f780a920763f5429e8048808f011c02480ad0ef21fbca16903a815b011c02483090d461dc4a2a85e30bce1efc29f8052808f0c24351853901521f743b88fbd28aa0cfc2f185e70f7e4dac02985070302011a054c7790fde40ec6838fd480230c24a2a833f01520eac1d680ef05720f1439a87330e7e1cb4122873b035a0044824904a81530c243c287830eee134c22b40a780a640ec3bb87851a3102960958cdf208a057c3b187010aa1022e8bd80878ab6012203bc07708d6009a038c3e725bd014610b80ac8027337c4ec400d873e0332005c00700a20034135826d238a53ac1688221000a01c4076800b045a031c3cd863b0b7a0e5c0db80a7014a1b52006c07100a2001400386bd0b7a004c076822d0466022c09f94ad001a046404391151fe2029a045c00700a2001403880ed045a18ec11985bd29de022c8bd80a78c7616f40a0408b991e24ec0fe8156810f18ec01380a9010e31e2009c07100260144038820f000a3a72043cf7f0bea12ac7964071800e53bc03883fd080a2f8c7d1800680e3001ca778e3900a33754003400b800e4e5c003800b00a23752005c0070c7e45dc6dd84a905f61ba407093bd0016001c07088b30026))) (q (q (ReplayFast.packedGroup 6 0x1a3c2ec80e50142055ca2c805500a203c200fc02d003e01d40668d3a805b34f478a80b11e3d007e69f80bb1e2d000e00180351f4602e2001c04702de03d4062803102da000c96d80432981000e001800503a9000e02380f5020205b400f802d00623094064816f028603140058035085a13fc1f081730006022c053813d0d9e03e2045c32f01a2022c55a400382623384066800282db433c06480470202002c01a842d01b5011e0b68035008e3e8c867416d8016032401a842d02d901a603481711a9e03346ab417180ea02ec799416f820a03f40648035001610b402c816d821a4ca2014c07709fa12c434c802906a105ae258805780160fb200dc01b00ad006600d8018801b006c00640238036194a00ec01d004505a600d941282cf0c7c01140df8036037a015c01b005503ae011801b01d5057600d933a8237046c011407f803601fa0add4650045055e3f3802282ab006c7b5406b803601aa0a9c70d004505461b68022829f006ca83414b803651ca0a3c01b28f5050ea3f802282831f2c011413f80364e8209ece27004504a68588022824f3e5c0114125a15a008a091cfbf00450476366802282331b1401141178dc6008a089c6c300450436357802282171b840114107803627a2081c01b17f503fe00d839e81ef006c0f140ed8036079a073c01b13cd038600d89ee81af1b2c01140d580362efa04dc023213a026a067c0d50045021600d80848187006c89040b980ba054c05440a780464cbc00d8804814b4cbc01140a183da008a04bc48d00450156005937700a9025600d8cdb03720122049c375004502267168f0d0a1a3c2a037c06f275a28ea037c57300dd021e04380891a76029478b40898112030c69f40879e2634e40588f0e810b062c0f34071852a418a037c56b143501a67988f3701623552030c1c50091017e35386db0ace15cc056404181ae3f0a00bc6a9051641143b18f450eda40ac6848556801f0c1435483fa8017008c463800f0d62002c00b82270102445200ccc171f6a2dea00bd2af01fe001400786b12332002c274909d044e427c05086cf0da210742108017222a33040158463003204cc16a8209040a09d47b38c46807b047c66f80ae8033002c002911507ee13a400780ff0142427c030811f0cb62ac42e98a72801f003c02086b1001613a4093400f8d62466400581ed216216ec19386cf0da21b8c46390f50bb2176c191802b0031002e99784e909fe003c099800a801f003c27494ef06ed003e002932f0016231c09c8133001e44541fc88190e5d003e35c8349001e231c00581390d7213a488a8403029e149c0388359196d00a628a80768037466401140158002008c35787cb002a00740284015802a006c3844015802a006c014800110321c2c0118015003600a400086af0f96206430182051f7e2f8c1fc84d48053000401186af103213a447194952651005600d8001002a11847ae80150046000427f801b0d5e0fe440c85c3049252b200ac0150045006e0118401002b000435787cb1f7e1352000c02300020fdc00d80150dc2389c01e805f00d201bc82187ed0eca001401484fe80df1b84002811f141a158c51a897f0ba61bdc4ca4069807a005400d800107ee01a46618005023e174c5818673157101a62af8a1680bf0054370909d003600042c58a1f18221b8484e8a1b0dc242748cc89e906720e7c2ca8f170bca17a42138309178900f600a8001003a3dc200ac001003600542c59199067204d41d983a5007a50040ad807d144101461ff84d480370054997801b00023aba00dd2a9003a271c000801b07ee017c3708e2714e6001437b84ff0256157c58780511321017e3708e27003a0fdc5cf8b89000a047c2b18a770dee13fc574812b00a1006e000805e802b000400a801b0c12017e9978ba0807b231c358822680370054000801b07fe4cbc74c401b8cc6000426a40158cc6000426a80010b16119c1ff80150c1237bc304866323320ce409a83b3074a206400d86490cce192c02f8339007a3ed43f787f10ee21e2403483af04223af404293de80d335044778d24807b159c9288a1f02b601f200dc66323320ce409a83b3074a00ec1088609060a006c0e792fb084e3c6c6a1821304320b6c88c401ba332017a00ac66323320ce409a83b3074a00546fc8663076600ec19c813523320e9418292c70c8e109c11e8032802b198c01d8339096e001404b8b5d0066005403482d719e1000600d83ff000200f41084057800a2caa01ec4cd0046035409591990dc6427401e80571836241c668405781aa04ac8cc86e300ae088c7a28d091485015e60c8907199900f606a812b0dc600f430480571f4e02e452440578c1246644f8403da33227cc06a812b23321b8c7d380b9193e335c2dc812b1f4e1d8c7a294f7019e16cc2b38fb51499000600d83ff00024cbc26682388003133401e8001025201ba01ec4cd000a1f2c34e803d138e18244e5403d81aa04ac8cc8bad17622dfc58a8143208a2dda00dc58b00360354a88909f0f961acca388cf702561b8c7139199000a164c02b80e1192a05ec08f8093010e001c01e89f1149202e49504087823e0c145218a1d13de3e9c3b280868127271c00389c880af006c8cc800501aa1f2c359869d00ae27c4524812b023e272452281431f4d015e00d91991f16427c00280d50f96) (ReplayFast.packedGroup 6 0x5fc2b3831b14761a9c36d87ed0eca02fc04140038016045c05280050012000c08f89d9003a02a4095808300261d8c0af8f45015a159c00c800700be28ea003cb930822325a001c0a501fe002400180070036002c00286d1022e042c01280a902564c246b8811f015e00f40af8159001e157c3888a17002e2702012c0ff02fe4c2200ec0ff022e042c0bf802d0ab600bc6388c5b020619b43358f208027045c009400f8abe284a004c015000f045c27e850300ba001c09c846c800f001400484fd022e140c003800b00ba05fc0958699014a3d8403080ff001e03649a18027038e057c008d3090025003e0528005082e000c004847300c613f427681170da2140c0158047029a09f409580ff00ba002c0bf81472612047c0a489d88013140c36884fd09da001408b802b082e001c08581350766057425280dd01f60c4a003c00b022e13f402e817f0d2a02947b0800300c2042c23780db00c60ecc301803b0019000e08b810b00061354007400380120134031810b00aa001c074804b0102511c0018bf2801f0024031800b014a3d8408b80610216036c11880c7019235c46fa8035001900260048007001e007403b81170216002c165802500d2004403792e10151009600e800b014a045c01f801e803b002c08b806102163ddc165801100f200a2008c1170016013c0378f3701223552007c11702161352004c00b022e042c03940078d9e002ca2c9259284a0042000c2110bce0074182864f00023e54125800f0ede1dc43b28787254a0eac0c4800880030074003801d0b720c14352833d0ede1bfc3b287d10fe2138418d85e10016041c27e84ff2086000400d812b0286020a00ec02501c20094323801d0c8a237c13e810f0ec640ac79f80d4804b00cc08783050ec63e6c3b68f950d4a193c326802500ca17ac11f803727be1e1c3f783ad07563ed416e81ab060a16640218fa70ec61be4288853b0169010e0c480b6806f0c143b786ff0ee21d943e887f10f0e4a947d381111f6a0eb41d5821503560b7405580b30f5a139427385990aed00ce01283050c8e191401b8f950ee200cc3c38be50756042c09b40378c9a193c35285eb00861de43b8803727bd010e352864f0c9a00942f58043015e3cfc024828d247101262b3830520762d440af87850fa21504270806680870c1418e807b27a64d2c75e876303560b7437c81150a22027201bc3050ef21dfc3bb8f9b0f7e1fc43c28fa702223ed41d68109075500ce3b787710eca1ddc3c3805a804b191c3228025003a05444cb4025947e4e5c4cd401b803613fc3488123004e0094018807f001602a409f84ff0d22048c0ae8033036a038c01380a50cf2018c006403389fe1a44091815d028e11c2017c02f269d00c600d80ce804b0fe40058027086a033c09f401b87f2002c013801b086a162c8868153027d006e1fc800b1fda13ec0958401004e010c233804700c603f4052800500d6009401b81970266006c0a9800d012e01fa00dc00b004e07242b381b902fe00c40248127028212d41008693041a09f4036803302922c5400d924716d101b60198bcc804b002c0568025037212b49ce80f301ee049c0a08b570d2611d2008c11b0021018e133801080c3044c008405184de0042023c26d0021010e01c83f928b20054341403980163df4013801500b100de00580ed012a054a01ac10d21cd00be2b5802e804f043408c811701da009c01a803709fd00d6002810d0232045c076814f004e1b443678195027204cc01a80df119e34aa01ac10d0232045c0768139004e00e4002814f014a00d40218f47290d010e021810d014a125406d4043821a046408b812502b9009e0088093021a046408b80ed004e04ec0214027821a046408b80ed0da2009a021c117001604fc9ce8041039204ac2ac811f010627640098763248214f47a28018808302a404280ac805b15649ad40278a0613fc99a818d01d500262dc802704260864077802d042e0c14354804100ca00241a084270ede191c3ce87d105c602643ad87610ebe174400387990f4a166429d85651fca01b2020c0ef004e06ac04687370b320742016c1ab060a1aa4250856f24da1fb43f787650fa21dc47d393df00c61cd41e240278b720c14354934b1f6a05147e88ad1248e084c10b82190fda09040d480ef0eca3e9c031875d0c120b8a008c0d70d2200440538023802a13f2010c1170b650046005802d02ae039401080111466182451b4011814a12dc011801101fe4c22011c0a5096e055c05080e5004e00fc008849d1df2199451b4021823a1b440ab80e5014a00440508a450046008401f80270cca3be2011c12128de008c742402182ae028401080a5143e04743678041011201c4178807c808302840ab8665148900c65e38060804f01048c44021813e0284010937701a63c0a010c0a50142008477f80271e0610cc5e38ef480430294050812d019a3bec2198bc71ddd00460ab80e502ba039409f815b0142004402c843301fa08c406d4011814203940ad811d027e4e740528cdd02ae01fc36786d1002219e401080570019008613082651e0900460ad80e5027e02840b480a502ae0554002802d00fe33749ce80d701da1d1c07e80c300421a440bd8011014613fa008c0111db500860108927086a0032008cea91df200446e0402d814a03fc08e86cf01ae)) (q (ReplayFast.packedGroup 4 0x11c0318f450f0a083482183ad1e8e052a006c00b260e0002004c00101fe006498440078002164c001800b02321a4408684ff00aa51c400c805900a2018ca2380c7019235c46cf86610019000607f80070002003c00480272146015400881050b52004c054850309fe093c00b801b0462005200dcf1d1e46150c73240178366505a00ac0bd0f4e1c8400a80b11e3238bc4958dfe802b350467a892b19cd004e01380550072004a007c00101fe005c0048021019e003c00a8012802f050c004c00b000e286a000c00b000e03fc00194590252287c00c8017028627646488b93192e316c000805302be156c05686091ae200244b140178006006c00b4007800e006600181190d22008a00bc13d09f9004ea888086801f000c0059495194e059a003c007001e004601380030b5e05ac06780db006200e2007c00701fe009c00590a3001e006c02a807d003e35c4118400f804e002c27e805d027e05fc02b807c80130174001812509fa05ac31c80090462007a004c1250d0a014404d40078422050c4ec80ff06364e640038009001e00440b0816302ca00b42b9805f1e463a4479087ed0eca03040418045025e435a008ce651cce51842b9850b0a1a1de47ce8ba6801f050c001815f002204ac09e84fe8013050c05680a902be04ac00840078016) (q (ReplayFast.packedGroup 1 0x102001c0010006157c07340038002001c004800b0b2605fc054800d003204ac02e8cc10196000c0948005011e0be408c809b0ec61d9413e86930d1e) (ReplayFast.packedGroup 0 0x14a002c0008593000604fc9ce85930ab2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30529 : (runProg 6 (evenMask 217) (s30529,get4 s30529 0) p30529).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h31 h46 h52 h64 h76 h84 h93 h102 h106 h108 h116 h117 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s30529 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3990 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),(R (R Z4844 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u106 Z1753 106),(R Z5605 u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2662 u116 116),(R Z7139 u31 31),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4251 u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1049 u53 53),(R (R Z4968 u93 93) u102 102),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1919 u102 102),(R Z5745 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2928,(R Z7440 u108 108),Z2928,Z2928⟩⟩,⟨⟨(R u71 Z367 71),(R Z4530 u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1232,Z5295,Z1232,Z1232⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6768,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3341,(R Z7749 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4745 u12 12) u76 76),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5443 u102 102),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2434,Z6918,Z2434,Z2434⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4021 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z894 84),(R (R Z4873 u12 12) u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1796,Z5645,Z1796,Z1796⟩,⟨(R u117 Z2746 117),Z7240,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z294,Z4335,Z294,Z294⟩,⟨Z1107,Z4995,Z1107,Z1107⟩,⟨(R u7 Z1997 7),(R Z5816 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3021 57),Z7505,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4596,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5337 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2236 u108 108),Z6823,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3422,(R Z7788 u31 31),Z3422,Z3422⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4784 u12 12) u76 76),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5489,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u46 Z2465 46),(R Z6942 u108 108),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4059,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z935,(R (R Z4892 u12 12) u76 76),Z935,Z935⟩,⟨Z1823,(R Z5686 u127 127),Z1823,Z1823⟩,⟨(R u126 Z2813 126),Z7296,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4395 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),Z5029,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2052,Z5844,Z2052,Z2052⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7601 u31 31) u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z493,Z4640,Z493,Z493⟩,⟨(R Z1365 u28 28),(R Z5370 u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2308,(R Z6853 u31 31),Z2308,Z2308⟩,Z3503⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4802 u12 12) u76 76) u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1641,(R Z5523 u93 93),Z1641,Z1641⟩,⟨(R u121 Z2542 121),(R (R Z6992 u28 28) u31 31),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4104,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z999 84),Z4944,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1845,(R Z5723 u102 102),Z1845,Z1845⟩,⟨(R Z2876 u127 127),(R Z7364 u31 31),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4471 u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1203 u20 20),(R Z5055 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2083,Z6720,Z2083,Z2083⟩,⟨(R u126 Z3301 126),(R Z7697 u31 31),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z609,Z4681,Z609,Z609⟩,⟨Z1388,Z5406,Z1388,Z1388⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6887,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3551⟩,⟨⟨Z804,(R (R (R Z4824 u12 12) u76 76) u93 93),Z804,Z804⟩,⟨(R u1 Z1672 1),(R Z5570 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,(R Z7033 u108 108),Z2613,Z2613⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z3996 u12 12) u76 76) u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4850 u12 12) u76 76) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,Z5625,Z1765,Z1765⟩,⟨(R u52 Z2667 52),(R Z7167 u108 108),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4266,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1070 u93 93),(R Z4976 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1937,(R (R Z5752 u102 102) u127 127),Z1937,Z1937⟩,⟨(R u57 Z2946 57),(R Z7450 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z386,(R Z4535 u102 102),Z386,Z386⟩,⟨(R u57 Z1248 57),(R Z5302 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2194,Z6786,Z2194,Z2194⟩,⟨Z3355,(R (R Z7763 u28 28) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u46 Z665 46),(R (R (R Z4750 u12 12) u76 76) u127 127),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5457 u102 102),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2449,(R Z6922 u28 28),Z2449,Z2449⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4027 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z901 84),(R (R Z4877 u12 12) u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1805,(R Z5658 u102 102),Z1805,Z1805⟩,⟨(R u117 Z2758 117),(R (R Z7253 u28 28) u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R Z298 u102 102),Z4347,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1123,(R Z5001 u127 127),Z1123,Z1123⟩,⟨(R u71 Z2013 71),Z5821,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3031 57),(R (R Z7522 u28 28) u31 31),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z436,Z4611,Z436,Z436⟩,⟨Z1326,Z5346,Z1326,Z1326⟩,⟨(R Z2240 u108 108),Z6832,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3428,(R Z7808 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4788 u12 12) u76 76) u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1606,Z5496,Z1606,Z1606⟩,⟨Z2489,Z6959,Z2489,Z2489⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4071,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z942 u20 20),(R (R (R Z4897 u12 12) u76 76) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1827,Z5693,Z1827,Z1827⟩,⟨Z2833,Z7302,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z322 71),(R Z4411 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R Z5035 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2062,Z5854,Z2062,Z2062⟩,⟨(R (R Z3120 u108 108) u122 122),Z7636,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4647 u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1370,Z5390,Z1370,Z1370⟩,⟨Z2334,(R Z6859 u108 108),Z2334,Z2334⟩,Z3519⟩,⟨⟨Z758,(R (R Z4808 u12 12) u76 76),Z758,Z758⟩,⟨Z1646,(R (R Z5535 u93 93) u102 102),Z1646,Z1646⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7003 u31 31),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4119 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1007 84),Z4949,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5727 u102 102),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2888,(R Z7388 u108 108),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z339 7),Z4496,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1210,Z5215,Z1210,Z1210⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6741,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u126 Z3305 126),(R Z7714 u108 108),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z626,(R Z4691 u127 127),Z626,Z626⟩,⟨Z1392,(R Z5411 u127 127),Z1392,Z1392⟩,⟨Z2402,(R Z6891 u28 28),Z2402,Z2402⟩,Z3568⟩,⟨⟨Z808,(R (R Z4829 u12 12) u76 76),Z808,Z808⟩,⟨(R u65 Z1695 65),(R (R Z5576 u93 93) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2623 52),(R Z7059 u31 31),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4002 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z869,(R (R (R Z4854 u12 12) u76 76) u102 102),Z869,Z869⟩,⟨Z1787,Z5632,Z1787,Z1787⟩,⟨(R u52 Z2672 52),(R Z7192 u28 28),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4291,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,Z4983,Z1082,Z1082⟩,⟨(R u7 Z1984 7),Z5796,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),(R Z7458 u31 31),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4548 u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1270 121),Z5319,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2202,(R Z6797 u31 31),Z2202,Z2202⟩,⟨Z3375,(R Z7771 u31 31),Z3375,Z3375⟩⟩,⟨⟨Z683,(R (R (R Z4773 u12 12) u76 76) u102 102),Z683,Z683⟩,⟨(R u126 Z1544 126),(R (R Z5463 u102 102) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2453 u127 127),Z6927,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4039 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z905 84),(R (R (R Z4882 u12 12) u76 76) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1815,Z5673,Z1815,Z1815⟩,⟨(R (R u117 Z2767 117) u125 125),(R (R Z7261 u31 31) u108 108),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4371 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1127,(R Z5006 u102 102),Z1127,Z1127⟩,⟨(R u71 Z2021 71),(R Z5827 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3047 121),(R Z7533 u31 31),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z472,(R Z4620 u127 127),Z472,Z472⟩,⟨(R Z1337 u122 122),Z5355,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2250,(R Z6841 u28 28),Z2250,Z2250⟩,⟨Z3469,Z7824,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4793 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5502 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z6972 u28 28),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4087,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z947 84),(R Z4926 u102 102),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1831,Z5699,Z1831,Z1831⟩,⟨(R Z2848 u53 53),(R Z7333 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z327 71),Z4435,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),Z5040,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2075,(R Z5861 u127 127),Z2075,Z2075⟩,⟨(R u126 Z3203 126),(R Z7653 u31 31),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z535,Z4663,Z535,Z535⟩,⟨Z1375,Z5395,Z1375,Z1375⟩,⟨(R (R Z2344 u110 110) u125 125),Z6868,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3527⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4814 u12 12) u76 76) u93 93),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1653,(R (R Z5540 u93 93) u102 102),Z1653,Z1653⟩,⟨(R u52 Z2576 52),Z7009,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3835⟩⟩,⟨⟨⟨Z141,Z4203,Z141,Z141⟩,⟨(R u84 Z1017 84),Z4954,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5735 u102 102),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2912,Z7399,Z2912,Z2912⟩⟩,⟨⟨(R u7 Z343 7),Z4508,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1220 84),Z5244,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2121 121),Z6753,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3319,(R (R Z7734 u28 28) u31 31),Z3319,Z3319⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4735 u12 12) u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u84 Z1425 84),(R Z5423 u93 93),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2411,Z6895,Z2411,Z2411⟩,Z3575⟩,⟨⟨(R u1 Z814 1),(R (R Z4833 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R (R Z5585 u93 93) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2652,Z7070,Z2652,Z2652⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4008 u12 12) u76 76) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z884,(R (R Z4868 u12 12) u76 76),Z884,Z884⟩,⟨Z1791,Z5638,Z1791,Z1791⟩,⟨(R u52 Z2680 52),(R Z7206 u31 31),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨Z268,(R Z4311 u127 127),Z268,Z268⟩,⟨(R (R Z1101 u30 30) u54 54),Z4989,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z5802,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),(R Z7483 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4591,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1282 u93 93),(R Z5328 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2232,(R Z6802 u108 108),Z2232,Z2232⟩,⟨Z3386,(R Z7779 u31 31),Z3386,Z3386⟩⟩,⟨⟨Z692,(R (R Z4779 u12 12) u76 76),Z692,Z692⟩,⟨Z1584,Z5485,Z1584,Z1584⟩,⟨(R u46 Z2458 46),Z6934,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3663⟩⟩,⟨⟨⟨Z35,(R (R Z4044 u12 12) u76 76),Z35,Z35⟩,⟨Z910,(R (R Z4887 u12 12) u76 76),Z910,Z910⟩,⟨Z1819,Z5678,Z1819,Z1819⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7284,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4386 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),(R (R Z5011 u102 102) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2041,Z5838,Z2041,Z2041⟩,⟨(R u121 Z3060 121),(R (R Z7588 u28 28) u31 31),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u106 Z484 106),Z4628,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1341,(R Z5365 u102 102),Z1341,Z1341⟩,⟨Z2295,(R Z6848 u31 31),Z2295,Z2295⟩,⟨Z3489,(R Z7845 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4798 u12 12) u76 76) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1637,(R Z5513 u93 93),Z1637,Z1637⟩,⟨(R u57 Z2509 57),(R Z6978 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4095,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z958,Z4937,Z958,Z958⟩,⟨(R u52 Z1835 52),(R Z5707 u127 127),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u117 Z2855 117),Z7340,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u71 Z331 71),Z4459,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1184,Z5045,Z1184,Z1184⟩,⟨(R Z2079 u102 102),(R Z5868 u127 127),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z7669 u108 108),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R Z543 u76 76),Z4668,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1381,Z5400,Z1381,Z1381⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6880 u108 108),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3545⟩,⟨⟨Z794,(R (R (R Z4819 u12 12) u76 76) u93 93),Z794,Z794⟩,⟨Z1657,(R (R Z5565 u93 93) u127 127),Z1657,Z1657⟩,⟨(R (R Z2607 u116 116) u122 122),Z7021,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3858⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4227,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4960,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1897 u53 53),(R Z5740 u102 102),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2924,Z7433,Z2924,Z2924⟩⟩,⟨⟨(R u71 Z363 71),(R Z4523 u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1225 84),Z5286,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2128 121),Z6758,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3323,(R (R Z7740 u28 28) u31 31),Z3323,Z3323⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4740 u12 12) u76 76) u102 102),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1433,(R Z5428 u93 93),Z1433,Z1433⟩,⟨Z2428,Z6900,Z2428,Z2428⟩,Z3593⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4838 u12 12) u76 76) u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u106 Z1740 106),(R Z5600 u102 102),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2658,(R Z7078 u108 108),Z2658,Z2658⟩,(R (R Z3983 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3991 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R (R Z4846 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1754,(R Z5606 u102 102),Z1754,Z1754⟩,⟨(R Z2663 u116 116),(R Z7142 u31 31),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R Z189 u76 76),Z4255,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u117 Z1053 117),(R Z4971 u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1925,(R (R Z5746 u102 102) u127 127),Z1925,Z1925⟩,⟨(R Z2929 u116 116),Z7443,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4531 u102 102),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1235,(R Z5297 u127 127),Z1235,Z1235⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z6774,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3351,(R (R Z7750 u28 28) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z657,(R (R Z4746 u12 12) u76 76),Z657,Z657⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5445,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2438,Z6919,Z2438,Z2438⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4022 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z895,(R (R Z4874 u12 12) u76 76),Z895,Z895⟩,⟨Z1797,(R Z5654 u102 102),Z1797,Z1797⟩,⟨(R u117 Z2748 117),Z7242,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z295 u102 102),Z4339,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1108,Z4996,Z1108,Z1108⟩,⟨(R u71 Z2007 71),Z5817,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3022 57),(R Z7513 u31 31),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4599,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1317,(R Z5338 u93 93),Z1317,Z1317⟩,⟨(R Z2237 u108 108),(R Z6825 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3424,(R (R Z7791 u31 31) u108 108),Z3424,Z3424⟩⟩,⟨⟨(R Z704 u110 110),(R (R (R Z4785 u12 12) u76 76) u93 93),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5491,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u46 Z2467 46),Z6945,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4060,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z938 u20 20),(R (R (R Z4893 u12 12) u76 76) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u52 Z1824 52),Z5687,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u126 Z2816 126),(R Z7297 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4396 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),Z5031,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2053,(R Z5846 u127 127),Z2053,Z2053⟩,⟨Z3104,(R Z7604 u31 31),Z3104,Z3104⟩⟩,⟨⟨Z512,Z4642,Z512,Z512⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5371 u102 102),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2310,(R Z6855 u31 31),Z2310,Z2310⟩,Z3505⟩,⟨⟨(R u71 Z749 71),(R (R Z4805 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1642,(R Z5530 u93 93),Z1642,Z1642⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6997 u28 28) u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3821⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4111,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1001 84),Z4945,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1848,(R (R Z5724 u102 102) u127 127),Z1848,Z1848⟩,⟨Z2878,(R Z7365 u31 31),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z336 7),Z4486,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1205 u20 20),(R Z5056 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2095 57),(R Z6727 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3302 126),(R Z7700 u31 31),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z615,Z4682,Z615,Z615⟩,⟨Z1389,(R Z5407 u127 127),Z1389,Z1389⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6888,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3563⟩,⟨⟨(R Z805 u76 76),(R (R (R (R Z4825 u12 12) u76 76) u93 93) u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1689 65),(R Z5572 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u52 Z2617 52),Z7054,(R u52 Z2617 52),(R u52 Z2617 52)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3998 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R (R (R Z4851 u12 12) u76 76) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1770,Z5626,Z1770,Z1770⟩,⟨(R u52 Z2668 52),(R Z7179 u31 31),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4272 u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R Z4977 u93 93),Z1076,Z1076⟩,⟨(R Z1947 u54 54),Z5790,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u57 Z2947 57),(R Z7455 u31 31),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z387,(R Z4543 u102 102),Z387,Z387⟩,⟨(R u57 Z1250 57),Z5305,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2195,(R Z6789 u108 108),Z2195,Z2195⟩,⟨Z3357,(R (R Z7765 u28 28) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z679,(R (R Z4768 u12 12) u76 76),Z679,Z679⟩,⟨(R u126 Z1539 126),(R Z5458 u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2450 u127 127),(R Z6923 u31 31),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4028 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z902 84),(R (R Z4878 u12 12) u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1808,(R Z5661 u102 102),Z1808,Z1808⟩,⟨(R u117 Z2761 117),(R Z7254 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z302 7),Z4359,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1124,(R Z5003 u102 102),Z1124,Z1124⟩,⟨(R u71 Z2016 71),(R Z5822 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3033 57),(R (R Z7527 u28 28) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z440,Z4614,Z440,Z440⟩,⟨Z1328,Z5347,Z1328,Z1328⟩,⟨Z2241,(R Z6835 u108 108),Z2241,Z2241⟩,⟨Z3430,(R Z7812 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4790 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z5498 u127 127),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2490,Z6964,Z2490,Z2490⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4075,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,(R (R Z4901 u12 12) u76 76),Z943,Z943⟩,⟨(R u52 Z1828 52),Z5695,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2834,(R Z7303 u108 108),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4419 u93 93) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),Z5036,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2064,Z5855,Z2064,Z2064⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R Z7648 u28 28) u108 108),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4648 u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1372,Z5391,Z1372,Z1372⟩,⟨Z2336,Z6864,Z2336,Z2336⟩,Z3521⟩,⟨⟨Z772,(R (R Z4810 u12 12) u76 76),Z772,Z772⟩,⟨Z1649,(R (R Z5536 u93 93) u102 102),Z1649,Z1649⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7004 u31 31),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4191,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1008 84),Z4950,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1866 u108 108),(R Z5730 u102 102),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u52 Z2897 52),Z7389,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u7 Z340 7),Z4502,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1213 84),Z5219,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6744 u108 108),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u126 Z3306 126),Z7718,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z629,Z4698,Z629,Z629⟩,⟨Z1393,Z5415,Z1393,Z1393⟩,⟨Z2404,(R Z6892 u31 31),Z2404,Z2404⟩,Z3570⟩,⟨⟨(R Z809 u76 76),(R (R Z4830 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1698 65),(R Z5578 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2626,Z7061,Z2626,Z2626⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4003 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z873,(R (R (R Z4856 u12 12) u76 76) u102 102),Z873,Z873⟩,⟨Z1788,Z5633,Z1788,Z1788⟩,⟨(R u52 Z2674 52),(R Z7193 u31 31),(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4294,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,Z4984,Z1088,Z1088⟩,⟨(R u7 Z1986 7),Z5799,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),(R Z7470 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4550 u102 102) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),Z5321,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2207,Z6798,Z2207,Z2207⟩,⟨Z3382,(R (R Z7772 u31 31) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z686,(R (R Z4776 u12 12) u76 76),Z686,Z686⟩,⟨(R u126 Z1545 126),Z5474,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2454,(R Z6928 u108 108),Z2454,Z2454⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4041 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z906 84),(R (R Z4883 u12 12) u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1816,Z5674,Z1816,Z1816⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7262 u31 31),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4374 u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1128,(R Z5007 u102 102),Z1128,Z1128⟩,⟨(R u71 Z2022 71),Z5830,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3048 121),(R Z7534 u31 31),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u106 Z473 106),Z4621,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1338 u122 122),Z5357,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2259,(R Z6843 u28 28),Z2259,Z2259⟩,⟨Z3470,(R Z7827 u108 108),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4794 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1633,Z5506,Z1633,Z1633⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z6973 u31 31),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4088,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z948 84),Z4929,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u52 Z1832 52),Z5700,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2850,(R Z7334 u31 31),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z328 71),Z4439,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R Z5041 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2076,(R Z5862 u127 127),Z2076,Z2076⟩,⟨(R u126 Z3208 126),(R Z7655 u31 31),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z538,Z4664,Z538,Z538⟩,⟨Z1376,(R Z5396 u127 127),Z1376,Z1376⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6874 u108 108),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3528⟩,⟨⟨(R Z783 u12 12),(R (R (R (R Z4815 u12 12) u76 76) u93 93) u102 102),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1654,(R Z5552 u93 93),Z1654,Z1654⟩,⟨(R (R Z2585 u54 54) u58 58),Z7016,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3837⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4211 u102 102),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4955 u102 102),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5736 u102 102),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2913,Z7400,Z2913,Z2913⟩⟩,⟨⟨(R u7 Z344 7),(R Z4510 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1221 84),Z5249,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2123 121),(R Z6754 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3320,(R (R Z7736 u28 28) u31 31),Z3320,Z3320⟩⟩,⟨⟨Z647,(R (R Z4736 u12 12) u76 76),Z647,Z647⟩,⟨Z1427,(R Z5424 u93 93),Z1427,Z1427⟩,⟨Z2413,Z6896,Z2413,Z2413⟩,Z3579⟩,⟨⟨(R u1 Z817 1),(R (R Z4835 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),(R (R Z5586 u93 93) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2655,(R Z7073 u31 31),Z2655,Z2655⟩,(R (R Z3895 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4014 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z887 u20 20),(R (R Z4869 u12 12) u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1792,Z5640,Z1792,Z1792⟩,⟨(R u52 Z2683 52),Z7224,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨Z269,(R Z4315 u93 93),Z269,Z269⟩,⟨Z1103,(R Z4991 u102 102),Z1103,Z1103⟩,⟨(R u7 Z1993 7),Z5804,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7485 u108 108),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),Z4592,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,(R Z5332 u93 93),Z1288,Z1288⟩,⟨Z2233,Z6811,Z2233,Z2233⟩,⟨Z3388,(R Z7781 u31 31),Z3388,Z3388⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4781 u12 12) u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1585,Z5486,Z1585,Z1585⟩,⟨Z2459,(R Z6937 u31 31),Z2459,Z2459⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4046 u12 12) u76 76) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z915,(R (R (R Z4888 u12 12) u76 76) u127 127),Z915,Z915⟩,⟨Z1820,(R Z5679 u127 127),Z1820,Z1820⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7287 u108 108),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4387 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),Z5023,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2042,Z5840,Z2042,Z2042⟩,⟨(R Z3069 u127 127),(R (R Z7593 u28 28) u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u106 Z485 106),Z4631,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5366 u102 102),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u46 Z2296 46),(R Z6849 u31 31),(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3498⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4799 u12 12) u76 76) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1638,(R Z5514 u93 93),Z1638,Z1638⟩,⟨(R u121 Z2535 121),(R Z6983 u31 31),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4099,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z969,Z4939,Z969,Z969⟩,⟨Z1836,(R Z5718 u102 102),Z1836,Z1836⟩,⟨Z2858,Z7350,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z332 71),(R Z4466 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1191,(R Z5046 u127 127),Z1191,Z1191⟩,⟨(R Z2080 u102 102),(R Z5872 u127 127),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R Z7688 u28 28) u31 31),(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4670 u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1384,Z5401,Z1384,Z1384⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6884,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3546⟩,⟨⟨Z798,(R (R (R Z4820 u12 12) u76 76) u93 93),Z798,Z798⟩,⟨Z1658,(R Z5566 u93 93),Z1658,Z1658⟩,⟨(R (R Z2608 u116 116) u122 122),Z7026,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3859⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4234,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4963,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u117 Z1909 117),(R Z5741 u102 102),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2925 u116 116),Z7436,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4524 u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1226 84),Z5287,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u106 Z2171 106),Z6759,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3326,(R Z7741 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z652,(R (R Z4742 u12 12) u76 76),Z652,Z652⟩,⟨(R u84 Z1435 84),Z5436,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2429,Z6903,Z2429,Z2429⟩,Z3594⟩,⟨⟨(R u65 Z840 65),(R (R Z4840 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1741,(R Z5601 u102 102),Z1741,Z1741⟩,⟨Z2659,(R (R Z7133 u28 28) u108 108),Z2659,Z2659⟩,(R (R Z3984 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3994 u12 12) u76 76) u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R (R Z4847 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1758 106),(R (R Z5607 u102 102) u127 127),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2664 u116 116),(R Z7154 u108 108),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z194,(R Z4259 u93 93),Z194,Z194⟩,⟨(R u117 Z1056 117),(R Z4972 u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1928,(R Z5750 u102 102),Z1928,Z1928⟩,⟨(R Z2930 u116 116),(R (R Z7444 u28 28) u31 31),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4532 u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1239 57),Z5300,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,(R Z6783 u28 28),Z2189,Z2189⟩,⟨Z3352,(R Z7751 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4748 u12 12) u76 76),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5447,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2440,Z6920,Z2440,Z2440⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4023 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z897,(R (R (R Z4875 u12 12) u76 76) u127 127),Z897,Z897⟩,⟨Z1799,(R Z5655 u102 102),Z1799,Z1799⟩,⟨(R u117 Z2755 117),(R (R Z7248 u28 28) u31 31),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R Z296 u102 102),Z4341,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1113,Z4997,Z1113,Z1113⟩,⟨(R u71 Z2010 71),Z5818,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3029 57),Z7515,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4602,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1320,(R Z5341 u102 102),Z1320,Z1320⟩,⟨(R Z2238 u108 108),(R Z6830 u31 31),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3425,Z7798,Z3425,Z3425⟩⟩,⟨⟨Z705,(R (R Z4786 u12 12) u76 76),Z705,Z705⟩,⟨(R Z1604 u127 127),Z5492,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2472,(R Z6950 u31 31),Z2472,Z2472⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4067 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z940 u20 20),(R (R Z4895 u12 12) u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1825,Z5691,Z1825,Z1825⟩,⟨Z2825,(R Z7298 u31 31),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z320 71),(R Z4399 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),Z5033,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2055,(R Z5851 u127 127),Z2055,Z2055⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z7614 u108 108),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R Z514 u12 12),Z4644,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1368,Z5384,Z1368,Z1368⟩,⟨(R Z2321 u61 61),Z6856,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3506⟩,⟨⟨(R u71 Z751 71),(R (R Z4806 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1643,(R (R Z5533 u93 93) u102 102),Z1643,Z1643⟩,⟨(R u121 Z2547 121),(R Z6998 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4115,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1002 84),Z4946,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1851,(R Z5725 u102 102),Z1851,Z1851⟩,⟨(R u52 Z2884 52),(R (R Z7366 u31 31) u108 108),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u7 Z337 7),Z4490,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1207 u20 20),Z5200,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2097 57),Z6731,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3303 126),(R (R Z7701 u31 31) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z618,Z4683,Z618,Z618⟩,⟨Z1390,Z5409,Z1390,Z1390⟩,⟨(R u46 (R Z2370 u42 42) 46),Z6889,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,Z3564⟩,⟨⟨(R Z806 u76 76),(R (R Z4826 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1692 65),(R Z5574 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2619 52),Z7056,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3999 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z859,(R (R (R Z4852 u12 12) u76 76) u102 102),Z859,Z859⟩,⟨Z1771,Z5627,Z1771,Z1771⟩,⟨(R u52 Z2669 52),Z7188,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4278,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R (R Z4978 u93 93) u127 127),Z1077,Z1077⟩,⟨Z1977,Z5793,Z1977,Z1977⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7456 u31 31),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4546 u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1251 57),(R Z5311 u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2196,Z6794,Z2196,Z2196⟩,⟨Z3359,(R Z7767 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z680,(R (R Z4769 u12 12) u76 76),Z680,Z680⟩,⟨(R u126 Z1541 126),(R Z5459 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2451 u127 127),Z6925,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4030 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z903 84),(R (R Z4880 u12 12) u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1813,(R (R Z5662 u102 102) u127 127),Z1813,Z1813⟩,⟨(R u117 Z2764 117),(R Z7256 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z304 7),Z4363,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1125,(R Z5004 u102 102),Z1125,Z1125⟩,⟨(R u71 Z2018 71),Z5823,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3034 57),(R Z7528 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4618 u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1331,(R Z5352 u102 102),Z1331,Z1331⟩,⟨Z2247,(R (R Z6839 u28 28) u31 31),Z2247,Z2247⟩,⟨Z3443,(R Z7819 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4791 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5500,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2500,Z6965,Z2500,Z2500⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4079 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z944 84),(R (R (R Z4902 u12 12) u76 76) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1829,Z5696,Z1829,Z1829⟩,⟨Z2842,Z7308,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z325 71),(R Z4427 u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),Z5037,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2073,(R Z5856 u127 127),Z2073,Z2073⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R Z7649 u28 28),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z519,Z4649,Z519,Z519⟩,⟨Z1373,Z5392,Z1373,Z1373⟩,⟨Z2339,(R Z6865 u108 108),Z2339,Z2339⟩,Z3524⟩,⟨⟨Z774,(R (R Z4811 u12 12) u76 76),Z774,Z774⟩,⟨Z1650,(R (R Z5537 u93 93) u102 102),Z1650,Z1650⟩,⟨Z2560,(R (R Z7005 u31 31) u108 108),Z2560,Z2560⟩,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4195,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1010 84),(R Z4951 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1867 u116 116),(R Z5732 u102 102),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7392 u108 108),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4504,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1215 84),(R Z5229 u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6750,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3315 u127 127),(R Z7723 u108 108),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z632,(R Z4727 u127 127),Z632,Z632⟩,⟨Z1421,(R Z5416 u127 127),Z1421,Z1421⟩,⟨Z2407,Z6893,Z2407,Z2407⟩,Z3572⟩,⟨⟨(R Z810 u76 76),(R (R Z4831 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1700 65),(R Z5579 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,Z7063,Z2632,Z2632⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4004 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z881,(R (R (R Z4857 u12 12) u76 76) u102 102),Z881,Z881⟩,⟨Z1789,Z5636,Z1789,Z1789⟩,⟨(R u52 Z2677 52),Z7199,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4295,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4985,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),Z5800,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),(R Z7479 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4551 u102 102) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1276 121),Z5322,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2226,Z6800,Z2226,Z2226⟩,⟨Z3384,(R Z7777 u31 31),Z3384,Z3384⟩⟩,⟨⟨Z689,(R (R Z4777 u12 12) u76 76),Z689,Z689⟩,⟨(R u126 Z1546 126),Z5475,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u46 Z2455 46),Z6929,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4042 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z907,(R (R Z4884 u12 12) u76 76),Z907,Z907⟩,⟨Z1817,Z5675,Z1817,Z1817⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7274 u108 108),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4375 u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1129,(R Z5009 u102 102),Z1129,Z1129⟩,⟨(R u71 Z2023 71),(R Z5836 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3058 121),(R (R Z7535 u31 31) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4623,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1339 u122 122),Z5358,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R Z2264 u12 12) u42 42),(R (R Z6844 u28 28) u108 108),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3471,(R Z7829 u108 108),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4796 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1634,(R Z5507 u127 127),Z1634,Z1634⟩,⟨(R Z2504 u110 110),Z6975,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4091,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z950 84),Z4931,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1833,(R Z5701 u127 127),Z1833,Z1833⟩,⟨(R u117 Z2852 117),Z7338,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u71 Z329 71),Z4443,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),Z5042,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2077 u102 102),Z5866,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R (R Z7656 u31 31) u108 108),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R Z540 u76 76),Z4666,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1377,Z5397,Z1377,Z1377⟩,⟨(R (R Z2346 u110 110) u125 125),Z6875,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3530⟩,⟨⟨Z787,(R (R (R Z4817 u12 12) u76 76) u93 93),Z787,Z787⟩,⟨Z1655,(R Z5559 u93 93),Z1655,Z1655⟩,⟨Z2596,(R Z7018 u108 108),Z2596,Z2596⟩,Z3841⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4218,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4958,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1871,(R (R Z5737 u102 102) u127 127),Z1871,Z1871⟩,⟨Z2914,(R Z7425 u31 31),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z361 71),(R Z4518 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1222,Z5256,Z1222,Z1222⟩,⟨(R u121 Z2125 121),(R Z6755 u31 31),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3321,(R (R (R Z7737 u28 28) u31 31) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R Z649 u93 93),(R (R (R Z4737 u12 12) u76 76) u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u84 Z1429 84),(R Z5425 u93 93),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2418,(R Z6897 u108 108),Z2418,Z2418⟩,Z3589⟩,⟨⟨(R u1 Z823 1),(R (R Z4836 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1706,Z5589,Z1706,Z1706⟩,⟨Z2656,Z7075,Z2656,Z2656⟩,(R (R Z3974 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4017 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z891 84),(R (R Z4870 u12 12) u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1793,Z5641,Z1793,Z1793⟩,⟨(R u52 (R Z2689 u20 20) 52),Z7230,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨Z287,Z4319,Z287,Z287⟩,⟨Z1104,Z4993,Z1104,Z1104⟩,⟨(R u7 Z1995 7),(R Z5806 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3018,Z7501,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z422 65),Z4594,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5334 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2234,(R Z6814 u108 108),Z2234,Z2234⟩,⟨Z3390,(R (R Z7783 u31 31) u108 108),Z3390,Z3390⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4782 u12 12) u76 76),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1600 u93 93),(R Z5487 u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2461,Z6939,Z2461,Z2461⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4047 u12 12) u76 76) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,(R (R Z4889 u12 12) u76 76),Z917,Z917⟩,⟨(R u52 Z1821 52),Z5680,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7293,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4392 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),Z5026,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2044,Z5841,Z2044,Z2044⟩,⟨Z3071,(R Z7594 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u106 Z486 106),Z4637,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5367 u102 102),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u46 Z2299 46),(R Z6851 u31 31),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3500⟩,⟨⟨(R u71 Z745 71),(R (R Z4800 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1639,(R Z5515 u93 93),Z1639,Z1639⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6985,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3799⟩⟩,⟨⟨⟨Z87,Z4100,Z87,Z87⟩,⟨(R u84 Z997 84),Z4940,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u52 Z1837 52),(R Z5719 u102 102),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u117 Z2863 117),(R (R Z7353 u28 28) u31 31),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4467 u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1196,Z5048,Z1196,Z1196⟩,⟨Z2081,Z6713,Z2081,Z2081⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R Z7693 u28 28) u108 108),(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z545,(R Z4671 u127 127),Z545,Z545⟩,⟨Z1385,Z5403,Z1385,Z1385⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6885,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3547⟩,⟨⟨Z799,(R (R (R Z4821 u12 12) u76 76) u93 93),Z799,Z799⟩,⟨(R u1 Z1663 1),(R Z5567 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2611 u122 122),Z7030,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3860⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4247,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1023,Z4964,Z1023,Z1023⟩,⟨(R u117 Z1911 117),(R (R Z5742 u102 102) u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2926 u116 116),Z7438,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4527 u102 102),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1227 84),Z5289,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z6760 u108 108),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3333,(R Z7743 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z653,(R (R Z4743 u12 12) u76 76),Z653,Z653⟩,⟨(R u84 Z1438 84),Z5437,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2431,(R Z6908 u31 31),Z2431,Z2431⟩,Z3595⟩,⟨⟨(R u65 Z843 65),(R (R Z4842 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1746 106),(R Z5602 u102 102),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2660 u116 116),(R Z7134 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R Z3986 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z3995 u12 12) u76 76) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R (R (R Z4848 u12 12) u76 76) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1761 u102 102),Z5619,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2665,Z7158,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4263,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1062 117),(R Z4973 u93 93),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1931,(R (R Z5751 u102 102) u127 127),Z1931,Z1931⟩,⟨(R u57 Z2941 57),(R (R Z7449 u28 28) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4534 u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1242 57),Z5301,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2193,Z6785,Z2193,Z2193⟩,⟨Z3353,(R (R Z7759 u28 28) u108 108),Z3353,Z3353⟩⟩,⟨⟨Z663,(R (R Z4749 u12 12) u76 76),Z663,Z663⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5456 u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2448 u127 127),Z6921,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4026 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z899,(R (R Z4876 u12 12) u76 76),Z899,Z899⟩,⟨Z1802,(R Z5656 u102 102),Z1802,Z1802⟩,⟨(R u117 Z2757 117),(R Z7250 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R Z297 u102 102),Z4343,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1114,Z5000,Z1114,Z1114⟩,⟨(R u71 Z2012 71),Z5820,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3030 57),Z7517,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4610,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1322,Z5345,Z1322,Z1322⟩,⟨(R Z2239 u108 108),Z6831,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3427,(R Z7799 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4787 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5493 u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2488,Z6952,Z2488,Z2488⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4068 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z941 u20 20),(R (R Z4896 u12 12) u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u52 Z1826 52),(R Z5692 u127 127),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2830,Z7300,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z321 71),(R Z4403 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),Z5034,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2061,(R Z5852 u127 127),Z2061,Z2061⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7634 u31 31),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4646 u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1369,Z5387,Z1369,Z1369⟩,⟨Z2332,Z6858,Z2332,Z2332⟩,Z3517⟩,⟨⟨Z754,(R (R Z4807 u12 12) u76 76),Z754,Z754⟩,⟨Z1644,(R (R Z5534 u93 93) u102 102),Z1644,Z1644⟩,⟨(R u121 Z2548 121),(R Z7002 u31 31),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4116,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1004 84),Z4947,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1857,(R Z5726 u102 102),Z1857,Z1857⟩,⟨(R u52 Z2885 52),(R Z7367 u31 31),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u7 Z338 7),Z4492,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1209 84),Z5202,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2100 57),(R Z6739 u31 31),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3304 126),Z7707,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z621,Z4687,Z621,Z621⟩,⟨Z1391,Z5410,Z1391,Z1391⟩,⟨Z2401,Z6890,Z2401,Z2401⟩,Z3566⟩,⟨⟨(R Z807 u76 76),(R (R (R Z4827 u12 12) u76 76) u102 102),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1694 65),(R Z5575 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2620 52),Z7057,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4001 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,(R (R (R Z4853 u12 12) u76 76) u102 102),Z864,Z864⟩,⟨Z1773,Z5629,Z1773,Z1773⟩,⟨(R u52 Z2671 52),Z7191,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4284,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,(R Z4980 u102 102),Z1079,Z1079⟩,⟨(R u7 Z1981 7),Z5794,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),(R (R Z7457 u31 31) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4547 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1265 121),(R Z5316 u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2198,Z6795,Z2198,Z2198⟩,⟨Z3373,(R Z7769 u31 31),Z3373,Z3373⟩⟩,⟨⟨Z681,(R (R Z4772 u12 12) u76 76),Z681,Z681⟩,⟨(R u126 Z1542 126),(R Z5461 u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2452 u127 127),Z6926,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4038 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z904 84),(R (R Z4881 u12 12) u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1814,Z5672,Z1814,Z1814⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7258 u31 31),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4367 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1126,(R Z5005 u102 102),Z1126,Z1126⟩,⟨(R u71 Z2019 71),Z5825,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3046 121),(R Z7531 u31 31),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z4619 u127 127),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R Z1336 u122 122),Z5354,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2248,(R Z6840 u28 28),Z2248,Z2248⟩,⟨Z3445,(R Z7823 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4792 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5501,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6970,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4080 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z945 84),(R (R (R Z4903 u12 12) u76 76) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u52 Z1830 52),(R Z5697 u127 127),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2843,Z7309,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z326 71),Z4434,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),Z5039,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2074,Z5860,Z2074,Z2074⟩,⟨(R u126 Z3201 126),(R Z7652 u31 31),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z531,Z4651,Z531,Z531⟩,⟨Z1374,Z5394,Z1374,Z1374⟩,⟨(R (R Z2342 u110 110) u125 125),Z6866,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3525⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4813 u12 12) u76 76) u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1652,(R (R Z5539 u93 93) u102 102),Z1652,Z1652⟩,⟨(R u52 Z2564 52),(R Z7006 u31 31),(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4199 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1013 84),(R Z4952 u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5733 u102 102),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2908,Z7396,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z342 7),Z4506,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1219 84),(R Z5232 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6752,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3318,(R (R Z7733 u28 28) u31 31),Z3318,Z3318⟩⟩,⟨⟨Z638,(R (R Z4734 u12 12) u76 76),Z638,Z638⟩,⟨(R u84 Z1422 84),(R (R Z5420 u93 93) u102 102),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2409,Z6894,Z2409,Z2409⟩,Z3574⟩,⟨⟨Z811,(R (R Z4832 u12 12) u76 76),Z811,Z811⟩,⟨(R u65 Z1701 65),(R Z5584 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,(R Z7064 u108 108),Z2651,Z2651⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4006 u12 12) u76 76) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z882,(R (R (R (R Z4858 u12 12) u76 76) u102 102) u127 127),Z882,Z882⟩,⟨Z1790,(R Z5637 u127 127),Z1790,Z1790⟩,⟨(R u52 Z2678 52),Z7203,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨Z267,Z4307,Z267,Z267⟩,⟨(R (R Z1100 u30 30) u54 54),Z4988,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R Z5801 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),Z7482,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4590,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),Z5324,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2230,Z6801,Z2230,Z2230⟩,⟨Z3385,(R (R Z7778 u31 31) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z690,(R (R Z4778 u12 12) u76 76),Z690,Z690⟩,⟨(R Z1547 u93 93),Z5482,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u46 Z2456 46),Z6931,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4043 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z909,(R (R Z4886 u12 12) u76 76),Z909,Z909⟩,⟨Z1818,Z5677,Z1818,Z1818⟩,⟨(R (R u117 Z2771 117) u125 125),Z7275,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4379 u93 93) u102 102),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1132 7),(R Z5010 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,(R Z5837 u127 127),Z2030,Z2030⟩,⟨(R u121 Z3059 121),(R Z7548 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z483,Z4624,Z483,Z483⟩,⟨(R Z1340 u122 122),Z5361,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R Z2265 u12 12) u42 42),(R Z6845 u28 28),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3472,(R Z7843 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4797 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1635,(R (R Z5510 u93 93) u102 102),Z1635,Z1635⟩,⟨(R (R Z2506 u108 108) u110 110),Z6976,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4092,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z952 84),Z4935,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u52 Z1834 52),Z5705,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u117 Z2854 117),(R Z7339 u108 108),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u71 Z330 71),Z4447,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,Z5044,Z1182,Z1182⟩,⟨(R Z2078 u102 102),(R Z5867 u127 127),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7657 u31 31),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z541 u76 76),Z4667,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1378,Z5398,Z1378,Z1378⟩,⟨(R Z2347 u125 125),(R Z6878 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3531⟩,⟨⟨Z788,(R (R (R Z4818 u12 12) u76 76) u93 93),Z788,Z788⟩,⟨Z1656,(R Z5560 u93 93),Z1656,Z1656⟩,⟨Z2605,Z7019,Z2605,Z2605⟩,Z3854⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4220,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4959,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1894 u53 53),(R Z5738 u102 102),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2920,Z7426,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z362 71),(R Z4519 u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1223,(R Z5260 u102 102),Z1223,Z1223⟩,⟨(R u121 Z2126 121),Z6757,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3322,(R (R Z7738 u28 28) u31 31),Z3322,Z3322⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4739 u12 12) u76 76),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u84 Z1431 84),(R Z5426 u93 93),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2423,Z6898,Z2423,Z2423⟩,Z3591⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4837 u12 12) u76 76) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1712,Z5596,Z1712,Z1712⟩,⟨Z2657,Z7077,Z2657,Z2657⟩,(R (R Z3976 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4020 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z892 84),(R (R Z4871 u12 12) u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1794,(R Z5642 u127 127),Z1794,Z1794⟩,⟨(R u52 (R Z2691 u20 20) 52),Z7232,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩⟩,⟨⟨Z290,Z4322,Z290,Z290⟩,⟨Z1105,Z4994,Z1105,Z1105⟩,⟨(R u7 Z1996 7),(R Z5815 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3019 57),(R Z7503 u31 31),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4595,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5335 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2235,(R Z6820 u31 31),Z2235,Z2235⟩,⟨Z3413,(R (R Z7787 u31 31) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R Z702 u110 110),(R (R (R Z4783 u12 12) u76 76) u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5488,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2463,Z6941,Z2463,Z2463⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4055,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z932,(R (R Z4891 u12 12) u76 76),Z932,Z932⟩,⟨Z1822,Z5685,Z1822,Z1822⟩,⟨(R u126 Z2809 126),Z7295,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4393 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),Z5027,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2047,(R Z5842 u127 127),Z2047,Z2047⟩,⟨(R u52 Z3079 52),(R Z7598 u31 31),(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R Z487 u76 76),Z4639,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5368 u102 102),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u46 Z2302 46),(R (R Z6852 u31 31) u108 108),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3501⟩,⟨⟨(R u71 Z746 71),(R (R Z4801 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1640,(R Z5518 u93 93),Z1640,Z1640⟩,⟨(R u121 Z2541 121),Z6987,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3800⟩⟩,⟨⟨⟨Z88,Z4103,Z88,Z88⟩,⟨(R u84 Z998 84),(R Z4941 u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u52 Z1838 52),(R Z5722 u102 102),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u117 Z2864 117),(R Z7359 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z334,(R Z4470 u102 102),Z334,Z334⟩,⟨Z1197,Z5054,Z1197,Z1197⟩,⟨(R Z2082 u102 102),Z6717,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R (R Z3237 u31 31) u61 61),(R Z7694 u28 28),(R (R Z3237 u31 31) u61 61),(R (R Z3237 u31 31) u61 61)⟩⟩,⟨⟨Z599,(R Z4672 u127 127),Z599,Z599⟩,⟨Z1386,Z5405,Z1386,Z1386⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6886,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3550⟩,⟨⟨Z800,(R (R (R Z4823 u12 12) u76 76) u93 93),Z800,Z800⟩,⟨(R u1 Z1666 1),(R Z5569 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7031 u108 108),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3861⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4248,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1046 u53 53),(R Z4965 u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1914 117),(R Z5744 u102 102),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2927 u116 116),Z7439,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4528 u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1228,Z5290,Z1228,Z1228⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z6761,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3339,(R (R Z7744 u28 28) u108 108),Z3339,Z3339⟩⟩,⟨⟨Z654,(R (R Z4744 u12 12) u76 76),Z654,Z654⟩,⟨(R Z1443 u76 76),Z5438,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2432,Z6910,Z2432,Z2432⟩,Z3596⟩,⟨⟨(R u65 Z845 65),(R (R Z4843 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1752 106),(R Z5603 u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2661 u116 116),(R Z7138 u31 31),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z3988 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30529 ok30529)
