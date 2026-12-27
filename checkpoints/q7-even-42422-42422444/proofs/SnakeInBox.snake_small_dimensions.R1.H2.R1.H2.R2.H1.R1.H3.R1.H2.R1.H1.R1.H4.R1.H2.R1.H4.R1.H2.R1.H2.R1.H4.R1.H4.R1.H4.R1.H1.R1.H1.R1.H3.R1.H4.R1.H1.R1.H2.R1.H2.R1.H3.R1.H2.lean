import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s34257 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539297) (lf 7010528451209908797478) (lf 90117)) (node (lf 8338730055520019054755) (lf 126450682888216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 1053962166686400570) (lf 14161633475) (lf 14161633475)) (node (lf 1621361844068073572) (lf 7010483398720960593928) (lf 1621361844068073572) (lf 1621361844068073572))) (node (node (lf 1155211) (lf 136348502523928) (lf 972888582535184458) (lf 1155211)) (node (lf 8633859947400709554314) (lf 1080949679992668188) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989319) (lf 1053965465221333064) (lf 6375989319) (lf 6375989319)) (node (lf 679987) (lf 8191327221019652587528) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 1116992772475125814) (lf 14161240211) (lf 14161240211)) (node (lf 16174686381) (lf 8412724198492798189612) (lf 16174686381) (lf 16174686381)) (node (lf 66526426882073) (lf 8855464099248444571744) (lf 66526426882073) (lf 66526426882073)) (node (lf 17249018081) (lf 6272586620770541846548) (lf 17249018081) (lf 17249018081))) (node (node (lf 103914386186381) (lf 1053962168901124186) (lf 103914386186381) (lf 103914386186381)) (node (lf 1414164371814563866) (lf 981884780365168694) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101321433) (lf 1103512761730449446) (lf 15101321433) (lf 15101321433)) (node (lf 3195179) (lf 828755800259641370) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204359) (lf 3342703) (lf 7453367402570055188518) (lf 1204359)) (node (lf 15369281669) (lf 1053962166686400536) (lf 15369281669) (lf 15369281669)) (node (lf 56630687899719) (lf 1035933474257174592) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071986469458493610) (lf 6272640657369000624136) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 139275) (lf 1035913685262712860) (lf 139275) (lf 139275)) (node (lf 103915460059301) (lf 8412724189696705167388) (lf 103915460059301) (lf 103915460059301)) (node (lf 1974497) (lf 1035945568885194836) (lf 1974497) (lf 1974497)) (node (lf 2023543) (lf 5903651734897633214476) (lf 2023543) (lf 2023543))) (node (node (lf 810733704834072708) (lf 1035933476740448320) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 819754100241744018) (lf 9150404814656219037748) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 16644776150) (lf 9150666050922397696102) (lf 16644776150) (lf 16644776150)) (node (lf 3383707) (lf 7453205263087864905748) (lf 3383707) (lf 3383707))) (node (node (lf 4228112411) (lf 1080990363466727526) (lf 4228112411) (lf 4228112411)) (node (lf 11732417495893667069982) (lf 1116992771199664182) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15504023779) (lf 1103500669115629636) (lf 15504023779) (lf 15504023779)) (node (lf 3522869) (lf 8781559990880253329434) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 972878685991010346) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 8043555121041219354652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 9150566950839874437184) (lf 48933166964805) (lf 48933166964805)) (node (lf 13503521126143666995246) (lf 7969759126551875895304) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1302663) (lf 1116987274916986924) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 819749695013699628) (lf 3288719403) (lf 3288719403)) (node (lf 981902380672499858) (lf 1080989262411497556) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577650871) (lf 7010501415318493364236) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143619751945) (lf 136348502523976) (lf 18143619751945) (lf 18143619751945)) (node (lf 3691405351) (lf 1080962874132201524) (lf 3691405351) (lf 3691405351)) (node (lf 745501) (lf 1103478675124649996) (lf 745501) (lf 745501)) (node (lf 3293455) (lf 909828289731313684) (lf 3293455) (lf 3293455))) (node (node (lf 53328528744465) (lf 94563637493784) (lf 53328528744465) (lf 53328528744465)) (node (lf 106115691421857) (lf 8412724203990356328502) (lf 106115691421857) (lf 106115691421857)) (node (lf 1099008066820260036) (lf 7305541231908302716936) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3440961) (lf 8191237162221244547104) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1122439) (lf 9328721944) (lf 7305793455477668479024) (lf 1122439)) (node (lf 101166882259080) (lf 8855256896282189807644) (lf 101166882259080) (lf 101166882259080)) (node (lf 14698504387) (lf 131948912214088) (lf 14698504387) (lf 14698504387)) (node (lf 16040911055) (lf 1071957875511640072) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456909) (lf 1080962875676033076) (lf 11879456909) (lf 11879456909)) (node (lf 16040452267) (lf 1035922479140896812) (lf 16040452267) (lf 16040452267)) (node (lf 9076798002144061571270) (lf 9150621006130030886998) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248936159) (lf 7305703363693911605260) (lf 17248936159) (lf 17248936159))) (node (node (lf 981871590655615114) (lf 136348770959444) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1107989974220161190) (lf 8486511179185817124916) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101321431) (lf 1103472079396962336) (lf 15101321431) (lf 15101321431)) (node (lf 3277083) (lf 828750302701420570) (lf 3277083) (lf 3277083))) (node (node (lf 8265006124671624773776) (lf 1008906378532012056) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9445602264933595545760) (lf 117653516124218) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1108016365720846534) (lf 7969660047360073564168) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3260747) (lf 7453250307880231714852) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 155659) (lf 3178857) (lf 828759099599880230) (lf 155659)) (node (lf 10773348923200854310916) (lf 119852807913496) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11953868501719538221060) (lf 1035951066443415610) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1925227) (lf 7969714090555602108424) (lf 1925227) (lf 1925227))) (node (node (lf 1155085) (lf 810733704162213916) (lf 7453367415764194721854) (lf 1155085)) (node (lf 1417261) (lf 1008892084881096732) (lf 1417261) (lf 1417261)) (node (lf 1695943) (lf 1053967664244621384) (lf 1695943) (lf 1695943)) (node (lf 2007251) (lf 6051198665889813790732) (lf 2007251) (lf 2007251))) (node (node (lf 46731190542357) (lf 123154631229498) (lf 46731190542357) (lf 46731190542357)) (node (lf 16174817457) (lf 8486529189186280128556) (lf 16174817457) (lf 16174817457)) (node (lf 66526426865737) (lf 9150621011627589025888) (lf 66526426865737) (lf 66526426865737)) (node (lf 17248821441) (lf 7231817312605183361044) (lf 17248821441) (lf 17248821441))) (node (node (lf 103914386137229) (lf 1035951068658057312) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559197) (lf 864791189650931766) (lf 12953559197) (lf 12953559197)) (node (lf 141302345490593) (lf 1103490771766001706) (lf 141302345490593) (lf 141302345490593)) (node (lf 3375405) (lf 7010555466210603302938) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335435) (lf 3359091) (lf 7969903258232626429990) (lf 1335435)) (node (lf 1368103) (lf 1035951066443415576) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 963875879145603136) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906726117) (lf 7231871349203642138632) (lf 15906726117) (lf 15906726117))) (node (node (lf 253963) (lf 1116978478823964700) (lf 253963) (lf 253963)) (node (lf 97318390243469) (lf 9150593952646429409308) (lf 97318390243469) (lf 97318390243469)) (node (lf 131956429406352) (lf 1026940568519524436) (lf 131956429406352) (lf 131956429406352)) (node (lf 7986798679) (lf 828747003226963980) (lf 7986798679) (lf 7986798679))) (node (node (lf 5838921753) (lf 117656804573256) (lf 5838921753) (lf 5838921753)) (node (lf 1387137825643986964) (lf 864790089333997620) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6107521051) (lf 1103469878763061256) (lf 6107521051) (lf 6107521051)) (node (lf 3260681) (lf 7453223277486374420500) (lf 3260681) (lf 3260681))) (node (node (lf 6375858207) (lf 1117019160754192486) (lf 6375858207) (lf 6375858207)) (node (lf 12953575583) (lf 1035927976699134006) (lf 12953575583) (lf 12953575583)) (node (lf 15772475619) (lf 1103512763877933126) (lf 15772475619) (lf 15772475619)) (node (lf 3391803) (lf 7305676353091263610912) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 126452897726475) (lf 7453367404769078444074) (lf 4630814725)) (node (lf 12416589991) (lf 810733700471226396) (lf 12416589991) (lf 12416589991)) (node (lf 48933166964745) (lf 8855446067257749012544) (lf 48933166964745) (lf 48933166964745)) (node (lf 13503516619794991923246) (lf 7010555456314998652936) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695903) (lf 98965106786356) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 9150404810258172526636) (lf 3154468903) (lf 3154468903)) (node (lf 12544182333624451366932) (lf 1117019159478976596) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 141303956054201) (lf 828753600296828940) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10330573015638421438472) (lf 119855827861588) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 105015777091763) (lf 1035926877187506228) (lf 105015777091763) (lf 105015777091763)) (node (lf 1826911) (lf 1103500665357533196) (lf 1826911) (lf 1826911)) (node (lf 3227925) (lf 7305793440084505690132) (lf 3227925) (lf 3227925))) (node (node (lf 87046200935750735069642768) (lf 1116987273641295896) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115691323553) (lf 9150593966940080570422) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099008066820014244) (lf 8781280757807751200776) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3195205) (lf 7969903254934091546656) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13745036271621) (lf 119855827861528) (lf 7969903263730184568880) (lf 13745036271621)) (node (lf 58826892337187) (lf 981870486714007580) (lf 58826892337187) (lf 58826892337187)) (node (lf 1663173) (lf 1026938369496236104) (lf 1663173) (lf 1663173)) (node (lf 7584210993) (lf 7305793433487435923464) (lf 7584210993) (lf 7584210993))) (node (node (lf 1187977) (lf 100064886734902) (lf 1187977) (lf 1187977)) (node (lf 1450033) (lf 1008900880974118956) (lf 1450033) (lf 1450033)) (node (lf 1108007568621101254) (lf 8634085152666482901082) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 16577716415) (lf 909828289194442764) (lf 16577716415) (lf 16577716415))) (node (node (lf 18143888236565) (lf 1035945571099918422) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526455) (lf 8486529193584326639668) (lf 12953526455) (lf 12953526455)) (node (lf 122610245099727) (lf 1103473179177041956) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211553) (lf 7969714100451206758426) (lf 3211553) (lf 3211553))) (node (node (lf 2617548835) (lf 123151745237016) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 126450682888250) (lf 1597507) (lf 1597507)) (node (lf 1108016365720617126) (lf 6125012661583527231496) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539285) (lf 7453277329477995986980) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548899) (lf 3391851) (lf 891813892429758502) (lf 548899)) (node (lf 15369281699) (lf 131948912214040) (lf 15369281699) (lf 15369281699)) (node (lf 15369543875) (lf 1080989262411497530) (lf 15369543875) (lf 15369543875)) (node (lf 1630363545428901930) (lf 6493992579054663139336) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 9887652997286160605194) (lf 85771235688476) (lf 7453376426261984362564) (lf 9887652997286160605194)) (node (lf 26941055082509) (lf 1080949679992766492) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 1080990361923141704) (lf 14966972619) (lf 14966972619)) (node (lf 2023603) (lf 828743704692031500) (lf 2023603) (lf 2023603))) (node (node (lf 83417800140907063963435012) (lf 126453166161978) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3691421747) (lf 9150620983040286703660) (lf 3691421747) (lf 3691421747)) (node (lf 53332287234073) (lf 8634112179761805312100) (lf 53332287234073) (lf 53332287234073)) (node (lf 3219847) (lf 6051252713483388846100) (lf 3219847) (lf 3219847))) (node (node (lf 846763051944411276) (lf 1117015862219309152) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 864795044384964764) (lf 100061195862070) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 17248821409) (lf 1103500667773452336) (lf 17248821409) (lf 17248821409)) (node (lf 3178801) (lf 7305766421785276301338) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597603) (lf 3539315) (lf 7010555475006696325162) (lf 1597603)) (node (lf 1324114369164140578) (lf 1053967664244621336) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 12027736550504854519879) (lf 1035933474257272896) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1974509) (lf 8191102041038283653128) (lf 1974509) (lf 1974509))) (node (node (lf 1187979) (lf 864785695783780396) (lf 1187979) (lf 1187979)) (node (lf 130303739076749) (lf 9150611967044938924060) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704933443) (lf 1117012562409111636) (lf 5704933443) (lf 5704933443)) (node (lf 16712130791) (lf 7969687071156861091852) (lf 16712130791) (lf 16712130791))) (node (node (lf 1252047979033116696) (lf 123154362794056) (lf 1252047979033116696) (lf 1252047979033116696)) (node (lf 103916265447573) (lf 8855301945472603127860) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610245001371) (lf 1103489669972656136) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 6494019607249497178132) (lf 3195149) (lf 3195149))) (node (node (lf 12819095707) (lf 85766739034136) (lf 12819095707) (lf 12819095707)) (node (lf 1581121) (lf 8855401025763917086774) (lf 1581121) (lf 1581121)) (node (lf 15772442787) (lf 5903588682303826657288) (lf 15772442787) (lf 15772442787)) (node (lf 3162431) (lf 891813892027105312) (lf 3162431) (lf 3162431)))) (node (node (node (lf 13221568645) (lf 98965106622488) (lf 7969903260431649685546) (lf 13221568645)) (node (lf 11879620745) (lf 8486313007608072929308) (lf 11879620745) (lf 11879620745)) (node (lf 4899512329) (lf 8855473088855513284672) (lf 4899512329) (lf 4899512329)) (node (lf 132507192090799) (lf 7969786148149640167432) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1140957193) (lf 963869285364187188) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 864785691287486508) (lf 7449468967) (lf 7449468967)) (node (lf 5973401671) (lf 8412697199984778100822) (lf 5973401671) (lf 5973401671)) (node (lf 1153058410180837560) (lf 6494019602851450667020) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 85231410240267290920763402) (lf 125353386082388) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135802102669479) (lf 8043744285419708792884) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909938767) (lf 134702523645972) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227927) (lf 7969885233938512265236) (lf 3227927) (lf 3227927))) (node (node (lf 123708011454623) (lf 1026919677798285336) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557171361) (lf 8855473083357955145782) (lf 106115557171361) (lf 106115557171361)) (node (lf 6912794663) (lf 6124985639985762959368) (lf 6912794663) (lf 6912794663)) (node (lf 3211591) (lf 828753601907441700) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1188989885655097348) (lf 125353386082328) (lf 972881985465417790) (lf 1188989885655097348)) (node (lf 90067113590792198824411146) (lf 8265006121918684200988) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1941701) (lf 1117010363385823304) (lf 1941701) (lf 1941701)) (node (lf 17248952559) (lf 8781532959386884407304) (lf 17248952559) (lf 17248952559))) (node (node (lf 1204243) (lf 100064886947894) (lf 1204243) (lf 1204243)) (node (lf 11216124835161333678096) (lf 1116987273641623596) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48934106603593) (lf 8855464095949909688410) (lf 48934106603593) (lf 48934106603593)) (node (lf 140753998954686) (lf 7453376395475658784780) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 1946378261) (lf 1117010364392734806) (lf 1946378261) (lf 1946378261)) (node (lf 136902151184565) (lf 8855473082258443518004) (lf 136902151184565) (lf 136902151184565)) (node (lf 14967070879) (lf 1103489671851704356) (lf 14967070879) (lf 14967070879)) (node (lf 3227941) (lf 7305649328194964455450) (lf 3227941) (lf 3227941))) (node (node (lf 11476967587) (lf 1008911876090232856) (lf 11476967587) (lf 11476967587)) (node (lf 6644392003) (lf 123151745450042) (lf 6644392003) (lf 6644392003)) (node (lf 6913040457) (lf 7010456377123196321800) (lf 6913040457) (lf 6913040457)) (node (lf 3539291) (lf 7453367401470543560740) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204357) (lf 3162479) (lf 1071957877524906022) (lf 1204357)) (node (lf 11611185285) (lf 1080981565829988376) (lf 11611185285) (lf 11611185285)) (node (lf 47833655337027) (lf 963875879145504832) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407411765419) (lf 7453223270889304653832) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11611021453) (lf 981870490002604060) (lf 7969903275824812474438) (lf 11611021453)) (node (lf 1351106279510409228) (lf 8412697168098940895260) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040845519) (lf 1117024657037197384) (lf 16040845519) (lf 16040845519)) (node (lf 1108019663920054450) (lf 7453151215494289850380) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 810733704834072708) (lf 105562176553024) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12148170915) (lf 8043600170231632674868) (lf 12148170915) (lf 12148170915)) (node (lf 136904298930391) (lf 9150639028225121796196) (lf 136904298930391) (lf 136904298930391)) (node (lf 3293443) (lf 828750302298767380) (lf 3293443) (lf 3293443))) (node (node (lf 270367) (lf 1117018060974129252) (lf 270367) (lf 270367)) (node (lf 34638576148527) (lf 1026920777310076982) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181475939) (lf 134704671424600) (lf 7181475939) (lf 7181475939)) (node (lf 3375413) (lf 7453376403172240179226) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409359877) (lf 3424633) (lf 8191147095726255112234) (lf 1409359877)) (node (lf 15503515811) (lf 1080992560946429976) (lf 15503515811) (lf 15503515811)) (node (lf 1035941177349128326) (lf 8043744292016778559552) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941677) (lf 7010528434717234380808) (lf 1941677) (lf 1941677))) (node (node (lf 1695889) (lf 1008900883859898412) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488486540) (lf 810742495758942252) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430134467) (lf 1080987063388209236) (lf 14430134467) (lf 14430134467)) (node (lf 2023639) (lf 7305631306099873546252) (lf 2023639) (lf 2023639))) (node (node (lf 5972893717) (lf 126452897726536) (lf 5972893717) (lf 5972893717)) (node (lf 9002839869819446395028) (lf 1008905279020531764) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 120410617757850) (lf 1103512759717183496) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162383) (lf 7305703368091958116372) (lf 3162383) (lf 3162383))) (node (node (lf 18143888220177) (lf 1035913683047514136) (lf 18143888220177) (lf 18143888220177)) (node (lf 1441187619047604256) (lf 8486484158687564480566) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1603336999258325028) (lf 6493884492663606050824) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3309887) (lf 7305766425083811184672) (lf 3309887) (lf 3309887)))) (node (node (node (lf 11074183301) (lf 9328607256) (lf 909828291610361904) (lf 11074183301)) (node (lf 101166882275492) (lf 819740899725983772) (lf 101166882275492) (lf 101166882275492)) (node (lf 12175328513094792527882) (lf 123151745450056) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194287) (lf 891813890416492552) (lf 16175194287) (lf 16175194287))) (node (node (lf 3288473609) (lf 1026919680415924276) (lf 3288473609) (lf 3288473609)) (node (lf 12819243183) (lf 963864884029227052) (lf 12819243183) (lf 12819243183)) (node (lf 119311441748167) (lf 9150593984532266614870) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007277) (lf 7453250294686092181516) (lf 2007277) (lf 2007277))) (node (node (lf 120407060603027) (lf 128652189450324) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653869361651925158) (lf 8634058110177997701172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025195727) (lf 134702523695130) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424537) (lf 8781559987581718446100) (lf 3424537) (lf 3424537))) (node (node (lf 123708011454609) (lf 1116991671687872536) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197695649) (lf 105557948629050) (lf 141300197695649) (lf 141300197695649)) (node (lf 127008828350631) (lf 7010429355525432049672) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342663) (lf 6494019616045590200356) (lf 3342663) (lf 3342663)))) (node (node (node (lf 106507) (lf 128651921014808) (lf 909835988728627270) (lf 106507)) (node (lf 129204361732267) (lf 981870486714122268) (lf 129204361732267) (lf 129204361732267)) (node (lf 1695823) (lf 1080983764853276744) (lf 1695823) (lf 1695823)) (node (lf 1153054011731837104) (lf 8781541966586139164680) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10403094675) (lf 1008906381418037302) (lf 10403094675) (lf 10403094675)) (node (lf 16174686383) (lf 8486484153190006341676) (lf 16174686383) (lf 16174686383)) (node (lf 66526963769431) (lf 9150639022727563657306) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105585) (lf 8191264172823892541452) (lf 2105585) (lf 2105585))) (node (node (lf 88521223397517) (lf 1026940570868416602) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638576050203) (lf 9150666023434607001652) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 134702523793446) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 7010510430214329516058) (lf 3260711) (lf 3260711))) (node (node (lf 12013854883) (lf 117653516124184) (lf 12013854883) (lf 12013854883)) (node (lf 15235326147) (lf 136347495596090) (lf 15235326147) (lf 15235326147)) (node (lf 8121098341) (lf 7969687068957837836296) (lf 8121098341) (lf 8121098341)) (node (lf 3342687) (lf 7969903257133114802212) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 155653) (lf 3424613) (lf 7305676356389798494246) (lf 155653)) (node (lf 1351717) (lf 131948912115736) (lf 1351717) (lf 1351717)) (node (lf 15235375299) (lf 1080983764853276730) (lf 15235375299) (lf 15235375299)) (node (lf 1621357445350457416) (lf 7231844327605877866504) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 1269899) (lf 136348770959384) (lf 999910180299456586) (lf 1269899)) (node (lf 1053937981860438154) (lf 1116978477548503068) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 7449731143) (lf 1080987063388209224) (lf 7449731143) (lf 7449731143)) (node (lf 1666396739890462770) (lf 8781623031379431981064) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 945853788618653843) (lf 9060286522) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 106114751766673) (lf 8486511174787770613804) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287332425) (lf 9150612004428334268512) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249018049) (lf 6493947549655459119124) (lf 17249018049) (lf 17249018049))) (node (node (lf 88521223348365) (lf 1080983766396960858) (lf 88521223348365) (lf 88521223348365)) (node (lf 1414162721943142426) (lf 1008906378532044854) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025179297) (lf 1103478677137915946) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244331) (lf 7010528444612839030810) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335431) (lf 3408241) (lf 7453376409769309945894) (lf 1335431)) (node (lf 125906229502117) (lf 1080983764853276696) (lf 125906229502117) (lf 125906229502117)) (node (lf 47834057990211) (lf 1053947873035092032) (lf 47834057990211) (lf 47834057990211)) (node (lf 1062978719843958954) (lf 6494001586253917896712) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 253969) (lf 1035913685531148316) (lf 253969) (lf 253969)) (node (lf 95119232770189) (lf 8486511165991677591580) (lf 95119232770189) (lf 95119232770189)) (node (lf 1843345) (lf 1080981565829988436) (lf 1843345) (lf 1843345)) (node (lf 8121147495) (lf 6051225687487578062860) (lf 8121147495) (lf 8121147495))) (node (node (lf 98966516703364) (lf 1116998270033264704) (lf 98966516703364) (lf 98966516703364)) (node (lf 1482805) (lf 98961684119604) (lf 1482805) (lf 1482805)) (node (lf 136354476007638) (lf 9150666053121420951658) (lf 136354476007638) (lf 136354476007638)) (node (lf 3178761) (lf 7969714097152671875092) (lf 3178761) (lf 3178761))) (node (node (lf 6375596059) (lf 1080990363735162982) (lf 6375596059) (lf 6375596059)) (node (lf 11732412989545260630046) (lf 981884780365381686) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772459235) (lf 1103512763743715396) (lf 15772459235) (lf 15772459235)) (node (lf 3359031) (lf 7453223284083444187168) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 7305766430581369323562) (lf 4630618117)) (node (lf 11879637157) (lf 8264916049926136627228) (lf 11879637157) (lf 11879637157)) (node (lf 4899528773) (lf 8412724209487914467392) (lf 4899528773) (lf 4899528773)) (node (lf 110620845065368920025317422) (lf 8191120055436793167880) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1433735) (lf 819754097556504628) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 819749695819005996) (lf 3288719399) (lf 3288719399)) (node (lf 5704933397) (lf 1117018059967332436) (lf 5704933397) (lf 5704933397)) (node (lf 2039929) (lf 7453223273088327909388) (lf 2039929) (lf 2039929))) (node (node (lf 48930482233365) (lf 136348770959432) (lf 48930482233365) (lf 48930482233365)) (node (lf 4228309031) (lf 981883680853753908) (lf 4228309031) (lf 4228309031)) (node (lf 794709) (lf 134702523580428) (lf 794709) (lf 794709)) (node (lf 3326223) (lf 972878684514615316) (lf 3326223) (lf 3326223))) (node (node (lf 53330676293657) (lf 981879282806915096) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691389105) (lf 8486511180285328752694) (lf 106115691389105) (lf 106115691389105)) (node (lf 1099008066820260004) (lf 7453115184498247565320) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3473729) (lf 7453376406470775062560) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1368199) (lf 9060384792) (lf 7453367408067613327408) (lf 1368199)) (node (lf 1400875) (lf 9150404801462079504412) (lf 1400875) (lf 1400875)) (node (lf 15772246211) (lf 136347495596104) (lf 15772246211) (lf 15772246211)) (node (lf 16040911023) (lf 7305766411889671651336) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187981) (lf 1080962875944468532) (lf 1187981) (lf 1187981)) (node (lf 12819226791) (lf 1080958476085690412) (lf 12819226791) (lf 12819226791)) (node (lf 999917878962176198) (lf 9150666042126304673878) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 17248936127) (lf 7453277316283856453644) (lf 17248936127) (lf 17248936127))) (node (node (lf 981870491076804746) (lf 981902375571374166) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115288719541) (lf 8634085131775761973300) (lf 106115288719541) (lf 106115288719541)) (node (lf 123710025162911) (lf 134702523744288) (lf 123710025162911) (lf 123710025162911)) (node (lf 3293467) (lf 7231844337501482516506) (lf 3293467) (lf 3293467))) (node (node (lf 1008911880453079184) (lf 1116992771199516696) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 9445602264933595480224) (lf 119852807815226) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1108016365720846502) (lf 8191020976244990836744) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342667) (lf 7969759141945038684196) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 286731) (lf 3309929) (lf 7453277330577507614758) (lf 286731)) (node (lf 10773348927598900822020) (lf 123151745450008) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11953940559313576148996) (lf 1080987063388209210) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61030076604459) (lf 8191075019440519381000) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 80999653353768227677749252) (lf 819740903416971292) (lf 7453376422963449479230) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 1026906483659014172) (lf 26941055131685) (lf 26941055131685)) (node (lf 1827023) (lf 1080989262411497544) (lf 1827023) (lf 1827023)) (node (lf 2007219) (lf 6124985642184786214924) (lf 2007219) (lf 2007219))) (node (node (lf 46732801155093) (lf 125353386082362) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686353) (lf 8855464070661142249516) (lf 16174686353) (lf 16174686353)) (node (lf 48933972287513) (lf 8855491120846208843872) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162371) (lf 7305604288900155785236) (lf 3162371) (lf 3162371))) (node (node (lf 720662262378037388) (lf 1035951066443415563) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12685058221) (lf 8043645207327418089526) (lf 12685058221) (lf 12685058221)) (node (lf 17248821465) (lf 1103492970789290026) (lf 17248821465) (lf 17248821465)) (node (lf 3440941) (lf 7453277323980437848090) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597579) (lf 3391859) (lf 8191264187117543702566) (lf 1597579)) (node (lf 30239724199971) (lf 1053965465221333016) (lf 30239724199971) (lf 30239724199971)) (node (lf 12027664488512367419458) (lf 981890277923520576) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1941739) (lf 7305658325498614562824) (lf 1941739) (lf 1941739))) (node (node (lf 647199) (lf 810742500255236140) (lf 647199) (lf 647199)) (node (lf 103915728511117) (lf 8486529180390187106332) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728595) (lf 1035947767908483156) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 7231817308207136849932) (lf 7986798647) (lf 7986798647))) (node (node (lf 1252030385236410386) (lf 117657073008712) (lf 1252030385236410386) (lf 1252030385236410386)) (node (lf 169328347742228) (lf 864790090139303988) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232909840411) (lf 1103472077786349576) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293449) (lf 6272640663966070390804) (lf 3293449) (lf 3293449))) (node (node (lf 10805829787) (lf 1080992562758418538) (lf 10805829787) (lf 10805829787)) (node (lf 12819292335) (lf 1080963973643927606) (lf 12819292335) (lf 12819292335)) (node (lf 15504007363) (lf 1103503968053215306) (lf 15504007363) (lf 15504007363)) (node (lf 3440955) (lf 7453250305681208459296) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9463472261) (lf 85770966892568) (lf 7453376411968333201450) (lf 9463472261)) (node (lf 11879637129) (lf 8043591149838238384156) (lf 11879637129) (lf 11879637129)) (node (lf 4899528713) (lf 9150593972437638709312) (lf 4899528713) (lf 4899528713)) (node (lf 132507192090855) (lf 7231916385199915925512) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1695919) (lf 98965375221812) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 94562832302124) (lf 4228243499) (lf 4228243499)) (node (lf 1761367) (lf 1080992560946430036) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284696) (lf 7010510422517748121612) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1269787) (lf 119856096297044) (lf 1269787) (lf 1269787)) (node (lf 101717107957927) (lf 1053941275965423668) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332690034775) (lf 1103472078591655956) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326229) (lf 7453367392674450538516) (lf 3326229) (lf 3326229))) (node (node (lf 87046201075363972919787536) (lf 98960878764056) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 141300197744817) (lf 8486529194683838267446) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892455) (lf 5682263782215928414216) (lf 1892455) (lf 1892455)) (node (lf 3227973) (lf 8191264183819008819232) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1188963496839159812) (lf 119856096296984) (lf 8781560002974881234992) (lf 1188963496839159812)) (node (lf 58827831877675) (lf 1008892084880883740) (lf 58827831877675) (lf 58827831877675)) (node (lf 1941707) (lf 1035945568885194824) (lf 1941707) (lf 1941707)) (node (lf 202317723713584) (lf 7453367386077380771848) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 11879587985) (lf 864791193073483830) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446957) (lf 1026915279752036396) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108007568553951430) (lf 8855446081551400173658) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16040845503) (lf 7453340366678639755276) (lf 16040845503) (lf 16040845503))) (node (node (lf 18143888236557) (lf 1035945568885194763) (lf 18143888236557) (lf 18143888236557)) (node (lf 136902151184567) (lf 8855464075059188760628) (lf 136902151184567) (lf 136902151184567)) (node (lf 14967070935) (lf 1103475378200330276) (lf 14967070935) (lf 14967070935)) (node (lf 3244321) (lf 6272631660065350516762) (lf 3244321) (lf 3244321))) (node (node (lf 2885984291) (lf 136347495383064) (lf 2885984291) (lf 2885984291)) (node (lf 4765294659) (lf 131948912115770) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 6272586614173472079880) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490135) (lf 7969786163542802956324) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 9518817198302440800260) (lf 3441003) (lf 909828290939273254) (lf 9518817198302440800260)) (node (lf 125905692565667) (lf 136347495596056) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369543813) (lf 1080990361923141690) (lf 15369543813) (lf 15369543813)) (node (lf 1630361895557480490) (lf 828752500516749320) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 9887652997285959254020) (lf 85770967351324) (lf 7969885260326791331908) (lf 9887652997285959254020)) (node (lf 1351106279510458404) (lf 1116978477548601372) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040714443) (lf 1117019159478976584) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 7010429357724455305228) (lf 1859795) (lf 1859795))) (node (node (lf 83418980732527781374738436) (lf 131950455947322) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959857203) (lf 9150666019036560490540) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769369) (lf 8855473108646722584676) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227907) (lf 6125039689778361270292) (lf 3227907) (lf 3227907))) (node (node (lf 846764701413179532) (lf 1035953267681312868) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1564735) (lf 963870381587365942) (lf 1564735) (lf 1564735)) (node (lf 1153045214564909216) (lf 134703329247300) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3211569) (lf 7453340374375221149722) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 7305703380186586021930) (lf 7158066364012550996100)) (node (lf 1324114369164197927) (lf 1080989262411497496) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 12027736550504854511682) (lf 1053947873035190336) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175177901) (lf 8781397851398063046664) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187975) (lf 94567060275244) (lf 1187975) (lf 1187975)) (node (lf 6936768500368374268044) (lf 8855473069064303984668) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107619411) (lf 1026943867054456916) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 6272613637970259607564) (lf 16712130775) (lf 16712130775))) (node (node (lf 1252047979033116690) (lf 125353386082376) (lf 1252047979033116690) (lf 1252047979033116690)) (node (lf 101716973625493) (lf 98961684234292) (lf 101716973625493) (lf 101716973625493)) (node (lf 122060489244874) (lf 1103490769484300296) (lf 122060489244874) (lf 122060489244874)) (node (lf 3244301) (lf 7010528441314304147476) (lf 3244301) (lf 3244301))) (node (node (lf 14966579355) (lf 85767544340504) (lf 14966579355) (lf 14966579355)) (node (lf 35738356162593) (lf 9150548930943806783542) (lf 35738356162593) (lf 35738356162593)) (node (lf 8634112179769926238370) (lf 6051162634893771505672) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3211583) (lf 909828290536620064) (lf 3211583) (lf 3211583)))) (node (node (node (lf 10000375941) (lf 98965375057944) (lf 8191264189316566958122) (lf 10000375941)) (node (lf 12416491657) (lf 8855247889082935050268) (lf 12416491657) (lf 12416491657)) (node (lf 5973286921) (lf 9150620994035402981440) (lf 5973286921) (lf 5973286921)) (node (lf 16175194343) (lf 8191147077034557440008) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214731789) (lf 981883684142137396) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 864785692092792876) (lf 7449600047) (lf 7449600047)) (node (lf 6376054855) (lf 8486484176279750525014) (lf 6376054855) (lf 6376054855)) (node (lf 2105589) (lf 828755799320117260) (lf 2105589) (lf 2105589))) (node (node (lf 85232590831888008332066826) (lf 125353654517844) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015642841255) (lf 8634040095779488186420) (lf 105015642841255) (lf 105015642841255)) (node (lf 105784551419033653416149022) (lf 1103489670777962516) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277079) (lf 8191246162823429537812) (lf 3277079) (lf 3277079))) (node (node (lf 106113677893777) (lf 1035926877187244056) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115557105825) (lf 9150620988537844842550) (lf 106115557105825) (lf 106115557105825)) (node (lf 61029808136231) (lf 6272559592575707807752) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227975) (lf 7010510435711887654948) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1188989885655154697) (lf 125353654517784) (lf 891820490707484740) (lf 1188989885655154697)) (node (lf 90068884478223274941366282) (lf 8486367050803601473564) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1613965) (lf 1008926169741606984) (lf 1613965) (lf 1613965)) (node (lf 16175194289) (lf 7453376393276635529224) (lf 16175194289) (lf 16175194289))) (node (node (lf 172051) (lf 981884783385329718) (lf 172051) (lf 172051)) (node (lf 11879702701) (lf 8043744281021662281772) (lf 11879702701) (lf 11879702701)) (node (lf 66526426882133) (lf 9150612001129799385178) (lf 66526426882133) (lf 66526426882133)) (node (lf 140753462083774) (lf 7969885229540465754124) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 1946378253) (lf 1117010364661170262) (lf 1946378253) (lf 1946378253)) (node (lf 16711622837) (lf 9150620987438333214772) (lf 16711622837) (lf 16711622837)) (node (lf 14967038159) (lf 1103490771363348516) (lf 14967038159) (lf 14967038159)) (node (lf 3162407) (lf 7453223280784909303834) (lf 3162407) (lf 3162407))) (node (node (lf 12013838499) (lf 1053947873035026456) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 125351037141050) (lf 13356277955) (lf 13356277955)) (node (lf 8121098343) (lf 7231817306008113594376) (lf 8121098343) (lf 8121098343)) (node (lf 3211615) (lf 7453376408669798318116) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 1335429) (lf 3244399) (lf 7305766428382346068006) (lf 1335429)) (node (lf 15369347237) (lf 1117010363385823256) (lf 15369347237) (lf 15369347237)) (node (lf 56629748359235) (lf 981890277923422272) (lf 56629748359235) (lf 56629748359235)) (node (lf 129207851638955) (lf 7969732104954111623176) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10537246853) (lf 1008892087766876188) (lf 8191327255104513048646) (lf 10537246853)) (node (lf 97318390292645) (lf 8486484144393913319452) (lf 97318390292645) (lf 97318390292645)) (node (lf 1843407) (lf 981902372551442516) (lf 1843407) (lf 1843407)) (node (lf 2040053) (lf 7969660049559096819724) (lf 2040053) (lf 2040053))) (node (node (lf 85771907383428) (lf 105562444988480) (lf 85771907383428) (lf 85771907383428)) (node (lf 12148170899) (lf 8264961099116549947444) (lf 12148170899) (lf 12148170899)) (node (lf 136354476007638) (lf 9150666049822886068324) (lf 136354476007638) (lf 136354476007638)) (node (lf 3318163) (lf 7010483405318030360596) (lf 3318163) (lf 3318163))) (node (node (lf 4228128799) (lf 1117018061242564708) (lf 4228128799) (lf 4228128799)) (node (lf 34638576148511) (lf 1035927976699035702) (lf 34638576148511) (lf 34638576148511)) (node (lf 6778806339) (lf 1103492972131467326) (lf 6778806339) (lf 6778806339)) (node (lf 3391797) (lf 7969885237237047148570) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 8781442906086034505770) (lf 2483101701)) (node (lf 12282355879) (lf 1117021358502264856) (lf 12282355879) (lf 12282355879)) (node (lf 1035945575395639430) (lf 8265105220901695832128) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1957999) (lf 7231889363602151653384) (lf 1957999) (lf 1957999))) (node (node (lf 1302667) (lf 1035922481624170540) (lf 1302667) (lf 1302667)) (node (lf 8707709974640019669132) (lf 810742496564248620) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134419) (lf 1117015860944044116) (lf 14430134419) (lf 14430134419)) (node (lf 2023607) (lf 7453205258689818394636) (lf 2023607) (lf 2023607))) (node (node (lf 2214797321) (lf 126453166161992) (lf 2214797321) (lf 2214797321)) (node (lf 9002857884217955877012) (lf 1026919677798449204) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 999919527894007962) (lf 1103463281961631756) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211535) (lf 7453277320681902964756) (lf 3211535) (lf 3211535))) (node (node (lf 35736342732825) (lf 1080949679992307736) (lf 35736342732825) (lf 35736342732825)) (node (lf 175926222913568) (lf 8634058111277509328950) (lf 175926222913568) (lf 175926222913568)) (node (lf 130307497681093) (lf 828739306377019400) (lf 130307497681093) (lf 130307497681093)) (node (lf 3350935) (lf 7453340377673756033056) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 105562176487448) (lf 972878686393663536) (lf 13221666949)) (node (lf 96768164659336) (lf 8043600157037493141532) (lf 96768164659336) (lf 96768164659336)) (node (lf 99740291233317385788735498) (lf 125351037141064) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943847) (lf 909828288926007304) (lf 16040943847) (lf 16040943847))) (node (node (lf 3288604689) (lf 1035926879402246196) (lf 3288604689) (lf 3288604689)) (node (lf 16040468655) (lf 981879282807144492) (lf 16040468655) (lf 16040468655)) (node (lf 122610110881991) (lf 8855464093750886432854) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007229) (lf 7969759128750899150860) (lf 2007229) (lf 2007229))) (node (node (lf 120407194820755) (lf 131950455947348) (lf 120407194820755) (lf 120407194820755)) (node (lf 1107989974287311026) (lf 8855419039062914973748) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 15101321435) (lf 1103489671180615706) (lf 15101321435) (lf 15101321435)) (node (lf 3162395) (lf 6051252716781923729434) (lf 3162395) (lf 3162395))) (node (node (lf 864779649745649808) (lf 100060390408216) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 141300197630113) (lf 105558753935418) (lf 141300197630113) (lf 141300197630113)) (node (lf 135805726941351) (lf 7231790284410349322248) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162443) (lf 828755800930730020) (lf 3162443) (lf 3162443)))) (node (node (node (lf 221195) (lf 128652189450264) (lf 972886383511928902) (lf 221195)) (node (lf 129204227498147) (lf 1008892084880998428) (lf 129204227498147) (lf 129204227498147)) (node (lf 5302214727) (lf 1117012562409111624) (lf 5302214727) (lf 5302214727)) (node (lf 974899) (lf 7969903241739952013320) (lf 974899) (lf 974899))) (node (node (lf 12013707411) (lf 1035927978913873974) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607919) (lf 8634058105779951190060) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332287348761) (lf 9150666044325327929434) (lf 53332287348761) (lf 53332287348761)) (node (lf 2105569) (lf 8781559983183671934988) (lf 2105569) (lf 2105569))) (node (node (lf 103914654638235) (lf 1026940571136852058) (lf 103914654638235) (lf 103914654638235)) (node (lf 32439015923739) (lf 864791188308705334) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510338081) (lf 1103489671985922086) (lf 6510338081) (lf 6510338081)) (node (lf 3309863) (lf 7305658335394219212826) (lf 3309863) (lf 3309863))) (node (node (lf 15235080355) (lf 119852807815192) (lf 15235080355) (lf 15235080355)) (node (lf 13624729795) (lf 981902372551442490) (lf 13624729795) (lf 13624729795)) (node (lf 7584129097) (lf 6125039683181291503624) (lf 7584129097) (lf 7584129097)) (node (lf 3408225) (lf 8191264186018032074788) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 286725) (lf 3457381) (lf 7453250308979743342630) (lf 286725)) (node (lf 55528894341157) (lf 136347495497752) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 1117012562409111610) (lf 1613893) (lf 1613893)) (node (lf 1621361843396968520) (lf 7305631303900850290696) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 1400971) (lf 774704907143184412) (lf 1071967774337515594) (lf 1400971)) (node (lf 1053936882281627786) (lf 963856087936303132) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7449862223) (lf 1117015860944044104) (lf 7449862223) (lf 7449862223)) (node (lf 2023669) (lf 5682263784414951669772) (lf 2023669) (lf 2023669))) (node (node (lf 1220629) (lf 9328721978) (lf 1220629) (lf 1220629)) (node (lf 132504104607917) (lf 8855446056262632734764) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769429) (lf 8634112177562782056544) (lf 66526963769429) (lf 66526963769429)) (node (lf 17248952545) (lf 828747003763834900) (lf 17248952545) (lf 17248952545))) (node (node (lf 103914654638229) (lf 1080983766665396314) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953559221) (lf 1116992771199549494) (lf 12953559221) (lf 12953559221)) (node (lf 17248821471) (lf 134702523826218) (lf 17248821471) (lf 17248821471)) (node (lf 3260715) (lf 7305676349792728727578) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597575) (lf 3457393) (lf 7969885243834116915238) (lf 1597575)) (node (lf 125906229436549) (lf 1117012562409111576) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630151012419) (lf 1080969471201968192) (lf 56630151012419) (lf 56630151012419)) (node (lf 1071985919098699946) (lf 828753600028393480) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 385041) (lf 1053928084040663068) (lf 385041) (lf 385041)) (node (lf 103915460059277) (lf 8634085118581622439964) (lf 103915460059277) (lf 103915460059277)) (node (lf 1974417) (lf 1117010363385823316) (lf 1974417) (lf 1974417)) (node (lf 8121147479) (lf 6272586616372495335436) (lf 8121147479) (lf 8121147479))) (node (node (lf 3691192339) (lf 9060384840) (lf 3691192339) (lf 3691192339)) (node (lf 169328347856932) (lf 1008905279020417076) (lf 169328347856932) (lf 169328347856932)) (node (lf 16644833497) (lf 1103458883646619656) (lf 16644833497) (lf 16644833497)) (node (lf 3211529) (lf 6272631656766815633428) (lf 3211529) (lf 3211529))) (node (node (lf 516127) (lf 1117019160485757030) (lf 516127) (lf 516127)) (node (lf 12953575607) (lf 1008906378532257846) (lf 12953575607) (lf 12953575607)) (node (lf 15369789635) (lf 1103500669249847366) (lf 15369789635) (lf 15369789635)) (node (lf 3424567) (lf 828753601639006240) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 7453340383171314171946) (lf 2483200005)) (node (lf 12416508069) (lf 8486276978811053899804) (lf 12416508069) (lf 12416508069)) (node (lf 40136939708425) (lf 8486511185782886891584) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503521126143666798638) (lf 8781415865796572561416) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1695879) (lf 98965375107124) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 8043600165833586163756) (lf 4228259887) (lf 4228259887)) (node (lf 48933972254741) (lf 1053968763756265556) (lf 48933972254741) (lf 48933972254741)) (node (lf 206716307161176) (lf 7969732107153134878732) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48929945329673) (lf 117656804573268) (lf 48929945329673) (lf 48929945329673)) (node (lf 7986405415) (lf 1008905279020630068) (lf 7986405415) (lf 7986405415)) (node (lf 794653) (lf 1103490769752735756) (lf 794653) (lf 794653)) (node (lf 3178773) (lf 999900282278887444) (lf 3178773) (lf 3178773))) (node (node (lf 53330676293649) (lf 1008900880973791256) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691389089) (lf 8634085132875273601078) (lf 106115691389089) (lf 106115691389089)) (node (lf 1099004218327990436) (lf 7969624018563054534664) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3522881) (lf 7969885240535582031904) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1630343) (lf 9328820248) (lf 7453376415266868084784) (lf 1630343)) (node (lf 32438747504683) (lf 85766739279900) (lf 32438747504683) (lf 32438747504683)) (node (lf 15772377291) (lf 981902372551442504) (lf 15772377291) (lf 15772377291)) (node (lf 8855513644349823500462) (lf 7453340364479616499720) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10805715081) (lf 1116991672695062580) (lf 10805715081) (lf 10805715081)) (node (lf 16040452263) (lf 1116987273641525292) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568621101266) (lf 8412724223781565628506) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 17248805055) (lf 7969786150348663422988) (lf 17248805055) (lf 17248805055))) (node (node (lf 981871590588432522) (lf 1008923973335646294) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12416639157) (lf 8855446060660679245876) (lf 12416639157) (lf 12416639157)) (node (lf 15101321423) (lf 1103489671583268896) (lf 15101321423) (lf 15101321423)) (node (lf 3326235) (lf 7305631313796454940698) (lf 3326235) (lf 3326235))) (node (node (lf 1008911880453062800) (lf 5637619736) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 9445602264933327044768) (lf 123151745351738) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1071983720075411622) (lf 5903651732698609958920) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3391829) (lf 8781415881189735350308) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548875) (lf 3342697) (lf 855785095410728998) (lf 548875)) (node (lf 11611185315) (lf 125351037141016) (lf 11611185315) (lf 11611185315)) (node (lf 97926681115941660810297348) (lf 1117015860944044090) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1630363545429098570) (lf 6125057697579801018376) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 9887580933094851559428) (lf 85771235573788) (lf 7969885257028256448574) (lf 9887580933094851559428)) (node (lf 26941055131661) (lf 1035913683047972892) (lf 26941055131661) (lf 26941055131661)) (node (lf 1958095) (lf 1117018059967332424) (lf 1958095) (lf 1958095)) (node (lf 2023651) (lf 6272559594774731063308) (lf 2023651) (lf 2023651))) (node (node (lf 46732801187861) (lf 125353654517818) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607889) (lf 9150611975841031946284) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526426865689) (lf 9150639026026098540640) (lf 66526426865689) (lf 66526426865689)) (node (lf 3187075) (lf 7453178241490100633620) (lf 3187075) (lf 3187075))) (node (node (lf 846764701413228692) (lf 1053965467436007520) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12685058205) (lf 8265006136212335362102) (lf 12685058205) (lf 12685058205)) (node (lf 15101272225) (lf 1103500667370799146) (lf 15101272225) (lf 15101272225)) (node (lf 3457325) (lf 891813891624452122) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335443) (lf 3424627) (lf 8781559997477323096102) (lf 1335443)) (node (lf 1324087980348203042) (lf 1080987063388209176) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 12027736546106405347394) (lf 1008911876090396736) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 15906726061) (lf 7453232278088559411208) (lf 15906726061) (lf 15906726061))) (node (node (lf 647215) (lf 819749699509993516) (lf 647215) (lf 647215)) (node (lf 130304007577741) (lf 8634103132980131954716) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839167571) (lf 1053962166686400596) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 7305604284502109274124) (lf 7986667575) (lf 7986667575))) (node (node (lf 1252047977422454802) (lf 119855827861576) (lf 1252047977422454802) (lf 1252047977422454802)) (node (lf 99517816152213) (lf 8043645206227906461748) (lf 99517816152213) (lf 99517816152213)) (node (lf 12765570287405265141786) (lf 1103475376321282056) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326217) (lf 828753600833699860) (lf 3326217) (lf 3326217))) (node (node (lf 12819112095) (lf 1117021359777448042) (lf 12819112095) (lf 12819112095)) (node (lf 12819292319) (lf 1116992771199762486) (lf 12819292319) (lf 12819292319)) (node (lf 15504007331) (lf 5460866824533992112136) (lf 15504007331) (lf 15504007331)) (node (lf 3473723) (lf 7453277327278972731424) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000343173) (lf 85771235328024) (lf 7969885246033140170794) (lf 10000343173)) (node (lf 12416508041) (lf 8264952078723155656732) (lf 12416508041) (lf 12416508041)) (node (lf 5973286981) (lf 8486529200181396406336) (lf 5973286981) (lf 5973286981)) (node (lf 16175194347) (lf 7305703361494888349704) (lf 16175194347) (lf 16175194347))) (node (node (lf 7600842271574581133446) (lf 98965106884660) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468971) (lf 94563637608492) (lf 7449468971) (lf 7449468971)) (node (lf 52232775721031) (lf 1117021358502264916) (lf 52232775721031) (lf 52232775721031)) (node (lf 1153058410315284664) (lf 7305658327697637818380) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 50031738724379) (lf 123154362794068) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015777091751) (lf 1080962874132299828) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690034767) (lf 1103475377126588436) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162391) (lf 8191237155624174780436) (lf 3162391) (lf 3162391))) (node (node (lf 106113677910173) (lf 98961684070424) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197744801) (lf 8855464076158700388406) (lf 141300197744801) (lf 141300197744801)) (node (lf 7449927751) (lf 5903624711100845686792) (lf 7449927751) (lf 7449927751)) (node (lf 3342661) (lf 8781559994178788212768) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740205143287027277828) (lf 123154362794008) (lf 891817192172601406) (lf 9740205143287027277828)) (node (lf 58827831894059) (lf 864776895999770652) (lf 58827831894059) (lf 58827831894059)) (node (lf 1663117) (lf 1053959967663112264) (lf 1663117) (lf 1663117)) (node (lf 16175194349) (lf 7969876220142187741192) (lf 16175194349) (lf 16175194349))) (node (node (lf 1319057) (lf 100064618414134) (lf 1319057) (lf 1319057)) (node (lf 11215908654132681342992) (lf 1035922479140995116) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1777753) (lf 9150593986731289870426) (lf 1777753) (lf 1777753)) (node (lf 140753999085790) (lf 7305793435686459179020) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 2214830107) (lf 1080981567373705302) (lf 2214830107) (lf 2214830107)) (node (lf 16711622839) (lf 9150611980239078457396) (lf 16711622839) (lf 16711622839)) (node (lf 122610245099679) (lf 1103478676735262756) (lf 122610245099679) (lf 122610245099679)) (node (lf 3277089) (lf 6493992588950267789338) (lf 3277089) (lf 3277089))) (node (node (lf 2886000675) (lf 105558753935384) (lf 2886000675) (lf 2886000675)) (node (lf 5033730115) (lf 136347495497786) (lf 5033730115) (lf 5033730115)) (node (lf 7584145509) (lf 6493947543058389352456) (lf 7584145509) (lf 7584145509)) (node (lf 3277145) (lf 909828290805055524) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1106053) (lf 3457387) (lf 972878685722574886) (lf 1106053)) (node (lf 125906229436579) (lf 1008923970718318616) (lf 125906229436579) (lf 125906229436579)) (node (lf 125357547602052) (lf 1117019159478976570) (lf 125357547602052) (lf 125357547602052)) (node (lf 131407546245323) (lf 7010501413119470108680) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 95118293082253) (lf 85771235786780) (lf 8191246189211708604484) (lf 95118293082253)) (node (lf 1351106279510458380) (lf 8043744272225569259548) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966972615) (lf 1080992560946430024) (lf 14966972615) (lf 14966972615)) (node (lf 1859763) (lf 7231790286609372577804) (lf 1859763) (lf 1859763))) (node (node (lf 99516339626131) (lf 131950724382778) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959873587) (lf 819754093060210740) (lf 3959873587) (lf 3959873587)) (node (lf 66526426767385) (lf 9150621013826612281444) (lf 66526426767385) (lf 66526426767385)) (node (lf 3252619) (lf 6272613642368306118676) (lf 3252619) (lf 3252619))) (node (node (lf 1302559) (lf 1035953267949748324) (lf 1302559) (lf 1302559)) (node (lf 35738356244535) (lf 981884780365283382) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859683) (lf 134703463465030) (lf 1859683) (lf 1859683)) (node (lf 3244337) (lf 7305793443383040573466) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1089541) (lf 3375481) (lf 7453277332776530870314) (lf 1089541)) (node (lf 10847144912193109418018) (lf 1117018059967332376) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 127008023044291) (lf 1080969471202066496) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941733) (lf 6494019600652427411464) (lf 1941733) (lf 1941733))) (node (node (lf 1302673) (lf 94567328809004) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488486564) (lf 9150620974244193681436) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839151171) (lf 1035951066443415636) (lf 5839151171) (lf 5839151171)) (node (lf 16712130743) (lf 7010483400919983849484) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214797333) (lf 125351037042699) (lf 2214797333) (lf 2214797333)) (node (lf 9002857885867424759972) (lf 963869282075738164) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122060489244826) (lf 1103492968507588616) (lf 122060489244826) (lf 122060489244826)) (node (lf 3260685) (lf 7453250299084138692628) (lf 3260685) (lf 3260685))) (node (node (lf 14966841503) (lf 981870486713761816) (lf 14966841503) (lf 14966841503)) (node (lf 175926223028272) (lf 8265123229802647207990) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 6124949611188743929864) (lf 1876069) (lf 1876069)) (node (lf 3244351) (lf 972878685319921696) (lf 3244351) (lf 3244351)))) (node (node (node (lf 11074117765) (lf 100064618266648) (lf 8781559999676346351658) (lf 11074117765)) (node (lf 12416589961) (lf 9150395794262824747036) (lf 12416589961) (lf 12416589961)) (node (lf 1663051) (lf 117653516222536) (lf 1663051) (lf 1663051)) (node (lf 132507192058031) (lf 8781442887394336833544) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3288473613) (lf 1008905281637974068) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 8265006130714777223212) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215151174) (lf 8855419057754612645974) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2105581) (lf 7010528436916257636364) (lf 2105581) (lf 2105581))) (node (node (lf 85232590957989897410068490) (lf 126452897726548) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 135802505322663) (lf 8265123228703135580212) (lf 135802505322663) (lf 135802505322663)) (node (lf 12913148743045081579550) (lf 1103490770289606676) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3293463) (lf 7969903248337021779988) (lf 3293463) (lf 3293463))) (node (node (lf 123705863938193) (lf 1053941275965161496) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115288670369) (lf 9150639002936354357302) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526599) (lf 6493920521460625080328) (lf 131407143526599) (lf 131407143526599)) (node (lf 3260743) (lf 7305658340891777351716) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79174032212100) (lf 126452897726488) (lf 909834889216999492) (lf 79174032212100)) (node (lf 90068884532267570048622602) (lf 85767544700956) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1941645) (lf 1026940568519524424) (lf 1941645) (lf 1941645)) (node (lf 16175177905) (lf 7969885227341442498568) (lf 16175177905) (lf 16175177905))) (node (node (lf 1812111379) (lf 981884783653765174) (lf 1812111379) (lf 1812111379)) (node (lf 106114751783085) (lf 8265123224305089069100) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106603545) (lf 8855473103149164445786) (lf 48934106603545) (lf 48934106603545)) (node (lf 135255903944894) (lf 8781541968785162420236) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 18143888187405) (lf 1008926172358901850) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711688377) (lf 8855491096656953032756) (lf 16711688377) (lf 16711688377)) (node (lf 14967038111) (lf 1103500666968145956) (lf 14967038111) (lf 14967038111)) (node (lf 3211559) (lf 6272640667264605274138) (lf 3211559) (lf 3211559))) (node (node (lf 15235063971) (lf 1116998268757737496) (lf 15235063971) (lf 15235063971)) (node (lf 13624713411) (lf 126450682986554) (lf 13624713411) (lf 13624713411)) (node (lf 7584145481) (lf 7305604282303086018568) (lf 7584145481) (lf 7584145481)) (node (lf 3244383) (lf 7969885242734605287460) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 7453340380972290916390) (lf 1597573)) (node (lf 12148056197) (lf 1008926169741606936) (lf 12148056197) (lf 12148056197)) (node (lf 47834058006599) (lf 1008911876090298432) (lf 47834058006599) (lf 47834058006599)) (node (lf 1071986469458690250) (lf 8191093033839028895752) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 11611119757) (lf 1026906486007955484) (lf 8781623065464292442182) (lf 11611119757)) (node (lf 103915728511147) (lf 8855419025868775440412) (lf 103915728511147) (lf 103915728511147)) (node (lf 1974479) (lf 1008923970718318676) (lf 1974479) (lf 1974479)) (node (lf 2007269) (lf 8191020978444014092300) (lf 2007269) (lf 2007269))) (node (node (lf 98966516703378) (lf 105562176651328) (lf 98966516703378) (lf 98966516703378)) (node (lf 12282388643) (lf 8633895980591412068404) (lf 12282388643) (lf 12282388643)) (node (lf 15034163414) (lf 8855491124144743727206) (lf 15034163414) (lf 15034163414)) (node (lf 3449251) (lf 7231844334202947633172) (lf 3449251) (lf 3449251))) (node (node (lf 6375612447) (lf 1053968763756265483) (lf 6375612447) (lf 6375612447)) (node (lf 96111964126363120197550110) (lf 1053942375476953142) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181492323) (lf 1103490773510832196) (lf 7181492323) (lf 7181492323)) (node (lf 3424565) (lf 7969903251635556663322) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630585349) (lf 3539321) (lf 891813892698193962) (lf 4630585349)) (node (lf 15503581351) (lf 1117024657037197336) (lf 15503581351) (lf 15503581351)) (node (lf 1035945575865442438) (lf 8265123235300205346880) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 62129856929895) (lf 7305676339897124077576) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433739) (lf 1080958477897957420) (lf 1433739) (lf 1433739)) (node (lf 8707709976289488437388) (lf 8264952087519248678956) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698569923) (lf 1035953265466703956) (lf 14698569923) (lf 14698569923)) (node (lf 16577781975) (lf 7969714092754625363980) (lf 16577781975) (lf 16577781975))) (node (node (lf 5972959257) (lf 131950455947336) (lf 5972959257) (lf 5972959257)) (node (lf 9002857885867424645268) (lf 1035926877187407924) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 794715) (lf 1103472078054785036) (lf 794715) (lf 794715)) (node (lf 3244303) (lf 882806691967041556) (lf 3244303) (lf 3244303))) (node (node (lf 53330676293661) (lf 1116978477548142616) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691421881) (lf 8855419040162426601526) (lf 106115691421881) (lf 106115691421881)) (node (lf 125909316706469) (lf 7010393326728413020168) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375425) (lf 7305793446681575456800) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221798021) (lf 105562444922904) (lf 7305766433879904206896) (lf 13221798021)) (node (lf 101166211170440) (lf 8264961085922410414108) (lf 101166211170440) (lf 101166211170440)) (node (lf 14698537163) (lf 126450682986568) (lf 14698537163) (lf 14698537163)) (node (lf 16040943823) (lf 972878683709308936) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731940489) (lf 1053941277911760948) (lf 9731940489) (lf 9731940489)) (node (lf 11745452199) (lf 1008900880974020652) (lf 11745452199) (lf 11745452199)) (node (lf 135804653084887) (lf 9150611998930776129622) (lf 135804653084887) (lf 135804653084887)) (node (lf 1941693) (lf 8781415867995595816972) (lf 1941693) (lf 1941693))) (node (node (lf 711654513434574986) (lf 131950724382804) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1107986675685277862) (lf 9150566944242804670516) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 123710025195679) (lf 1103490770692259866) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195163) (lf 6272613645666841002010) (lf 3195163) (lf 3195163))) (node (node (lf 1008894837821505680) (lf 100061195714584) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 7121298999747529801888) (lf 1008911876090232890) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407143297191) (lf 7305577260705321746440) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195211) (lf 7010528450110397169700) (lf 3195211) (lf 3195211)))) (node (node (node (lf 352267) (lf 131950455947288) (lf 999907981276201030) (lf 352267)) (node (lf 129204361715875) (lf 1026906483658915868) (lf 129204361715875) (lf 129204361715875)) (node (lf 6375989323) (lf 1026943867054456904) (lf 6375989323) (lf 6375989323)) (node (lf 811091) (lf 8191264170624869285896) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 1035927979182309430) (lf 14161191059) (lf 14161191059)) (node (lf 12953460909) (lf 8855419034664868462636) (lf 12953460909) (lf 12953460909)) (node (lf 66526426882121) (lf 8486529217773582450784) (lf 66526426882121) (lf 66526426882121)) (node (lf 2105537) (lf 5903651739295679725588) (lf 2105537) (lf 2105537))) (node (node (lf 86322065875085) (lf 1035947770123173978) (lf 86322065875085) (lf 86322065875085)) (node (lf 1414164371814629418) (lf 100060390441014) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332690018337) (lf 1103490771497566246) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326247) (lf 7453232287984164061210) (lf 3326247) (lf 3326247))) (node (node (lf 12013887651) (lf 123151745351704) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 1008926169741606970) (lf 14161600707) (lf 14161600707)) (node (lf 8121000009) (lf 6493974564656153624584) (lf 8121000009) (lf 8121000009)) (node (lf 3440993) (lf 6494019617145101828134) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 548869) (lf 3539301) (lf 8781415882289246978086) (lf 548869)) (node (lf 10773132750418740527108) (lf 117653516222488) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55531042054213) (lf 1026943867054456890) (lf 55531042054213) (lf 55531042054213)) (node (lf 1621361844068057160) (lf 7453205256490795139080) (lf 1621361844068057160) (lf 1621361844068057160))) (node (node (lf 1663115) (lf 810733703893778460) (lf 7305793463174249873470) (lf 1663115)) (node (lf 1053937981793255562) (lf 981870486714220572) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1695947) (lf 1035953265466703944) (lf 1695947) (lf 1695947)) (node (lf 2007267) (lf 5903624713299868942348) (lf 2007267) (lf 2007267))) (node (node (lf 29139004497941) (lf 9328820282) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460881) (lf 9150593961442522431532) (lf 12953460881) (lf 12953460881)) (node (lf 53332287332377) (lf 8855473106447699329120) (lf 53332287332377) (lf 53332287332377)) (node (lf 17248952513) (lf 7010456383720266088468) (lf 17248952513) (lf 17248952513))) (node (node (lf 103914654638221) (lf 1117012563684425818) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953559213) (lf 864791188845625398) (lf 12953559213) (lf 12953559213)) (node (lf 15101321377) (lf 1103489672254357546) (lf 15101321377) (lf 15101321377)) (node (lf 3309867) (lf 7453250302382673575962) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3482023) (lf 8781541983078813581350) (lf 1204363)) (node (lf 8412526040113556504708) (lf 1026943867054456856) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687883331) (lf 1116998268757803072) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175177963) (lf 7010510420318724866056) (lf 16175177963) (lf 16175177963))) (node (node (lf 647185) (lf 1080949681804935196) (lf 647185) (lf 647185)) (node (lf 103915728511141) (lf 8855446047466539712540) (lf 103915728511141) (lf 103915728511141)) (node (lf 16175079569) (lf 1008926169741606996) (lf 16175079569) (lf 16175079569)) (node (lf 8121147447) (lf 6493947545257412608012) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691241497) (lf 9328820296) (lf 3691241497) (lf 3691241497)) (node (lf 169328347856916) (lf 1080962874132086836) (lf 169328347856916) (lf 169328347856916)) (node (lf 1794139) (lf 1103463281693196296) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 6493992585651732906004) (lf 3227913) (lf 3227913))) (node (node (lf 778271) (lf 1117019159478976523) (lf 778271) (lf 778271)) (node (lf 12953575599) (lf 1026920777310175286) (lf 12953575599) (lf 12953575599)) (node (lf 15369789603) (lf 1103503967784779846) (lf 15369789603) (lf 15369789603)) (node (lf 3359035) (lf 7453232291282698944544) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 9059893259) (lf 7305793452179133595690) (lf 4630683653)) (node (lf 11208532105) (lf 810733699665920028) (lf 11208532105) (lf 11208532105)) (node (lf 5973286983) (lf 8634085138372831739968) (lf 5973286983) (lf 5973286983)) (node (lf 13503521126143398363182) (lf 828759097586614280) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1433759) (lf 864790093561856052) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 8264961094718503436332) (lf 7449485359) (lf 7449485359)) (node (lf 5704818709) (lf 1080990361923141716) (lf 5704818709) (lf 5704818709)) (node (lf 136905775325369) (lf 6272640659568023879692) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 48930482233353) (lf 117657073008724) (lf 48930482233353) (lf 48930482233353)) (node (lf 11437512784544503578662) (lf 1026919677798547508) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 696349) (lf 1103492968776024076) (lf 696349) (lf 696349)) (node (lf 3195157) (lf 7453340371076686266388) (lf 3195157) (lf 3195157))) (node (node (lf 87045020344130017658339344) (lf 1053936877918584856) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 141300197744825) (lf 8855446061760190873654) (lf 141300197744825) (lf 141300197744825)) (node (lf 9003074083391570215076) (lf 8190984947447971807240) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3547567) (lf 8191246169420499304480) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 117656804573208) (lf 7969885249331675054128) (lf 1122313)) (node (lf 32438613270563) (lf 85767544586268) (lf 32438613270563) (lf 32438613270563)) (node (lf 8634058124478159274122) (lf 1008923970718318664) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 7969849198544423469064) (lf 1974385) (lf 1974385))) (node (node (lf 11879456905) (lf 1116991672963498036) (lf 11879456905) (lf 11879456905)) (node (lf 16040583343) (lf 981879282807242796) (lf 16040583343) (lf 16040583343)) (node (lf 1108004270019068102) (lf 8486511200076538052698) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16577847519) (lf 891813890684928012) (lf 16577847519) (lf 16577847519))) (node (node (lf 1286173) (lf 1026938371845161046) (lf 1286173) (lf 1286173)) (node (lf 136901614297269) (lf 9150593965840568942644) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101321375) (lf 1103492970118201376) (lf 15101321375) (lf 15101321375)) (node (lf 3178785) (lf 7453205266386399789082) (lf 3178785) (lf 3178785))) (node (node (lf 1335331) (lf 119852807700504) (lf 1335331) (lf 1335331)) (node (lf 9445602263833815416992) (lf 125351037042746) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1108012517094375590) (lf 6051225685288554807304) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3473749) (lf 7010555471708161441828) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 286739) (lf 3359083) (lf 882806693175001126) (lf 286739)) (node (lf 12148056227) (lf 126450682986520) (lf 12148056227) (lf 12148056227)) (node (lf 11953940565910847266820) (lf 1035953265466703930) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1630363545429098538) (lf 6272631650169745866760) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 9887652990688889487364) (lf 85770967253020) (lf 7969903271426765963326) (lf 9887652990688889487364)) (node (lf 24741897609229) (lf 1053928081825890332) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 1053968763756265544) (lf 13893198023) (lf 13893198023)) (node (lf 2023635) (lf 6493920523659648335884) (lf 2023635) (lf 2023635))) (node (node (lf 46732801122309) (lf 126450682773515) (lf 46732801122309) (lf 46732801122309)) (node (lf 8855301943827497320592) (lf 8855473077860397006892) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526963769417) (lf 9150666047623862812768) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195139) (lf 7969687075554907602964) (lf 3195139) (lf 3195139))) (node (node (lf 846764701413228684) (lf 1117015861950873696) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12684992669) (lf 9150449851752004452406) (lf 12684992669) (lf 12684992669)) (node (lf 141302345441441) (lf 1103492971191943216) (lf 141302345441441) (lf 141302345441441)) (node (lf 3522861) (lf 909828290133966874) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597587) (lf 3506547) (lf 828759099868315690) (lf 1597587)) (node (lf 1324114368627269666) (lf 1117015860944044056) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 12027736550504451858498) (lf 1026926274868314176) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16175177957) (lf 7969741112153366380552) (lf 16175177957) (lf 16175177957))) (node (node (lf 9961593105864873607178) (lf 94567328596012) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 103915460010125) (lf 8855464061865049227292) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107603027) (lf 1080983764853276756) (lf 6107603027) (lf 6107603027)) (node (lf 2040055) (lf 7453178237092054122508) (lf 2040055) (lf 2040055))) (node (node (lf 1252047979033067538) (lf 119856096297032) (lf 1252047979033067538) (lf 1252047979033067538)) (node (lf 103916265447589) (lf 8265006135112823734324) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610245066907) (lf 134702523547656) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178765) (lf 7453232284685629177876) (lf 3178765) (lf 3178765))) (node (node (lf 14966595743) (lf 1117024658312331376) (lf 14966595743) (lf 14966595743)) (node (lf 864796144030826654) (lf 8043744286519220420662) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15772442819) (lf 5682227753418909384712) (lf 15772442819) (lf 15772442819)) (node (lf 3522875) (lf 855785095008075808) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074084997) (lf 94567328481304) (lf 8781541985277836836906) (lf 11074084997)) (node (lf 12416589989) (lf 8412526031313100505116) (lf 12416589989) (lf 12416589989)) (node (lf 48933166948361) (lf 8855464081656258527296) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507192090831) (lf 7453277314084833198088) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1187857) (lf 98965375320116) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 1008900880973905964) (lf 4228243495) (lf 4228243495)) (node (lf 6376071255) (lf 1117024657037197396) (lf 6376071255) (lf 6376071255)) (node (lf 9445854497302812229816) (lf 7453232280287582666764) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 50031738740763) (lf 123154631229524) (lf 50031738740763) (lf 50031738740763)) (node (lf 135802505339063) (lf 1116991671688134708) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332690001999) (lf 1103478675661520916) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211543) (lf 7453376399873705295892) (lf 3211543) (lf 3211543))) (node (node (lf 123705863954589) (lf 1008905279020367896) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557171377) (lf 9150611981338590085174) (lf 106115557171377) (lf 106115557171377)) (node (lf 7449927719) (lf 6051198663690790535176) (lf 7449927719) (lf 7449927719)) (node (lf 3162439) (lf 6272640672762163413028) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1188989885118226436) (lf 123154631229464) (lf 909831590682116158) (lf 1188989885118226436)) (node (lf 58827831861283) (lf 8043645193033766928412) (lf 58827831861283) (lf 58827831861283)) (node (lf 13624713357) (lf 1080981565829988424) (lf 13624713357) (lf 13624713357)) (node (lf 132507192107185) (lf 8191237149027105013768) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1450129) (lf 100064618512438) (lf 1450129) (lf 1450129)) (node (lf 11216124826914795126800) (lf 1080958476085788716) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53332287348821) (lf 8634103167064992415834) (lf 53332287348821) (lf 53332287348821)) (node (lf 140753999085758) (lf 7453367388276404027404) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 15944730714125) (lf 1080981567642140758) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526453) (lf 8634112153373526245428) (lf 12953526453) (lf 12953526453)) (node (lf 14967070927) (lf 134702523777060) (lf 14967070927) (lf 14967070927)) (node (lf 3195173) (lf 828752501724708890) (lf 3195173) (lf 3195173))) (node (node (lf 11208532131) (lf 981890277923356696) (lf 11208532131) (lf 11208532131)) (node (lf 5033746499) (lf 119852807913530) (lf 5033746499) (lf 5033746499)) (node (lf 8121016421) (lf 828747002958528520) (lf 8121016421) (lf 8121016421)) (node (lf 3473755) (lf 7453340379872779288612) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138821) (lf 3539307) (lf 999900283486847014) (lf 1138821)) (node (lf 12148121765) (lf 1026938369496236056) (lf 12148121765) (lf 12148121765)) (node (lf 1630279) (lf 105558754000960) (lf 1630279) (lf 1630279)) (node (lf 131407411962059) (lf 7305649318299359805448) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10537279629) (lf 963856091493089308) (lf 8781541999571487998020) (lf 10537279629)) (node (lf 1351104630041640972) (lf 8265123215508996046876) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714439) (lf 1117021358502264904) (lf 16040714439) (lf 16040714439)) (node (lf 1728691) (lf 7305577262904345001996) (lf 1728691) (lf 1728691))) (node (node (lf 99516339626117) (lf 136348770959418) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282405043) (lf 819754093865517108) (lf 12282405043) (lf 12282405043)) (node (lf 103972048106303450790821912) (lf 8855491123045232099428) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3260675) (lf 6493974571253223391252) (lf 3260675) (lf 3260675))) (node (node (lf 2214846491) (lf 1080989264223535204) (lf 2214846491) (lf 2214846491)) (node (lf 35738356211759) (lf 1008906378532159542) (lf 35738356211759) (lf 35738356211759)) (node (lf 6913040483) (lf 134703731900490) (lf 6913040483) (lf 6913040483)) (node (lf 3309873) (lf 7453367395972985421850) (lf 3309873) (lf 3309873)))) (node (node (node (lf 872488965) (lf 3408249) (lf 7969786166841337839658) (lf 872488965)) (node (lf 12282290339) (lf 1117019159478976536) (lf 12282290339) (lf 12282290339)) (node (lf 963883583311200390) (lf 1116998268757901376) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906676909) (lf 828755799051681800) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433745) (lf 963864887586111532) (lf 1433745) (lf 1433745)) (node (lf 8707655931444491223180) (lf 9150666010240467468316) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698602707) (lf 1053965465221333076) (lf 14698602707) (lf 14698602707)) (node (lf 2023655) (lf 7231844329804901122060) (lf 2023655) (lf 2023655))) (node (node (lf 1677893641) (lf 125353654517832) (lf 1677893641) (lf 1677893641)) (node (lf 9002857885867424759956) (lf 981883680853655604) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122060489179290) (lf 1103500665089097736) (lf 122060489179290) (lf 122060489179290)) (node (lf 3293453) (lf 7010555462912068419604) (lf 3293453) (lf 3293453))) (node (node (lf 1318945) (lf 1026906483658555416) (lf 1318945) (lf 1318945)) (node (lf 175926223028256) (lf 8412697182392592056374) (lf 175926223028256) (lf 175926223028256)) (node (lf 6778560549) (lf 6272523563778688778248) (lf 6778560549) (lf 6778560549)) (node (lf 3277119) (lf 999900283084193824) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221601413) (lf 100064886702104) (lf 8781623050071129653290) (lf 13221601413)) (node (lf 828759099600830600) (lf 819740898920677404) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12175256455500754599946) (lf 119852807913544) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194319) (lf 882806691161735176) (lf 16175194319) (lf 16175194319))) (node (node (lf 2214731785) (lf 1026919680147488820) (lf 2214731785) (lf 2214731785)) (node (lf 11879702695) (lf 94563637723180) (lf 11879702695) (lf 11879702695)) (node (lf 122610110882003) (lf 9150566962934502342742) (lf 122610110882003) (lf 122610110882003)) (node (lf 2105533) (lf 7305676342096147333132) (lf 2105533) (lf 2105533))) (node (node (lf 120407194837147) (lf 126450682986507) (lf 120407194837147) (lf 120407194837147)) (node (lf 855785096552530086) (lf 8486484157588052852788) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 123710025195735) (lf 1103492969312894996) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326231) (lf 8191264177221939052564) (lf 3326231) (lf 3326231))) (node (node (lf 123708011454621) (lf 1080962874132037656) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197695665) (lf 9150666024534118629430) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143526567) (lf 828743704423596040) (lf 131407143526567) (lf 131407143526567)) (node (lf 3293511) (lf 7453232293481722200100) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1138699) (lf 126453166161944) (lf 972885284000301124) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 963856087936204828) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129755929673868) (lf 1035947767908483144) (lf 129755929673868) (lf 129755929673868)) (node (lf 17248952497) (lf 8191246156226359771144) (lf 17248952497) (lf 17248952497))) (node (node (lf 221203) (lf 1008906381149601846) (lf 221203) (lf 221203)) (node (lf 12953460911) (lf 8412697176895033917484) (lf 12953460911) (lf 12953460911)) (node (lf 53332287348809) (lf 9150621008329054142554) (lf 53332287348809) (lf 53332287348809)) (node (lf 2105593) (lf 7969903243938975268876) (lf 2105593) (lf 2105593))) (node (node (lf 88521223397525) (lf 1008926172627337306) (lf 88521223397525) (lf 88521223397525)) (node (lf 1116998273120780468) (lf 9150639001836842729524) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8265145767599913156766) (lf 1103512761596231716) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3227943) (lf 828753601236353050) (lf 3227943) (lf 3227943))) (node (node (lf 11476983971) (lf 5637734424) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 131948912214074) (lf 14161584323) (lf 14161584323)) (node (lf 8121016393) (lf 7453178234893030866952) (lf 8121016393) (lf 8121016393)) (node (lf 3318163) (lf 8191246171619522560036) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3309935) (lf 7305793449980110340134) (lf 1138823)) (node (lf 15369412773) (lf 1026940568519524376) (lf 15369412773) (lf 15369412773)) (node (lf 56630151028807) (lf 1026926274868215872) (lf 56630151028807) (lf 56630151028807)) (node (lf 1071986469458690218) (lf 8781388844198808289288) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 6346382602072256233604) (lf 1026906486276390940) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292621) (lf 9150566931048665137180) (lf 97318390292621) (lf 97318390292621)) (node (lf 16175079631) (lf 1026938369496236116) (lf 16175079631) (lf 16175079631)) (node (lf 2007221) (lf 8781316788803793485836) (lf 2007221) (lf 2007221))) (node (node (lf 98966046916740) (lf 1035933476472012864) (lf 98966046916740) (lf 98966046916740)) (node (lf 12282388627) (lf 8855256909476329340980) (lf 12282388627) (lf 12282388627)) (node (lf 136354476007638) (lf 9150639029324633423974) (lf 136354476007638) (lf 136354476007638)) (node (lf 3482023) (lf 7305631310497920057364) (lf 3482023) (lf 3482023))) (node (node (lf 253979) (lf 1053968765970890854) (lf 253979) (lf 253979)) (node (lf 11732417495893935505438) (lf 1080963973643829302) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6913024067) (lf 1103492972534120516) (lf 6913024067) (lf 6913024067)) (node (lf 3473717) (lf 8191264180520473935898) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 909828291207708714) (lf 1409392645)) (node (lf 15503646887) (lf 774704903452196892) (lf 15503646887) (lf 15503646887)) (node (lf 8486466157489704943750) (lf 8412697187890150195264) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856897103) (lf 7453250292487068925960) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1695883) (lf 1116987274648551468) (lf 1695883) (lf 1695883)) (node (lf 1433647) (lf 9150395803058917769260) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 1053967664244621396) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 6272631652368769122316) (lf 16577781943) (lf 16577781943))) (node (node (lf 5972893705) (lf 131950724382792) (lf 5972893705) (lf 5972893705)) (node (lf 1499191) (lf 1053941275965325364) (lf 1499191) (lf 1499191)) (node (lf 745557) (lf 1103475376589717516) (lf 745557) (lf 745557)) (node (lf 3260687) (lf 891813891221798932) (lf 3260687) (lf 3260687))) (node (node (lf 35736342700049) (lf 94562832187416) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115691421873) (lf 9150566945342316298294) (lf 106115691421873) (lf 106115691421873)) (node (lf 130307497435301) (lf 7231754255613330292744) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408193) (lf 7453367399271520305184) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7231862348606289805445) (lf 9060286488) (lf 7453340386469849055280) (lf 7231862348606289805445)) (node (lf 101166882275464) (lf 8486322014807327686684) (lf 101166882275464) (lf 101166882275464)) (node (lf 15772278987) (lf 128649974677576) (lf 15772278987) (lf 15772278987)) (node (lf 16040943791) (lf 999900281473581064) (lf 16040943791) (lf 16040943791))) (node (node (lf 10805715085) (lf 1053941278180196404) (lf 10805715085) (lf 10805715085)) (node (lf 12819226795) (lf 1026915279751938092) (lf 12819226795) (lf 12819226795)) (node (lf 135804250415303) (lf 8855473100950141190230) (lf 135804250415303) (lf 135804250415303)) (node (lf 140753864851644) (lf 7010555458514021908492) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 8043492070650799079562) (lf 136348502523988) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1107989974287311014) (lf 8412724202890844700724) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 123710025162959) (lf 1103492969715548186) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244315) (lf 6493974574551758274586) (lf 3244315) (lf 3244315))) (node (node (lf 1008911880453079196) (lf 981884780365135896) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9445602264933595545776) (lf 5637734458) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 135805189808295) (lf 7453151213295266594824) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244363) (lf 7305676355290286866468) (lf 3244363) (lf 3244363)))) (node (node (node (lf 614411) (lf 131950724382744) (lf 1071965575314260038) (lf 614411)) (node (lf 783720904639398026) (lf 1035913683047874588) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731147) (lf 1035951066443415624) (lf 7449731147) (lf 7449731147)) (node (lf 811059) (lf 8781559980984648679432) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 1053942377691824182) (lf 12013756563) (lf 12013756563)) (node (lf 11879686289) (lf 9150566939844758159404) (lf 11879686289) (lf 11879686289)) (node (lf 48934106505241) (lf 8634103170363527299168) (lf 48934106505241) (lf 48934106505241)) (node (lf 17249018097) (lf 6051225691885624573972) (lf 17249018097) (lf 17249018097))) (node (node (lf 103914386186389) (lf 1035947767908483083) (lf 103914386186389) (lf 103914386186389)) (node (lf 1414164371814629402) (lf 100061195747382) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1585320401457315872) (lf 1103492970520854566) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162411) (lf 6494019610548032061466) (lf 3162411) (lf 3162411))) (node (node (lf 15235113123) (lf 125351037042712) (lf 15235113123) (lf 15235113123)) (node (lf 15235342531) (lf 1026940568519524410) (lf 15235342531) (lf 15235342531)) (node (lf 8121098313) (lf 828750301493461000) (lf 8121098313) (lf 8121098313)) (node (lf 3514795) (lf 828755801064947750) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p34257 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48ce1a19012a463069489a47e38f761f8a917c83f0eb543f6893826b21f948b641988410ee21ddc3c9922b841208bc2f682eea45303cc09a812aa44f020c0d9921ca44b0fcc20a51a3a34609da858c0852161488e02890be8e7f1cfc057516d81a645b2910c0ef243f1224066521d81de486e24580cca297452c047521983d208b290bc2f70199485617c80cca4270ecc0e352118b06139a907c343224d483603e918ca41704dc03552098f9e1c8a903c16703b51f4e1f787d2a40b02bc3ee873a8fa702bc3e9873aa3cf0fbc8f35203800a01aa8a7d14f015d48061649126a3ff03bc8a847dd90821f728a8c08505aa03323e9c8410fba115a39ec0af22a204b2003c0af0e721cf441f88330e461f4c03680070855119e0438466a3fb018c16b80cca3ef068403d91f6a3f7132c8c651f9868644d28fbc0f7068646328fac037011d47ce8c98782a3e3036423d8714a3df036424085d10e291d0e3a180aea3db02bc39c883f0e4601ba8f5c13b025947a60a8854102a9479e305845a8e2b112c38a51e589a646328e0c13b2381475639c80aea25744ac1174843a3aa02ba415c84310561a0a8f1c379073947868c98794a3bf0fcc21b51dd807601aa8edc13b01ae0b0c89a51d9807a114403651d787660bc289ad15d0fee1dec116800f000a44d28aec72b0eaa45728a7d14f0465475639f87b7903a1eda8e9d1530ebd44e600980af22721c3a8e8c7f70f0d1f2e41987ca8fb31eec3ec51cf8f7247363fb8762a297452c05751cb8e7602ba8e4d1b90775471e8ca81c6a38b03dc095427186f209c28e1c07d04e11ea642187a8a383035c0cc81c70256454c3b551bf903a1e128dec7870fee1cda8ddc08101c20aa48bb51b98f8220e641d8838a36f1d0405747e590861f9287dc313064d1dfe3bf90fb05d946d60f69173a2e6449a3d3c3b50e431c843d351b384860d628d8d119064946be0eb83e2a35b0c4c19251ab81be45228d4c74710821c928d3c48d0199291606e8a44904b02d405d8824a34b0f1407281daa3130c4c8c451a3815e44e43c051a1907e1dfa8cfc1b50199467609d806aa33707b42e98234a33302bc8a79126a32f20cc3bb51958ed6464e4198726a32305a40e3518f8276071a8c6c0af22a204ca8c5c79105e14626192918783f60dfa8c2c8450f4d460e076858d03c5460603c8291011d45fe3c0915905dd45f602690dca2f700e4035473190821cc2891d12305dd053e39c877f015e053c13b517981c645de02a809ea2eb01f40f6916322e709cc3ba917190821e028a7d14f0eed45be0eb83e6a2db065c0b580af011a452e39c883f0e5d2916040804b013d1c6e5228a51040a2aaa386c7730ef61c3438d87230fae452a8b5c73d015d1c5605787390e7a1c3438a87230fa6452e8a5806ea2d320cc3e951678ee6458a8b2c77b0fee1f5a8b1c1ed045d45860c181daa2bf0fbc2698432a2bb01ac001812aa2b7022c176873122b321043c95157810e455624380cca29b4534057515390661d428a8c751229f20cc39e514d8e7e43bc09547978e361e5a8a5c0070859452604081831049451e41f874ca28b00ec06b813b228701ac890c0af22421c8a8a0c81d0ec143f687e82eca26344c43b9513f833e04aa89ec83f0ee544ee420875c8f9f20fc3e7513990821cea89bc7670391058604181608e2303dc05787390e761cf438687110e2a1d9c3ae87510392054c2a5812c8ea71d4c40e8778a26b04ac03591338e9a44c641f8722a25f21043a350a9862642a441a8845105144a60429128a25b1c6c3bd481190862042895c77b015e1c6c3a0512985be0a0a893c1ed045944961769123815e1e44890c83f0e712096029809e8e3f1c7c412511f8a7e2b5a88acaf10a7e2bfa880c21f22010596041816496031be432986ee83f744543d341f983f207ec34c4aeb95d62c02887d10f0f4d4476189911b8d8a0c9c88cc8370f37210c3cd47bd8d3e1ef288bc38d0dbd1356354842109a91ef618b83368f471a6c37f86cc8e431c843de479d908a1e8a38ec79d076e1c743e05115908a1e62889c311064d2bae2a18aea905b20b434151118d5e1bba887c84510691b2e34d86ca861b20ec3ce42fb861a0bec066510d805a00bc2d9510b8d0e42ca884c2df04fd441e16e8280a20b1bdc36642a183e20a8413f5103810e123c1fd8466a2031a7c1b7838506691b4638086d0a1ff0bbc87ec77321f720fc3c850f9907e1ec287bc6fd21eb0e1c36f50f380ca10e435e8436a1e31f54877c81d0ea543b635c90e083eb02fc062803283e707cc0fa869889c71af42718065091e10e2875c065091e10da874c3330231439e24c80cca1cb03f426050e3891643860d78576a1bf1c0c36850dd81ca436e0308074a1b30ccc09141e5816603040f041df83ca02d40ef50d78d361abc36750d58b0e434e24584a8a1a30f4c075830e89d313a434784e2a19f164436f50cd8b0a1b7a865c69f043e1722864c7090dbd431e24490c580ca0fcc21c50c3891212a2860c061091210e285fc06101d201d285ec489086d08561128215006542ee35385130d8942e631c8689216f0e3c36f50b58d1242ce1c486dea1630b8414150af83ee09fa856c6390dbd42ae2ee90a0a153166434150a78d4a140436250a58d4e1b12851c315072a0df2850c1f705ba090284fc2eb0525) (ReplayFast.packedGroup 6 0x11d436f47818f0648b43c05149a29205ac0b48e98a2933aec0b78f20a1c7094c76150ad858a036c1d982ec8f0f09cc3c0878710821fdc3c9873705da022c1d892068f630a341458ec28ef701f40d083790f6205423aed1590f011d463848387215902be0578751203a417c7c99045058601ec0f6875d1f76036c03a8eeb051a05ac13987870fee1cdc04580410ef51d763bb8eeb0eba1dee7f7825320dd1d76161807b03da0a34139878110821e4c3c188330ee20354020875d22e91dde02590dc8ea31d447c5900b206a1dce03d81a106f20b3c0f68343248609da3a8c2c500ea1d6c3a88f871db201ec1a187631fc2094c81f476381aa07a41488041045a48ec3bd475d85de17b41044751868607b403e82c50ea23abc14691728eb70b148028f7d1d9e01f40d0837901ee0a3413a87870fee1d8c0a8816b02de3e9c8be8f2e8ea307b403e82c506f209dc3c1873b90661ddc907473983420d0c8e2442587d610aa1f2c58721c5053e7eb8253202501d6025806101ba01d2057c3e50e72407482f8f93208a3994161807b20de07b406c80af027604fc09b8fbb211e3d1c06f9148815f1cec0cf80d903da01ec16180af029e3d1c0b381831f7610943a6c19f01b21c9c419876b087f14f40e4442581b201ac01e84732111053e07b819f01b207b403d82c3007245ec391883f0e161d343b9814f002604b4117847907d21094265908b00ca10fa39dc19f01b207b403d82c30eb63eec09d875102ce02be3ae917504e6172c3c1878110662104393873b00d601cc057803d083e46fa3aec08105120a2c8bc8fee887f1d7421f87230b9620fc8b3475d80d600f48ef90888ea304ec07b819f00f6054c3af875d1066210439387510eee1cec035807323d608bc057803d083a172c8df475b81b207b403d82c301be1d6c09f8137211e3d1c8a4c18322920a24139878110821e4c17683b116f716340ef475b81ee067c06c81ed00f60b0c3ad917504e6172c3c187810f0e20cc42087f70e4e1d4439d876322f647740358073025a02bc0a98f471fde00d420e847902ce43a48458021005e10e23adc0df01b201ec0408289051646ac7f78f4700aa45ec04f872302ce20fc3ad81528ec301ec5bd473987ca1ce480590051c5a3df403e8379034203dc3b091e8a24f01f4040827704ea07ac14491771fad1d8606c837900fa0b143af876110662074393878504ee09d40028289224e46747d35127a356482c7974bc581ee068406c837900fa0b145e2815502a2059c421902b239a04ec7d380df224d47360d080d906f20b148e2874d107e1c8c03e915d0fee1e1c9018276a24f04fc8da90289087210c0998755246e0e8a421c55110860e8a5e2c07d0ebe1d84419881d0ea21e148e28275027604dc1448fa723563cba39cc3e506861ce23dcc58d09511ce616787391bee3e2c7c380d900fa07b40d291db224e44d47b38777026e20cc786878323560a241394739859e01ec5e281a1059e40d471f8d8b23b603647d5913501be40fc09f813720a23cd40c18053235618e48da87390f72077c2c786df0662048a8dac1af0b06077239cd1cf03be1bec29b86f117761a3431143e5a39a0f941a1900b200a38b47be8ecf058a01f41bc80d9051a09d43c387f70e6e47d21f2d1cd236a47341f2807b03421ce480590051d9e0b141bc828d04ea490e3c088410f660e8a920c58303bd1ce60d0807b059e1ce472790351dc60de40f680f701a200dc13b87830f0220cc42087130ea21ddc39d8013026608d4057923f87d2109426585cb08f2419491ec065087d1ce6167807b0e722f161bc81ed04ee1e0c4198777224d1ce616781a11c7e3b648ed80d91f5644d409f90510f721ce40d785830e8303b40f1473983420b3c06c9135027e41448ed8fab006e16348298741059e068403d81df02ce1ce48fb84790a9a2f1492191e381da12a239cc5510a9602bc5e28739248620fc5e3872f05d6022a3dcc0f7059e068403d852707621d0482981af0b06478c2bb84cb074204cc8a987b48e8303dc16781a100f60e843da87b910661fdc3a887410266154405751cda03a417c7c990451cca3bac161807b03da036401b828d247a09ca8dfd089218e422a1f2d24107ca46d67be8f8b1d5e3e1c1678079051a46d21f2d24100f6068491f81a100f60b3c1f2903506f207b407b8b7b82aa1ec68df827687cb0b3c0d08b7b0762473406c83e51db200dc1d087b50f6220cc41f87270eee1e4403782330bea0bc28f1c479092a12648a7904b0ba641528e7c3d90a6e2e041b7837516322efc87d87a10f8e20f437886a10d8947360d0807b1c7e0de48f180f7239e05525bdc2cf034201ec92291cd16f603641f280f723b644d47d5813f20a2160c0ef816702a61d7442087b307412dee71f837916f5473616781a100f60ecc07b91cd1c7e3b647d580d9226a00dc09f90510b06077c0b381530eb620fc397808ca39b0b3c0d0807b06f24732922c53717762e2c9218bbd05d62b14316862305721a3436b86f0a487193437c86f2a48349041a18f7ca48301ec0d08343247f402c8028ecf058a0de407b828d02aa09d48dfd1bf0ec148f63c3923b8fee1cdc0475239a2ba48de3fb87b887cb0b3c0d091e307ca449a8e6d12702aa47343bd5235859e06841bc912707460f963bb88330f690f761f286d707b9)) (q (ReplayFast.packedGroup 6 0x65c391922f0e9a054a925c0530245491e0b69247249300f4810c4732041491e0cb80db027603dc03587230e5248bc3b6843f02a549161e386f706ed47ce0f5803b04e647cc035414f86be3e9c06d82c100ea3b3c146816b029e48b602081eb237b022c8de8272a45301f414581eb0efd47de2a8812c86bf02bc1af91f6a443044c278812ca41f0cfc09b913ea3ef404c76791f71fae06b41e282531c5a03b401b80d5051a076c0f1816701161ccc8c9806b205304fc81451f781aa0a341608173808207ac13991d10e6e05ca8fac3f907ee1a628afc2b122be18ac4e382eb13e5457e318862b1471456e0359133227d0d7e809835f1c5a036405781ad1afe456c8af91771e5d457e1e280df035a0e4c0ed816722bd45ce1d782e722cb1bec35c85610dd9457e01c80f5033e04dc03587230e4a451c897812b025a044418886ad064a0d1c3ce8798a2b70364160803b051607ac139878322e2464c3b8879300de08242fd82ee86bf02bc0d68d7f245a3cbc1af90128eb71dc43c1435f8582094c7eb828b03d6011413987830ee208242db9223204102be057875b06be3e2c81a905f03da0b2c1bc833f22bd1d8e0b7917486bf45943ad80af0ec60d7c822903f1f560cfc8ad88271c7d456e76c8fab07663e1c0b5917305860354020829122b51d8e057875b06be3e1c8b287631db105ce0b9808aa3e30ccc8f5c059023d2076392873101191d8e8228357067e01ec0d080f70ec638fc06a82c3226a04fc828881d04661de42c690ef0266132c28e481d867e035416181a100f603dc3b18e3f226a04dc79a803723ca07a47f085cb103a059c2e785d120aa412c24b91eb23df1ccc04651eba2a604cc8f3c4cb087947961168779225a43bc39591b7026611e4265806f002610741f4843720951d8e16182530ec63f821afc75b03da0b0c8b280af067e0d7c757828d04e6459e3c1919724010d7e0f682c306be09dc1398379051a3baa8b2c75b015e0cfc8b39164a3af04ec89f516780ea1d6c05791d71f0e38fc8b38fab067e209a8b3c2c301b2459a8e7d1c50e461c94917912f239e054a8edd1bf095145de029920ea2cf037c82281a100f6362c19f835701ee44d409b813f1e6a41440298183236a45dc82980c922ce00bc18f83610d7e1b0491e904b090247928ebc75b00ea02bc19f91d723b639944138fba8f6709dc8b887b2a3b707b4161833f24021dd43bc91710f6e09dc1bc8f670766066c1d051d783da0b0c19f91d71cca48043ba912d22e21cac139828923563d1c09b91c4a3af0cfc0f682c324021dd4896917104ee09cc1bc82891bee46ac06c81a522ba475609b8f0ca2eb03d43bd5165a0be3e2c81a82cb06f207b48afc27706bf1e0c8cb822c86af0d5c348835e978b08cc8b2842c8eb73df480e900520160de41658bc51d9e0a3406a827523a21cdc3ad88211c592f167be901d200a402c057833f00ea2f1471648438352210a388c1a30e211dfe160877ea2b701e48ad514b80f2452a8a2c07f23e1436616191ee908b06648a244e389c613923bdc2cb0ef509c603e827090830b148eb483f80fe479a41dc2cf23ed20ce23e915e90630664914482f80ca4882416c19923d5209e0cc91da904301e48fa481f859245d240ec05921b1054603d8150811f01e4047409380f2024a139c07d04e5054e03d815282ab01ec0aa408b80f2022a22cc07f08b1115e03f8456811b01e4046409180f2024213bc07d04ed116e03f845a84eb01f413a4819907620b23d2c83b0f491d6641d8758900720ec401471390661c4a3b8c8330ee11d2641987488fff20fc8ea470b907e1c2a3edc83f10311f1e41f87da8f8b1f1c3e247af8f8e1eba3d0c7c70f411e3e3e3878e8fd71ffc3f54815904e2052402c82710091c664228718901f211440747bb8f762082406c7bb10191fe63dd87f88f9b1eec3e647f78fee207a405c7f710151fb640e87ec8edb20743b6470f90821c3a3e4c8410f911dbe420876e8d0720c43414829905e1a0a38cc8290d05004e38c80128e2f1c5c00947138e26004a387c70f00251c2e3858012a38f035c8e3524386f20684165839ca27f03dc89f51a5835a4692883c085220d44260429108a20b1a6c88246d18d361b42150c0850541437e34d90dea17b019485e50c381d2430a86ac0ed21a9170e34e85c286731a7c19c433b8d3e0cea855c063215509060318240850f0214143427f810a09fa140c08505010a0e0428282a15f02148574285810a0a1221cc0650871027e040809e8b831a742e045c98d3a17222e2c69d0b89171e34e85c6866f1a7c19b433d8d3e0cf219ac69f06691b3634d86cc8d9f1a6c367415f8106057a0aec08302b9058e04181628877019421d443d80ca10f221bc065086d43ae1fd90eaa477014486e50a180c64282916c04b241f060c8bb517b8df61b7a3bfc77f04e51d1e06d819701ea0504393c169007245ec3928727108220cc3a3876b0226150c0e4520b8c6a1b7a903c1470391471e8e3806aa407377c0b78dc2a3d316bc01951df88e641228e7c53f022547363cf878d904e1e328b3c05302322094199833122cd471606c917aa37f11d4867517987b21b7c31a836f044d45de06f8081013e076c8648639070e0ad2814c58d2051432606f8081013e07740ed8639055e43228b9c2531fc1459e31c82b4a2b3) (ReplayFast.packedGroup 6 0x10dc1fe85389473065c3c1878522e2454c8a0876d2396054c0e484790a4e15342bc8e7d036a15dc265812c8e33038c38c49f3867e494a38cc9f30e3128ae93383ae93e7497c43cc1351bbd1c6604081b703da0b0438c827305120a2c92f8e1900aa027c23a818d0dae0e241c6877f10f227cc1758a390cf2128424e82e7145603342bd81b51cf91dfe31185a30b62089a38cc0db032e0b0403e87830f0a45c48cb91410eda472c8b1925f1bbe05a407a81c902a6153473e86eb0b9e39fa009c14f03da0b0400980d90e321dfc9428eba8eff03b43bf5285851a09cc8e8873710414a0e03580371dd149f60f6913d1df708b477cc33f075d1dfe38c8013029e02bc0d681ed0efe3be477481ad078a078c09f927c9df307b40d6877f01b20b0477481ad00fa0f140f181db02ce067c07b928300e61c8c8a3922f227a1ffc096815322c615442e78ef90dd63bea941c45324fb163477b524f81b207b4160881f04e645fc3c185f5249d1e1e2e5923d1de11dfe06c82c100fa0a3401b87868e331c647d980e30efd49e629392828eff1c64057807d0582053c0f6801301b249e409b8f2100a6067c07b813f1f921dfc0da8fcb24fa0cfc90087750ef244b489d917121de46dc13981330512154404f928382ce054a93ecd6700ce02bc93e818908ea1b7c931833304b51dfe07b819f00a603640f682c100fa1dfc19f92010eea1de4896913b22e243bc8db8273026611e414484cb013e059c0a985270aa23f2c940c5810aed1dfe6b3808101b249f40c4877f05163e8c199915924c70f1c36483768eff067c0f682c100fa207c139877f22fe45c41d891cb24c6030c1d7527d80a603640f682c1013e492c1448fa304e600ec3c052798e32004c0a780af24f23ecc929833f24f949fe2398fbea4fb495c7d183331ace492c0c4847524f5492e199924aa4f7491436f52798e32004c92b8fa300aa053c0f682c100fa3c8407a91c500721c8c392913d23421c2c897822d22c609cc13b859f0d560a241bd82b702ce49de071809e8e33004c0a780af0e3249dc033825ea4ef037c0d683c503c6076c0c19273826e04fc2c68f548f63125c86242b782220adc0894719835a1ec438c9272a19303648e2806b007a3d2a38cc05524ae07b4160807d1b2e45dc8648f4102ce1c62939c7b11fda495e06c82c1051647ca3d8c0df035a07b416083c503c6076c0b38183030e05c48af87b10e4644f4116833f0df61b7c414c69f0d360dda3d8c0df03b6060c8e28d5724ad05c60f682c100fa05c41458f290e3303d48e280390e461c9489e91a10e1644bc116916304ee167c08881130d560dec15bd1ad096205ce38c879882e303640f682c123e609cc794878323264712009c14f058202bc00981731d76381c14680d502e105ce0b980d51b86488c7778ee903da0b0412987b11d8609cc02487830ee216dc1044173835a07b4160807d1052370c146881f04e61dfc8bf878322e247441d891970e6e08b415b833f02e6396c70c8333033e0ddc8e5863f1cfe1b8c07686af03c61634365482981ca20a49399275809e436a939c2c10f623ba40b98fec905303940f682c104a646943d8816704e6474439b90db006a01340458e9910523b0a009c01300ea381a009c013015e06b43bb8d3522ee377c72d80df035a0f14938c1e324df1634936c1391cf549ae1d786b924cf0b9c3764a318ba241e24e3c78104e5004e0a780af002603545188ebb1b86271c1298ee8938f03540f682c105661ec41398783232e08b419f8ee9078a46948be89c69463004c0678a3124be381a518c0af1462499a934c6451cfd46fe8df81e0a4af496492b52679a6a396c1e281ad019e076c0f18187237d497e02590daa4bb365c36f85cf24ab1b8c84252038d721bb2518c04b019e436a009c14f058202bc51880131d76381c146817182e6497a009c1ed058201f40b88dc3051a207c13985cb0f0647448a9819f01ee04b48db84cb085211e4739923d07d20fcc00980431cd50ade6e19203056e377a0b8d17d24aa49741298ee9051a07b41608170a4cb0b9c930c497019949760f682c124ba0ec43d882730f06465c116833f24c2271e0d689c703221b749288620a4c307b43d8917f234a07b492e82c105d605c613991d10e6e05c292ec07d24521dfc1468ec2a4ab07b4160828904e6474439b82b304a605c67a08ee902e20ade01f808a85670adc36e82b29463053c057925524c2359c7038a31148a062492f828b138e18ac36f86e30c4128c60f68289103e45fc92e926503120ad431686370bda28c2932c639056a0e2c925526183da01f40d680df2356060c144877f0762076a92ac14f24aa4984703517f858245fc1395261a4c23c82931c4790c7e03341738fcca4c320a492fcfa324bb094c7d9482983da0b04145882904e549560a780af0eee495472d525980aa037c1578187013d49566ef80df078a4954144828b1c32015404f818724b1496e31586dea4b334d406f81ad24af078c8af917aa4ab0f140f682c104e634d406f81ad03b6078c0c388291c32457c867482983da0b044145253a4021d4c89f525185ce0eba414c0450f0105c60b88f408fd71fac4145247a28e44fa1afc3b1075d053e1af8fa701b6053c71692471d9e0a340b5803701161ccc8c9919ca49f464c039524da32601aa3a6c0f70276))) (q (q (ReplayFast.packedGroup 6 0x14c06d82c30c7e027c0c4847308ea41d401e806b0e4644f492e91628c7f365c0f6807d05860a240b8827322fe207c8b891cb0c7e495226cd19503910ade2399074829f1d1c7a04055815e01540a7900b1f1640d4771807b056e3eb40cb80d309b2393c09d80370dc91e06069881c89b33b8c80582c91f163eb40b580d3069e094c7f4434f851e48b215bd03503da3e2c1648ee31b1e06b41e284d91c9e034401b82b71e76067c864813f20d22dec0b381850b3e0a241478fe900b20d3c83182c908a201bc391913d24fa458c05e80c3016e419215bc137056d1dc68c9874922a64884036459f806e03448de42b782de03d401b80d103da01ec164806b0e461c9489e91a10e1644bc900916304e609dc355859f051e0dec15b44d9a06a07b41648ee304a646947f4816700820a3c13991d10e6e024a0a7c055015e037c161877101b6053c7c38eaf03da0a341398783232613646fb80372339136606d8f8703da0b0c757828d04e6094c7b980410f01053e0a784d91db204ec01b816b01b61d3640e806a8a9f0c4c1be44d9858607b426c8037104113663a38e990276495c76183330586036c03d819701ee10a401e8eef0e8e3a6409d92571d8601646a3854f02ce1d34039845308963bdc778848907e643cc21b811f082a136407d85bd0d31153e02c8122885304ec0f6806b0e46451c89e87ff0e1620b48b1847907d2132c2148786829f036c2a78ed91c7e05ac129814f00823f82824d1ad03f60df20a7c2c304a63f840f48291029d153e2a790e303da036c1619049239e370a824c03503da036c1619049239f0a340b5827323a21cdc04850e383da0b0c4108dc3058607b441081351d320134824d0e303da036c161828b245209cc1d8878321b6465c05b80b51df248022a7c1ed0586153c01a90bf01ee01ec06d8dc3051a05ac51c82728a9f07b406d82c31042370c87181ed0586153a410c0db02d60a348de477181be0b0c02a80af0ee23e1c7578f6703da0a3406a827323a21cdc82488211bed412612991a51ee6059c916477181be015405780131db23eac3b88e3f209241461e281ad027e460c82850498ee238fc06a803700d61c8c8a383c5035a067c07b812d01da078c2c6858720a2133c829477181aa0b0c12991a51fc2059c0f482910082053e04587330e6e1dc48cb87972455037e7be814f20090156057807500aa402c7c590351c9e037c8248faca2ef0c943cd915f8f7e0ed2824c13b01ae065c82490c980f61b9607b86e4a09300f482446e5859207b40358723228e44f43ff870b025a48fc8b140dfa06a363c3728f3b026e00e406f5055825a43bc38b40df878a037c0d682c9010241540388723227a49f48b180c320c94156228904988e6418a158c0df23b5015603a80af00aa40146c58f871c7e0b0c03d80d905623cd40cf80f70dca3eac09d90c91fc20ccc02980d90586457c39187250e56451c3ff87c90f2e04b48bb81e70022001482a822708e616d48248451081541566c5828902e20bbc33486e320a945de2658479227a08bc2e58429209648f486383e9209200f4385515fa3b2477a864c13b03d2477401d88450e461c943878479228e44f41f4812d045e132c21385cb247a412a372c1ad22ed0ac67c380f500720ac47d5819702d205048e742b181c63e1c07a80d900f60b0c04081ad078a067c09b91c50e46451c91787ff025a132c1589055090a414c2c383e524f20782158c47905ce033403286eb20961204829417185620abc36f405581c6492c03a80af072649ec06d80551bee4a1478680530276066492b90c91ee60a24199809f02ce06242398f97007a457c035405581c649ec92580af0dca015409d8170a193036c0f682c100fa09cc40f878322e2172c8c99153239601ac0398479000600f420f84732122479c416417181c611cc23a924f00a60a2404f8167032e209c19f818924ae05c419980db22be49148ec8d9f0dbd05c606d8ff10e9a476202ac13b02e20154071924f0512027c0b384730e9a43221e3c3c70dbd16fe93e8722869f0ccc08f802d01fa03ec11385bd0b7e1a6436f834f24c54a1e2298072a50b07b416081410072471492b87230e4a3dcc8d0912f00aa09cc13b82892312027c0b380f3022105c692b817102d23ca28afc0db03da0b043918729227a1db411681c7067e0ec41bb924522be1a6c36f527ba49607b41608075015e0e4c0098d5f1bee3d9c0d683c503b645dc0b38f0d007204dc0799257238a1c8c39291a1225e09dc8c48110a1ff0b0c2e7866921fe08ba3a2d1470e89492e0a78f7ca0d7134c09950658b9e1744835926520c944de3ff9136a3a71ebc34149c7805a089a38cc4c502251b9607180af029e004c38c89c71a6a014c06d819703da0b0403e91d3027a39ec37291b7225a47441168273067e0a24145809f1c32062493d46e581ee34d49428e190666492c0b3818908ea1b7c931833f24021dd43bc913b21de054c09985510dca39f2942c47903da0b0403e828b103e09cc8bf85cb0f0618fc73f86eb1cfa120473990c71cd610e402483e90e25474e057814f00261c644e380f71a6a036c0f682c100fa27cc8e98167031228e4139828b1c3249ee23a833324f5474e057814f00261c644e3924b04b5271e02990da8a9f0a2c4e3454d8a9e153409691d302a5499e2c084db0aee) (ReplayFast.packedGroup 6 0x93c0298fe103d200ec8ee915b0e461c94394833f068a0d048a3922f0e161dbc3b6812d096a05cc0a983af036a06b48298fab0a9607220b9c167013e0a241038209064e166c0b9443f87860b647c3854d1db205bc21f454d9f0e0f0c16c854d087f00e403587290eda1c8c91780f5033e456c0a9833f075e06b421f8faa8a9b03841e1816702d23eb47d54429841609d41cd90451f0e0b3c0d091f888471a34366441f862e0cd21cdc20b002638fc15bc255207d082e13a801314720e6c10582b71d5e00dc16481ed00d61c8c8d0922c856f082c7c780e105b20b241e1824f1ee6477415b8723032a49f215bc2d9059201f48f991dd05121c8c18787ff24fa3e840da8f9e8417067c105841f056e4a0c39287311dd23ecc01b8eee883f082c15b82d905920f240d6927d0e464a0a15bc2d907860adc12781ed0592107c139842900fa108c39187290ffe49f43b681b51f4643142a68ffa88530b2403e803b051e3aec07b84288847477403580371d850ade1e182d9035a46f2105c423059201f415b87230ffe07b48d0827305121ca43b6913d24020cfc1058fb30b7e1c9c7a045bf85b20384029809f02ce071c1d8830f075e06d437c882484170adc391913d24020cfc164916303da468413982890e521db439287c90ede44bc03e87ff245e451c07082d907860c3c1d7824f036a1be441285bf00722ab40b3816904163e8a556c0f502a61c9c8fb8fca84170a2404f80570c62172407a81ed0b9e082c08882050e4e2ab43268fcc841705a41058fbe904b20940c481670c621b7c6b38dab0a9b072407b854c8b7f173c3398f58856f4774035803d056e093c2398ff088470b6416483c9035a16fc8ee806b084600e47f690632376060c6ab4423a3ba06b41e480e101020b6477d807308f20334032824f08963fca1cdca3904ea004c2118f93245648fc815839b0e4540ae8158eaea48b161c0f1523f9472108c009827524563abc16481ed083e48b6139828f1ee6093c7c7522b9f2648ac0cd8f6707361c8c8ee806b1ee600e48dd81831e190e6e16481ed227a4684900839b04ed103e1e786de841700ec2db845104160434207522b9f260b248fc51e78d721bec2b086f0a18b3b0c0b58fa29e53479c77447639d861d8c7944423947209d421180129ddf05ac046441f859201f43c191712326465c8e5806b00e6458c23c803d006e107c2e58eef218a3bc2910c62b0c451c9e07a8726a3cf1d8c7a044238592067c89a834320de03dc21191a5849e3fba211c2c9226a0d0c0f6807d007647743919147227a1ffc385812d22c611e41f484cb0846172c91e908a947309d400991a5147246727d0c4850ce63e8251cc0ef147143261e183ae9473432451c8e5aa3bf05ac1a7824f1c3128e61e180f705b20b240f6807d239e381c8ef8a3904e60a2418789f3075e06d473e8711090a19cc73f51dfa39e05b470350c9a192473c164825523ce477a907c5a30b81479e0b58fb2a3bf0d3c1288feca3b7189c8e8c64d0c41432692f90c89df70b240f6807d22d6465c77d51cf835a0f2416c91bd93e60eba8d2c0132016467687c8df6a32b20c43aa912d2401449e1ea8f8ea1f309547c7500b84ea402c00950699f163eea805c2c903da402c83482c903da0de413b8783232e095491992008e8f465c3a350eda0de07b43bd80f51e81432612a8ee8a0d30954837502d85fa2912805ce651f170de413b878322a61ce27bec1a1032e3eea13ac0131efa01547168f8b1d9e09d480580d10e9b00dc3a646758cee19d436f502b806e01aa805c16702d63e9c075900a84eb01547168f8b1d9e03448028f7d203a41a47be900500aa38b47c58ecf01a200dc009806b02d63e9c0758167203a06841bc82cb01a201ec391922f234243e43ff827704ea003c14481550a4e4324871830f0ce640b4242902b035e439e2c381e0a1c70ec41ea92332485432623c80eb018e0b6c81684852056161c87681e11faf1bf43774f8b802601547168f7d200a3e2c7d380d71fae41a480e82d92492035c0cb91c700d60ec43918729228e48bc3b681c901ee20b48eb81530a960cfc8159075836a0eba834d0690e4601ac00180050ef541a61bc82cb245e468482c800f04ed3f5e06b80e102ce05a48dd8f2f1fae014c04f828905560ab48f982cb059a40748168d7f0dc61b7a7c5cf8b2025418e1e482d901c24964154830f0c62408637c86de9f17408404080551c5a40147be80131f16060c79780f50072418c391807120d21dec80e82d9035a20bc2259022a0d307ac832c24f1fad418e7be80f507aa40148a3922f20b2407416c81ad241e0eba82cc37903420542810c1671f17004c0708f7d200a01547c5901d20170f247d6c1ad03b53e2e71691bb1fae00ec07082cb06f2449c3c1919300e21144810405580aa404a79dc2d9036a4872771c6310dbd393e0da814e8eb707ac139875b0411363e08d812301f60cd26a3c64f0199015612a801380aa004c82c4821890244aa3c3c2c9103e458c144912d013e1cac01a80708e8f0cfc900473783921b9604687310ed1004e02a8013207d18fe8fa8414829f0b9c87340df8b46188a057c7490e65004e02a8f8f01be07b416180af051a09cc8e8873701aa004c0b58090815f01547c780551dd2004c06f8055015e01d472d813b032e053c07192571fda)) (q (ReplayFast.packedGroup 6 0x106c3378195035e41bc16481ed00fa0de491987612105106e1648773027e423c2c681df02ce060c20d466f81d607b40ed81e302ce163407b813f1aad16fe16481ed07921d8a2cfc0eb079206b40f186fb03b6059c16c813f1dd216fc840859f0b060ebc14486bb061e19bc376476387aa1d8c83747878552363a050c87901d60f5405081ad24e6078a158c137027e3d52050c3d501d60b240f6878703b602840b38081049e0ac23c3c195035e04dc16481ed00fa3d1c3c38f568ec303dc3b040a1955a03ac0ed81e3105e059c2c685871abe3d1c7ab8f4f034212040504aad81d6031c16d81db03c6059c2c68587155a357e07a81451aaf1dec8474aad9e8e3d647ab81a1090a028243cc1371e81106e127841a8e7303dc09b877b1e8d082e02a80450026082c39c8e071cb637dc16481971086399409e8e7b10f20f0c69a82c903da01f423a8aad2256173c51c8e7e955b34d423c8a391cfe12142418e7d1ce606d49334a3985b203bc339830f0dc628c615586de93e71bec2544879a3be370a421c1ed05920de413b87850f6e03dc1a1877b0376490a412c8791c0d1ce602a801321f21ce4410c0e70f011ece7e18fcb0ba2068c410473984a20b2412a873901ce497a3c1cef7069e3fe23c0c04d21b51ce68a487388417015416481ed008a004c075820b22fa37dc3c08783059207b403e8195035a06bc7328e7d0f0f0de407b83430ec3210c3b0420b81d607b43c38df71bbe1ecc0b3820b079206b493847b39cb60f5493781de8f0f43e4075878702ce095487682d9079206b40f186fb0b0e497c0c8838f21a20ebc33986bb0dd91e1e07582550f0e076c0d6925f07351e1e1e4902d07351e0e0ed81670306370c1a78e19049e396a3c0c3c91cca1d8e1bc87b321c51ce6774834f1fd91c2e12a8df685630ac420dceeb069e3fba158c77b0ec603d41a78e9880ab011402a8e2d056204ec7d343d387fe0ff434c42b180aa38b46bf804500260ac40688ecf026e0f4c79742b1a026004c02280551c5a04dc79780eb07aa0ac4767841b02ce1c2c80e81ad2052078a385c2cb069e419220dc3d52052077a158c3d51afe09d68d58183055a0aac86781de81c30e3419a40a180fa0b2c1bc91a2808b004c13a80e1019e02940228d8b1f0e028471f80d701a23eac76c870b2356060c23a82ab05520ac48df8fe1035a106a385cf870e163f84127903e8e173cd401c808103d2106c16c81ad105e412c22585d100e21916898822e883707a482283db86861ce43a9822c830f474c1be40a180260adc022c0e10146029413a8013008a035c06880a11abe3d9c75781871e1a0f4e8d5818308ea0aac86782b103bd061e0408039030e0b641e481ad105e49f47cc872300e211142398f96830f3e4c1a180f324021d4c09540a181c2011406880d7014a09d400980a11d7619148e78eea8143038402280d70142028c05280cf04ea004c0c383db08363ecc23a8d6705b20f0c1278fa301ee00ec1e984278312209220dc3c90e4d0f6e0c380e1008a035c13a81ed014a004c83481ed2356060c14482ad055609cc3c1919724020cfc103923320dd081e1ea81df1052433a0c3c0e1008a09d4009818701ae028405180a5239e3c847d9803901ea0b641e19253067e0ebc06482070e460f6c038420783da451c89e870b025a458c1f484cb084e172c10343d385b20f0c1e983db88a249fa1e9c1ed00e21e1c39185cb228e1c2c93e812d07d203242658427040f48f47e1418781c2011406b827503da028405281871f763c841bc80f5007209dc3c19193232e1c4c1f4807122c6106c2e5859b1f85061e07080450142029413a8013030e3d0407a8039040e41ba158c3db07a61b7a103c1ed06f209dc3c19193232e1c4c038916307d2106c2e5859b20f1061e052820701ea00e432291a507aa07b405080a3014a061c00e8057211211440388723228e44f4385812d22c60fac26585cb0876422a0c3cd9b019e11d41588781030e209636f8677013a0c3a3c0c0a5019e027c14484730eb616dc84442b19b36032c17982f9013e061c158464583da3e2a2cdc4890871081e1038f46808b004c8ce80e104ea004c805859b008a191472d80f705b20f0c0f680a3014a27cc1d780c9036a39f42a69153232e04b48b184cb09a6172c21e8e728e4f06b48b04645819e0294051825508ea191403080811e760b640f6908301ee494c19f83af01921c9c3c182730512291418781890df216fa393d153232e04b48b184cb09a6172c21e90788c8b0efc1e585bf9b2e1b7a022c0450b37166c6e180d3239e381a2cdc255239e10fe77480d31f65011621f8ddf1cb6028c05091cf1c0e03d40f682d90786093c70c9195008a0cfc1d780c9036a39f42a691530e2604b41f484cb09a610dc739454d814e02940678783103609cc144830f0cce19cc934443fa39e095405080a7014a033c1288fed05b207b407b8f41008a10fc3c1881b04e60a24522818d077e0c3c33386730c8a421221fc1ed232e1c4c8b183e90b9643045184429867e459a1cdd06f03da3ca21a2c255041739948ba8dde840f0d0c92940e184ea004c105839b0852038481f41738cae1bb2070c3c305b23e1c21f80e11db200dc035915b067e05cc3c083af035a3eaa0b9c3c302ce05ac7d580eb1f59038679a80f7033e0f0c16c807b01c2) (q (ReplayFast.packedGroup 6 0x3f2e07b873c9f932ab42334fc380fe11f43ff41a9859e06a48b54fbf81aa036c6d84fbb836205727d9c0eb1f5b06b40664fab81d606bc0664fa7892e10f27d1c2d505363e860f8827e9f3f06b416c8f9d87920eba7accf5919993e5e2fe85f919213e4e2f985f70bde322a7c5ccf70a7e33227c3c53f19f531d629f8c749efb06b48b981e29ee716642dc4f6780ba18fa7acc53f19f11dce3b990a49c331acc70c42b1856210aa7abc13f1d353d5603284e88bab125c37643ff89b60ffc37685d508713d3e29584569e8f17741204f35a2823cbe39a808c82a3067c07b81509e53047c0c84e198a323862790d24d0e653bee31a85c09def034401b854d02ce023238cc0470e313bbe04282df01993bae315861e9d9f113c2628ecf00d93ba607980f71d093b3e8d481129d770f141d74eaf8e1e1c9273fc6fb0dd9386638086ca8ebb0b04176875d2385381e24185cd085936ae26d849508792676247899c9b3706c416f83ae9b2f0c343e04d8b813a064a6bfcf3b07cd359e1ba90de9abf085c19a4d578e061b7a556c4b70a69048e07c815c823b048c00c811c94731a6c37f8ee294630b8415049a78c4e1b7a4cec3fb0871262e37f86de92ff0ca433f85b892d71e8419249578d2a171a487c6c109d521e638383090cf1210e1c2821f06791c1638286de904b0e1436f481f88ca14e23f8c7ab061a43ea3f7c5a30c391ede0eb83e08f5f119429947618b4e00ca39cc70706120f9a385c8370d8919ee34e920a8cdf1c1c36f452d8a5a0c9a308c5a70b4a00ca296c67b0d890e061c086fb0e72262a1c0c739131618444bf855b0e160e0439c898b0c2225fc2ad852d0fe21ebc03d807d0cde1d84379470b8e72262c308897f0ab6212403b870a8f671a3c299466f8a5a1fbc40a866e8a5b14b439c84a113151e1e32c86570f0b129c06647838cb203323b9d1b9076d073e0ea81cf019914b639c898b0a5a212403b83810c2225fc385c4650a6e1dcc299452d80f601fc2a4855b0ac225fc4b584b30a590e0638583810d1e14cc4bf86118a7e255a1c0c99d00f601fc03e86f10dda0e4c31d8611102e1ebc1c0470b933a1c2c37886ed09261dee17386648e171a8435c86af12d6269c4ab84f30d8a20dc3d488110e151dce34786f103621bb4173865d0ec7128c066470b80fe01f4309867f0e16243a3b0c39307030e04487474786260e0a39cc54312ad1c9e17e83de8e1701ec03e83828cdf01fc03e863b0c9a18444ce45bf8fae45a4896916b001608ba2cfc07f08fe1ffa2b4c3f3086d153607690e6887f0fbc2258429885a109e904806e874706bc076921a873b134c41990f10265022e0ba808a873700f406c845100dd0d3e2d4861c868b0b141d991b7246e0e7215bc03d088a10b4158d20900d909de16d8673091a199213ac56904e712dc299420b8c7211da0e0c0ff02b906fe1d9819b238d06e60d283430255037e25b85570a65028607c81ab02ee0572034c62901bd01560ae8161020214ca022c28b03d645fa009c013008a015480282b71c7e01a409d8faa80d340fc15b8e3f07aa01a40508d8b01a209d476c40a1856e38fc7c3806903723b6401b807b033e03dc0df80a120a24112050c2cf014106fe0f4824f1fc106e61ea80eb00f646ac39382a9208a3f840cf82cf03d200ec07b80a186864792034c2b71c7e04dc79a4055808a004c02a80a1019e06e406b806901a206fc75d8fb31ece0d3c02984751ace0b243b98fbb05b20f0c1278fa30382062436f8677061e0a24371881f0b9e3f320e0c09f051211cc3ad85b71f7d06fe0df81c11dd2081e8d5818300a60aac3c341c190f206fe0df8eaf038247520dfc3d503da06fc0e080f7027e3bdc2c681e303be06b40b3877b1dd5070616481ed2356060c14482ad055609cc2148206837f07b4158858d03c6077c0d681670e7106e6009919d0416028402a8045002609dc0dc8e5b0142033c3c041b9819e095470380d3037e06e40e08dc300a611d412a8d35027a210c73d8e6505b20f0c213847514e2027c2c58a3084ef209412a80cf21b6012c21f420b84ee082c8be8e5a84ef082c7c7820b0142033c02a804500260d142c68277079206b40f142779cb64374025839a8417004c38580a10146033c02a81ed008a004c1ea820b22fa09dc16c81ad0a9a1d1c1d7420b87aa0e8c2c681e303be06b410543a384aa49b41d14277859207b413b8e64874709546ef4345a10204e47a0420b82ce0d12050c045041602841d1813b1ecd0e8e050820b00aa011400983a30b3e04ec0cf82c903da01f46b38fcb1f660f0c3d985bf1f9a12142e7912a8b7f0b640778673061e0a2431c881f1472172c86384768b3f067c09d81b50b3e04fc7e4848b036a1bac7e6848324ce3f0a2d8c09d031d0e8e050804500aa0e8c105441b8b6247a21d1cf7d0746106a2cfc2d91f660f0c77d43a383da0b2413bc37904ee1e143db83430745106e09d8fba869f04dc09d8f208143082c02a82c9008a004c05081371e1a449c1a780eb019206b40d78f931f3e04fc20d8f9d1f421ee21a7c34f1f1d106e164807d034a0d0c8cc434f81d6076c0b38183049e3abc1a78f728143004c075820b00aa0b240f68045014216fc20d81ad03b6078c0c181850b1a167c07581ad03b6060c0b3813f049e1e0a20dc013008a015410580a10b7e) (ReplayFast.packedGroup 6 0x19844bfc3ad0ec5230e461897f136e042c545497f820e043450648c393a2293c0848b469127212c431810d10a1221e46188870216224a461c109020e2332402c6530fcf1adc376467d8d821a622dcc4070fce132433e86810b72230c19347e78fce1fa440287a112fd3a8635d83a520c5353625b8533133a13aa580c6dd0daa46ba518c1ad1ddd26361ba882492ef168c0348a310c3925ae232847692b316842e0494b8d8213824a3c63d0b3a1832486c38f0c72027415c49099c4a403c2229010920f3ffc809860b203123fe3588824900f25ac40348f9861a0c9244bc77f0451215e04080850c6e088c15d477f8102021417e821705650e6610b833c84530e643bf890910f608a2322c64500dd1dfe2a1890687331dfc42b839900261c24367887b11f2225c094884c91f3004c384887b11f2053486b8027002e046c2c68f0491f340b42a3894a8733215c1cc88f9205a261a47cc87b0a8222a242bc39910ae23d64c8854312c123c635b8b0091d30e4c37748d3870a0cd245ac2911da5226604380830a6d222e35786cc910b1ac4366485780261abc412c7030d991dfe42b83991202004c412870310f6222c0a6869b0efe22b2367c5190d9d209681688f48eff021c0408017010a020c7c08ea904d60a3c47f8f6f0c5620943bf4399910a0e6400988b51132151c4a78541205a252a44cc89b112a14fc81688989173189c81448b590f6253c437850d07121b0c0408027002e020c0c8811f0d3e22d44c6862b10a522d64a7808504d6410428f90050a7e25da432c6fd24150e661cc85430a7a21944a590050252251a455c21f0b85221645a88ab0a8e2212455c87b0a8622e2452c6270c41004e1ba8f290026229482988ad06de22ac42783150d4e22d4462c50d0216446a461c8050f3d229600983751e52020404288af060a24542fc82fd121a222610d82b2860b0e1c0408085060a41420d0c08101060642009c3751e52004c0d088e890f70e24040808320dd214e37e86de83430dbc0d08229911a151c48341a1918a0c4442c808101060e247fc81d7121242ec41b879b20d20c9a009c3751e520204042808306de004c1c48ff907aa0f140eb822910ae0684429485791f20e662a188f083430dbc1c48ff907aa0f140eb8229017a021c0408077010a00a442b8399034221ec14883431d8d21ee1a18ffc8343090412681a087330204042903105223b520d0c5cb03420e6443d8ed91da236dc8a280d91dae177476e866910d521ee2e58291008238d481a80d1087e40cc2ee903b0b3e21ac39185ff00dd21ae23f86470fee46da42bc36f07123fe41ea83c503ae08a41d880bd010e0204042802910ae3f747e78ebf1fc23f640d083990482093406a85cb1c1e45147ef85dd1fca19a42cf918a90af0a2400b8029044e1a741c491791ff108a614480870102005c042802904d6215c1bc908304523b0242bc26b0512021c00b808500523a9c7b68229844e01a447f88df10f626348d691192175004e1b78027002e046400983d5078a08a442b886b119e3c0a435c027002e04640408379119e3a4c1468f3690af0f441e283d5004e005c08c828901020214014886b1186215c0838d4d1d1a3cc414891791e4921ae013801702320204042808310a642144678e8d05223ccc7928343048a3caa429cea51efe3e0c1a182911eea09147b542298452222a294c30d235908a642680bb016207748f38129112d004e013801706de04641ba8f29010e021404188531116222442686a7062a21ac469826b06f22294034889f040a46b43cc87a10f3a20f41a390bb025208a444d88970026037c294889891a721340138017023202c404288cf1e2a04ec86d8dd290d7021c042808310d601a4452826b1e0204d47ae486b91120a2400b80290106089c44f82051dfe04d47ad4853804e005c1b781190512021c04080850052020c759826b10d63c0c7af8ea1026a21ec4298069044e21cc1028ea290d70dbc013801702323acc135808106f2053475a83c3077a256443588d292b33f9c2a3895890d70534013801702323acc1358289010e02040428029205621ac0348107044e25ec1028f1102d63a227afc28d051e05d47af824f1eb53c0e04080831d0a0a341478f03049e3bfa842c081010a3b440b78f30a1070a3c1458ede9fcf021c04280830a7214dc34986250dfa1bac1f14ea78102020c147828b1d4d3b06760828d1fcd42061358eb2a05b021c041855b0a6d3ace042902d1d6605ac0b78f149d6740b404080851d1a05a4759502ba0562292837c1d7031d3f3e7ee83431f9d41a60828190919f41a44678853021a2192467c109020e233a834c84d1112042c44a4f299e5222a42a389609e530e240408027002e020c1b78f289edb020404280831d463dac1468f6ca0cb0acc46050638dfa1bc27b0c38b1ec1414e31c8ff1870e02040428ff0a0a318cc15c504b84d60e0c307903f902a1eb2816c081010a020c7528f5d02ea3c0221fc47b087d40ae0a68980a053021c04291d09fe30bf415c4f61842e0aea75acff11e3605bc75a4f058102020c7b08ea902ea3c12805c69f1049401604380830a753fee34f91169ff30204041818e8d9f1acc3674ff38ac2164a7f8c16902d63a4a75ec16f1d7914ee25b856b0a753fbe899812a9fdb07f40ff86989f9b11fc1f785d30865))))) (q (q (q (ReplayFast.packedGroup 6 0x18d48414dcd89b247724d2c025004200544d28415023e046c34e86350b16445a4d2c5810b1a04ec7e049938886395a4c7c4431cd9257e0a487fb131e40ac2fb8988923f20dc3cd911290d314fc434485189e2218a3acc0651e163c7c0c587591d2d13760a484dd00c201946ee8f53018a02cc2298f510b021fec4c784a90bee3d6c4c444dd889613723a6c16b0e991d660b5884a89bb13743ac8e190ff51d660308de3088e01846f0858100c214946f044dd80c2378c26e87fb1e02148c6f044dd80c2161c6e6813d0b02378209ec13d09a2219a0a4c0610af23f7c3fd87590292378428d80611bc2018c6e88de300ca3774012801509ba110c2e88ddb082a3bfc42848bf917e26920a4c7590af21fec7ef806500c205242928e749093070c48f47598af23f920a4c7fb12be05222bfc63b00ca018c2e685e510ea070c43c891e82933f7c0a4857f0ff614943ac47fd888639c23acc061004247c470d457f8ff63f7c03085251cb905267ef87fb1092257c2bf87fd10721d640a489930ba2220443a85fd0d8a21c43508efe9093080c7ef80c50166018c03084a9109219cc12d50898b42170a4c9c06300c2149471748499126031405984a90406018c03090890cee09743fd8525109122fe2fb85fd1325212603088490dbe111c69b484980c601942f28061079e0cc418088bf0a1e17dc7418e2f1092247c24182d1033207a40e2912a917f080c03289a5117e10842e189710d261a34273508980c6080c842c06104b5420e0108015023e3fec08d506f80f645b2834c59f0e45418e3ee8774a0a701fc4225035859e47e27efcfdf205703140598f5b09513f7e06280c101660194225845320563f7c6d28fc50952224c814502b8ff604ec44085f710e919be7fe88c70cdd40a6463866f03c517a63cd832a8bcb17a434685e49ffb030405981e29fcf01947ee4fe58ff6257a7eec4531fb93f7e3fd85249fbb112c83d4fd988a2112c8394fcf801a10ca7e5c189013d3d9633a825e8247030409140af82ea02ba756cead1eca05bc75c4ead82ea05a4756446f8a6211bc0c54fb780ca04dc78f4f8388ca18724afc50f0a06257a7c0c1e91da53d6e35b8f5a8fa701fc3e94de587de115a4ccc19f1f952396060802102c922fe45f88e5040a26626d8cdb11b9a36b40b58dca9b633e046d8816f1bc93e060ba81691b5d02be04680af02253dfe38e90fa9eeb0db43f54429802200142144f6d8c5e17024a6c06112993d7e381837511153d7635a836b10493cd631b86de9e670c448bb42b787d60ada794c06500c23a0c2e98e749e033c0479489650a2224a2794c4fb09fe24c2780c86d10be13dc4334e018d5e3802705c7c908111fee35787fb1c031bdc3654dd9827a39724a6c8f7129a362e09a8dd6929b23dc0308dfe923b008400a811b071a047a47bc13b026e3c6246dc2350ea604ca450c8db222e2282477cf3502a523ae44986de91ab04ec7db48c7818202cc0f1838903b9224e06280b30c6212a242dc373023d21462a189548ff71fec7804801871e362a3fdc8010ff61fac1b686af131a0dcc276806500c60184010801510a2224c0e188d5118e047c79488eb10b6042c7af8de30dd617a2463c06300c2008400a8135023e3742449c6af0fd6263440087fb06e6018c0308021002a231c449891f023e3ca479988eb80ca01840108015023e3ca408585d11bb9224e3f583730d5e2634463836d100221443fd806500c6018401080150bd2047c794810b1bc63744375885b80c2008400a811f1e52042c1a18dd890a323dc0e188ea90031fec06080b30d5e1fac4c681e306da0314032806300c237ec70285d1100223ec7ad84a890031abc3f5836d018202cc4c681e30ff6018470580651c0a018c6fd85d106e613b41a18e010dd617a47af47fb8fd60db4357898d06e613b403180611eda2004436885b10aa1fec428480189da1fac1b986af131a0db47b68801112624c44768f5d119123363cd83269003018c03088cd129a23bc48e87fb8afe0c443fd88010f361f1419283bb04063dbe174825a9edb1abc4c68f6c91271fac1b980c101661abc4c681e30a3a224c7b6cf2902763dae2a1886c9127008400a811f0182019422584511f8e3c7c7de856b026e224c239816503153d7e4c48875123e236c47d895503863d76188810b0afe0c9c18687fc9eb7019403186530bd13cde77f84149e67042c6e84f2b90ea3bfc4384887910e224a794c863129a070c48e4f1180ca018472c813b1f613c1643a885f0842219a4abc95706693c0e031831706b93c06436854310c53bfe03280631dbb16842f347eb8d5e441226ac6a90fd6135276cc2c30b7d3b4e161912a8e1b1c341174ed183d23b1e168822e83eb07d421c4ec1892e10e2312c5a90c4905ce37c81729d7f03d40b781529d4f1aec377452f8a5e0592752c19f01ee04ca751c1a7236d337e201869897630b2411a49b785ae0a7c0fb828093070694099427588ba09d2091c17f024525be0c7819301f205924b6c96d22ca479c35186a712de25b4350902d096e1584556916501be124c8f381b105ce13ac032876292df0b9c4b7853f175625744ad89b7198d25be1738bbd19ea260c4c289b692db1bec35186a50d4e1a845d8896d12de337c7518cd50ab61bc437683ab136d3a8e352853f1945293e4078798936f) (ReplayFast.packedGroup 6 0x15fc6ee806100ca19bc70280631c5619dc84186711cf2173c03280630bca19e44c488750e0e212233bc677210515fe76c8893018a02cc254806500c6018424084431c5219bc0d384d30ba2380c4af8e4b0ce617943fe857f1311257e2e882c301b616fc219800d00223b4a26ec74d0246257c032806109ba377c2c68e049bbf018445fc4430b1a380a26ec74d0246019403084dd1326396226ecddf0e9a048c4af814900ca018476c88bf1cd213746ee491d8b16456226ec06500c2162c48e8dc108ea1b7c26e8fca923b162c0ce80d300862474061806500c2008c31c862b08d60a047398e3d08fa0b248a5828d1bb70a3c726824f1c2d22fe091874d00c222fc2218dda917f377c091895f029215240108015023e0ccc2e883730a4225242e288bf1ea3019403186bd0bcd3b660308021002a1a7c08f8d269bbf1d34091806500c6018471584431c511d36228874c9ba30d0c41344d98276136403549a58e4601aa472c58d11251d360328123089641cc4af8d9d018a02cc47284a911261d3409d866f1f791d360328063203e030c060874d11021b1c4c6836d10aa0d0c1d7908691cb0194091844b20e6257c7a48021002a16347de813b0e9a216c440474d8bee17fc2fe887510fa21c4207c62f12b1048e091895f029215240128021002a26940a4874d089623921ebc3d7081d2396030848100c637442348ddf07de174441987d10fba115c293852b11ca372a4d2cdcd082a3d4c08f86c9066614844a485c292eb09ac851494980ca1a4c34684ea8e9b257c0a4874d0b163d4c032858d1e3e01840328ddd0276035c0d385790a92030423484731d2e00dc4a48f0b00aa059c39b4949827626923a6c12312be05242a4874c8eb304ec78f474d80c201943a68ddd08e611c47e08025002a10544a486df0a4a1b1c77f851d118e353478f88e502761d624a4c6c90a491d3629286c91ea5048e7e0895f02920314059806500c60184238846908e63b6479f8ee70e9a12a44a481231ec9252603290790a923e3429b852b1292150c4ba432b8fd21e84195474d80c2019472c80d10b1a162c7888fb10dbe048c3a68f8c9db301844af81490896375c7a88ed892c714dc29589629db301842348e5b08e63f0406280b309520fbc03081a700c6389424080c10042174441987d10fba115c293852b1bde048c0af867502ee391c7df8ed89ea3162c7a94e579cae396422790729caf11242208e569bc71a9436249a581ae1d324afc9a50896257a4f9c45320cd257e0a4895f134a27cc7ee854900ca3f9c09f813b1ea236947e28de31fca433a7f3c9a50292257c4f98fdd0a923d547f38ff5899e219a7f3c0651ea236946f186fb0dbe3f9623889a09fbf036416187ff0e7a1c8c001806a9fbb112c2a48f551e02031405984a90cce01940318021002a3d448339025134203640d382c308d211cc84c8ef300fe11f47e1803722461cbc046829102ce43a47fa49f39fce26960328061134a257c0a485491eaa27cc780806500c601847288e751c5e12040d384430ba239b423484731cf6371441980d51db127ce0a4806500c23f7c73a8d370a9227cc6f184431fba39b27efc1490a9227cc6f1902b1f823f76238917a9bc71b5c85d859293e7019403089f292d31c2436f83d10b25257e032806112be25a44f9cddd088e37824b4c95f089601942298f5092bf05244af806512d23f7436b8549018a02cc12790bb0b2612a4339844b00ca018c4d0846908a63fd47e29025213a426424282d120a525a636b85491eaa0314059806500c227cc85d8593095219cc4b48e751c0a133c2be896492d3018c03285e50a923d5403084471c5e3ca4269896893e7019403089a59cb2111c72e495f829215247aa80c501660194030895f1fce396472e8d2f088219d472b84a908e2433c09e8dfe92bf05244af86d3018a02cc33a89f293431144229909292bf01944af8fc11fca112c6d2844f1b39257e2a486df12be164c449495f8dbe030c05983d50cea161631c830e8293378c225814889bb008400a838b1fbd0f3e0f6912a829313744af81491bc626942c2806500c6161c868907b204a3f146d280d702760664228909308e21b7c1e79067058647e484686eb0cf2179484e85cf0cd226821e7c065079e093c7fa803b00ca018c81280c3016601ac3918725227a1dbc826830f0ce642742e78ed0a09b07a4144829d041241342f890e38592458a868c4531bc541f606180c11b4f0ef41d749a58b0a019484d907d1b4e113c84a8593217626922c2c06508961614229909aa18b06948fc50bb8042005419881850231422e0ae8df48f271dbc3c94de3829201940308de32116423e4c78e749f9702cc00a8fcaa117378c815c06500c2111c2268e689fef0ebc7314fe580ca018469b8d33088234c26f1c95f09ba05246f185851ea53f7e1c781189f8f0e1c15e4fc1804a005434e84149bc701940308e81088e39da4d2c4710dbd05264af84dd00ca01840128015029216042c58e770886378c737491d923a1b7a0a4c95f09ba052422280650b0216342c58fc71b4e04ec48e88630dbe101c7e0414992be052426e858113493f0631a88709b9b009400a8635082926960128015134a162c6f1858d1f8126964d280650042005406b844b20fa066408f811b0666059c6e68ff69ea7009400a8de3882a)) (q (ReplayFast.packedGroup 6 0x8ac095413d8246018415784731b7600fc07983f11bfe04f40cc884909961ccc8a9812c87e30abc05780610b1a161c72e8f551cbe1334433413d80c20abc0578dff027a219c72e84d30b02397a157c44b015d0a863fd851a83cb134c43341b9834e0446269812c815f019408880af1fb204440918065015e04dc01c80c1004211cc77380d100d61c94398808d02ce05bc0ae8f8c815f02bc088806505420fc44f983f1037202bc0918111055e01940f242af80ca13542348453026e0364060806500c640941579099058647141e287230e4a1cc477b84b5213513562298ef2896b069c7e143f183723f041a080ae837302bc088806503720d044d043d785d60eea1bdc1d706de221a1a0c0c5016623942c6866f09510abe06c806500c6409484682c321890a8615781b905410abe1ea80c3016618c42c242a5849e170a150c3d5018202cc15281db071e0a82152c0c50166433c33a84a885430f5406180b3061e19d425088c683cb11cc4d041b980ca3f0411140af8222048c05781e500ca00e475c80d1037247bc0328eb901a204147db82a4837301940b381b91d590796032845108e63ef20dcc021018205720a8c0c301820eba0a4c19901ae1362057c1990222048c0a080d70072031405981b9112612a40a4815103ca02bc15042a580724932150c14101ae00e403286df0cea19c4228806b0e461c9439888491dc23bd477682c308d2167c77840af820a019434e8fc11b3a35140c980f302ea02bc203889c83cb031405984a911260194239846d03ca088e2288d9c83cb050406b803900ca1b7c33883d705a21144848906900d5054608880650246018c80881511d9a11cc228901e82a3019403180f31afa224c0a080d7007205d4424873322a61dc441690250996146c36486de8293044422881490222048c0a080d70072019403181511d9a3c84424415182920444091814101ae00e4032806b0e4a1cc442481e51dda11a40a841e58186018c030802304fe0a8414e825a82a3050406b803900ca01ac3918725228e44f439888491de23b5c079882d1062114c164895f22c60d047e184b507e213520a4c0c5016606e425488930222048c0a080d7007201940618063002a008c239846d029201ac3918725228e48bc89e912f03ca0abc04f838d030209fc1138fd91342170412784ed0b2a114480f8f9520c2424482380f3105a0b0c0a8837b1f86458c08984ad09a9079606b80650186008c11183010ce609fc0f282a507ae167c228909087af114484b42a585a20b24827422380c642120f2c06500c6408c8018fd5204e01fc166847f108906e608881230282035c01c81b9249a1daa0dcc5790222048c0a080d70182019401081c902ce06e40ae8eac837305a40b3814100ca0304010847308da11d40a481b902be037c0f28d9d219a247484a8ff5212507962368065089e07943448da50b0214ca0f2c0b3002a11d4236809f020a43342998697110e218c19d8407044621c20dcc0651aba3e5448e844f1f3505260598167002a027c0b4814101ae00e4060806500c6008415282af02ba3e647b88f851f2a3dec1f691dd01e6257c392411180ca018409180c3016634cc72c80f30292079473a85891c0a04d40cc812d22a61dac08881b901a6036c6e08e4d123a11d41eb82ab09420c3a0dcc57900c201940cc81351a6607240dc8175123a3702088c06100ca048c72c81490b1238140cc80f3026a04b43aa879721de1d3c03080651c0a031405988930952199c0888851007e011c6e084731cd12146398806100ca03cc0318e2b109237042398e6908da21447398e3d07da257a428c0b3002a027c144806300ca0184715829f1c9a0b0c06d82ee909305d44244111a25e1cc403080651c0a04d407980631c56041406180150046059c40088511b8211cc2368e691ce6011c1f6811112be01fc38b83231c7a07a41408e17241e089a4afc07d03da1c3a428c03f1093034c046458980ca018469985891ffa231c1ec88ea8e6f18c42e1458980ca01840f2858d1ce90796030806509da04e44248503098a1424734895f03ca0184032813909da0304010885110ce21b46fa84e90aae057a0f2cdcd00c2019469987370dbe0f640f285890e023d544b8473780c20194060802107a21cdc845806100ca03cc096874f225e1cc44c484731b812626079803f02de024c088828906460e424afc84900ca01842628e691b9a140c09c80f3020a030c011816708e6370401f898912be37d40c8819f071e04b413f874f1c7a1cc4046809301aa376a4c4c06100ca37040828e050326034c0dc495f89da01840328d3302f61b7c1ec895f0a923d54433495f818202cc03280611cee16240f1485180c2019409c8e0502d2212a424c13910c51ff601f816f02251d263a4875e8cef030401086768e6f018403280c10042067c6fa867782f605720dcc06100ca066407980631c56030c060867703921dac8a9883103720cfc6d38e628cef030403280610042059c0b4908a89bb05d439b414982920184032812309ba381409a867700c2019472c874d11021b1c250887d0bea17ec795474d8bee17fc43a8f5b10f919de030806510a239d22bfc03f01a602ba26ec06100ca161c2c68e77099e39d20a4c4cb00ca0184780851d1ce9048e06280b300ca01840a481230e9a137425488931db2) (q (ReplayFast.packedGroup 6 0x3ac61028cdf86220c92200c40119bd3a0e31d88789d03124c0664e7b847e179a2d9c4030b6524c601289309ceb0c448d84e6f8d721a624f9c38713e517a62f486c49cdb121c2334e698bf217ec64b4e6786d20d5a728c3871601392e1ca87729c8f1bdc4aa4e41804a250248cc0251231184e2ce86128e8f1ea40a587469c5f00bc00e811e9c3714f46164e13847e0d626fdc69b0e021b7a6fcc4b90065377e8e486c49bb71bec3f34dcd8dfa1bb26e2c49305c237122f5c6b70bd50ac631d82b09b8b0a1c01884669b7714142848c8092e30bf44b849458a0e25122f4c5e9106d369e25d86989b2f12ec4874d5d9b2e0eea6abc53f19c9262e34d898a990f1a1436f4bb186060af2580c69b1aad28063a381fb2359184e40c88130c2527ce17e82bc923f247c85249a1835603324c9c5f719f9263e01288c89313086c2e449778436170a4b8c21b0579259e012888e92cb0094492496383ee0b7414349558d5e1bc2277c5030a0a13bc63849458a0613bc4fc48eb8356078226fc2ff05790ffe26f83fe87e3034c1f848e581ae481a1cec1a707390f6e16783da81bb020406e47fd81ea1ff2468c0412301231e22589a0917f1b744bb48a18bde3e5a44ec2d91f65224e37d8ff2811700fc0454271859609c2420c0db108120fe23d883e910f0b348cd4849807e2122440c0d91f7d21d61728f468a9b06bc2a6484386de210a423c6fd108d1fbe31487ee829f06cc0a748578716215a367c7010d9d201637c880490db1bdc888486985ba42ba433c5d30851218e24c82e10199215624a84db0ad121461c98b0090971b3436585e30bc2125426d8569048a1712423c3a51d4d0ac61c98ea6800f001c000800d0561211635c8fd69063006401784148e9b1a542f347178b4618a42e14713827640d2386c0d9085119de34b835c8ceb0f147be442f87d610ba338c28b215910a6214870c8cdf07b45d844e18d7212dc2b584e08b3f15ac55645918df61bc22c5c5f90be6303a09ec13d1d7a3da22c4ca090a8226ca2c2c5fb0bea17fc68a457b940a17cc500452f8bda17ec2fc8c928a4732347c98c86829f040429740dd80c203740a744dd8ea604c226cc5ad006513561f990bc896b07dc88343418c5616bc231861c83cb07bc120412380f603dc0cf9138822713d427d8501197502be2e98ec6804b02bc2258024811f163434d8524804b00940898123011e02bc03081e5026a22fc1a0441d8d121a14275434186821074291434180c21a6c1a084431c051076292869b0d921fec2a4889312923d4425a41e5804a044c057841d03ca14943fd84d50a92252226acf51112621d42e085f110e107960f28522883b009408980af00c21d34440851910ce16042698419888639ba012c113011e02bc091841d083204dc01244cd8a6a119a012cfc1004a005420a8dcd099a12d42d08eff1ea21b1c29044cd8d92162c29244b580c6018425a85d1068237ea25ac9550216042445041e583ca1fea20cc08f0226106436380af004a005420a88631dfe3c1428c8f6a8833044c0128015082a1484292841910c51076089841d0af2149420e85790af61fea20ec123026a044c04780af004a0054436841d0d8e146479b8f04883b048c09a886d0226048c09a852110c6009400a841508331ae42b08eff1a9a21a21f8c03f09b90dee3ba822e855f160429385768543066406d873c8537162c36f422b867e366a089c2af022504f60ba81691d61044e0898447015d044e09180f3015e018409e81131c120664115841d08f604b473d874f08d21cc47368047109211b46e2422b827a01840918105022638240318e2f011e02bc115833f0686399c2218e6d08e637140ba884b20fa064a115c84703320184079885504564534069829b1b8908ae03180611c5e0b0c1688e511d0619cc43e836d0bfe2202089c13d00c234dc04780af018a02cc11584a902261c1c1e888ea822703140598123015e04f411584a91126018c0308e2f01e6023c06081e102ce0a846e2803f0226132c1bd874f0eaa1cc4896808d01aa39443398e831e52093c7688e1a86f7018469b812d033e37e433b90208227018405780c10166048c09e822b03c203141508dc500f200fc0b384a9112634dc0318e2f01e6030c01181131d020f9429386f90dbe05ec1c78df904fe067c75f8e410ebe45040f691530e2e10640964113824600fc07980af09a606e44b2874f225e150c08942a180c20a6e239898e845701842c38f5503ca3a0209ec0611a6e023c0578123018202cc09a8e09027a39b411581e303b616442c38f551d02134c4a2810b080e23444b38635222d08ae1ec83d106f623aa09ec0af00c2048c04781351c12018469b80c1016611a42388e7b027a161c8678f551d0225a426981db02f6258c6fc413d88e2031406080b30279023e0918061011e08ac09b81391cb908ae030808f024604dc082894d1a5e0d0209ed0290951023e03082af015e264c0918061055e03cc0318e251a5e02bc06280b308e636ec01f84691cb611ec1f7813d095208ac6ff808f0e9e0a840cf8def0cee3d92047c07900c6018471280c300461f74398870f12be11640f48e370c12384c14082890536023c06a8e4685430abc0308123015e04f4079812d0996134426982a11cb908ae01f807901e6066442480d30e661cbc8a987130ffe) (ReplayFast.packedGroup 6 0x20c0438538918f231c84751ab89ce45fc27251a986b609141b051a588fa14ac6f25163863a458a8d1c68f0d22040a811c62f0826408a2d3c6bf047e3e5211bc6950d1a0d6a100c5a7042208dc10045db8bb61a628c5c38903ae064a7fac6bf0bcd25167fa89448427169c10985c2a20b06ac0b2504d8326063c07c91eaa05f016c08f4feb835a062a112c6c12099085611282149fc70e340c9818f022a3f8a149c26b05252ab62ab8aac9b1723dc6c58dfe949f293c3074fe985160ed26d3c6bd1b4d3f8e04180329fc321a48824b078a862c1a7edc6d703253b0e7618fe9051a3f8245ad02f116a3f6a772c08723153b6e36b86789d8b3b1481b8ee5051e3faa762cec505160a4476d4ec59d8a0a347f14b2d863a19f256acb2b0a7e2cb2569cad30a862b52814c68f205144162f2910521d544e60ac91388cfb12dc33e4fe7a20a3f9a4a5c5251295468616a827ea33b09ac1be519b80ba17028ccc1f1050946560d88164a3170fd40195167a2ce2f942848bf0a2cf14148b34de1a2da3c8c09d8de0a30303cc096516d826a04dc7044ff59fea143c8b6471d8e3a0c9210ac38d042945fe24a8438a2f3134c4cc4cd7862e19f2257c4af19ae32c28bbc1570a6945b65c88b970a0a2e8210ac215197645b28bac2d70bc545ce1609144a2db045419b4ee19dc230da407c80f0c1d459e2878bdea2c71b046d351618c46194413f4ffd8b861a542d285a706763fe608a80329fbb2b742828ad699770c6418d8032863b0c7418f80328a2314444fb851318b11446286850513f9141e2838fdd0a2232ea625c6c109760c7c34c49459ffa2eb2281c945184e30dc2818c4a928b3fe42848505183913de4a284f6a2b3055c29c514b8a7e301207dc0fb01fa1a628a0c0b90192078a4bbc5a30c5a25da89cc4bf0a692d9e5a7854316cd44be10d82ba943720bc2f34a058a02284227aca1b140a142c27a8c70a24f333c51e84f519c5446629f8c78940f142428a8a06a22f009c33a5111a22214242798c64a223326c27e8c56a20f11ac36f51058d7a178a50dcca5142613fc6314a05940a13c450d50f98bde17e45b848b3804a22ca878cb11040a2dca876c20304ad43a61f9843aa1cf097c93a8258a1af17c4690473986de1ce25a5c53f1695434629f8b5aa18b158440250bb8a7e2d7233ac017023e06820eac7010ac207548f345b9821616e20eac5190d9e164c0ea8674a15f14842c947878df61e1c37644af895e12cc652509d8946126c06644d98d7a1a642d584d89957150c6554ef18e0e3bc2403c8071ee5426e107821d0065340e68185431985426637c8653100a3cec33c47c78f8e1cba84bc5730dd93e6631884769e031a9c78042fb8cb20bec7cc80cc9a0b23fc682509599d614fc65c509395ea14fc57450918136064a846c543197d422e188810b064d421e2a18cac938f01644e348ff86ea23fa1ddc2eb077542163df83d6a10714f483ec54315cd1306018802d098141e62cc860ea007150c80150698a8641a2277c54309dd41ce2a18b4aa0e315bc22e8536a0d314f46545067892215da830c06524c1416e1b987ea89f7014c08f44f789ee315427d89f6942b285463384f513f93e167c28cb68a231444631484b8b42212a829c6b70ddd413625c8698942b13c42858a1489ef13dc2888a06a08f1b3486b86b30a3940ae2a484eaa05312dc7ca50278c5e17221ddc1c307754096028825aa04708842e445078a0e3f72810c5050a1214344fe501f8a1e32d27a3c53f0a862ed2676cced1e8d400e29e8c568a0f141c2858c849ffb2f242818ba09ff330b42878c169feb2e942848b969fe7150c29f8c3c9fbb28bc502850314252d562e98ed2968b02c405f84a890bf2d145aa853d168513e6012885e89df14f465741139fba13bc27c8a13022632927eecff51fe63f727facc9d197613f462c4ff389e614246334fe7886e17925a2cb5516893f9680a8e5d20b63d0c83882cf068604dc06c92309fbb32142788cd8944b289429f8a129fb324c42a189649faf167431e860e9fab06b40c64fcb8bfe2cf259fcb750bfe2cfa7e0cb390bfe2d9227cc51309f2143c4fc4fbf816202ec0f18ff89cdb39b423b4fb785aa0a027d9c6d50ddd3ec634e862f20413e6e12286cc9f33074c1f14f978d7e08fc2d085e29f2b179c2f18f93892e10da552c7bf07752a3e55285430a8a2a3a552ccb70a8e2a927becf7d1f0b150c29e8cac9efb3c8465b4eb98dee3ae268bcd170bf217fc6444d179a2e17f464a4f7b85d608147994f718c7619e27b5c31122353da62d382110b8516b611c85ad04013d562a08b429ea70dd41848258994f2e8c29e8ba49513329c29e85411511329e6538545150d3b1e1748ec69c37386c6154f47996214f465d4f37995214f46594f2b8a7e310266bc4ad19ad2a5e2a38a969e531fdc3eb4f218a7e150c6744a978a7e150c54b4f0580ba1052780c31110561c2a676c5430a7e33b25aac53f0a862d5277bc6850d0e178277ac4d31d39202e40587d694bb150c52e4ef38a8a32ea3b0c5c90b86104c3b04ef186120f7a776c54516893b9e35f835c9cf7168435f8e7a9dc3150c6254d0d8a86343276cc10b13612aa62a18aa89ceb39d48524a718a8629c2526c54314993b3637f86b49d8f06dc1dd4ebd8616485235ac6b506da1b3275cc6af0dd9)))) (q (q (ReplayFast.packedGroup 6 0x2142f2824504920acc4608711109e182c437cdb71c1e0a4471a484f9b9239541488e1e8e23021c04080851b863b0c71f42718d6e16a44f441c5838a09c443786b70e221bac42748b786f2398a437c0831bea021c948485d8a6e261a427c0831bea021471e8e6306f2245a388c0851c7a021c7398e790bc2182c2d489ac84e31fac0428e3d010223fc1b9836d04e2092412287111c9a0acc70b828b109d09c62e580831bea021471e80bd0176005c0148e2b03da438c3ba917110ba385c113828904e121760428e3d03da020c6fa80811b8202f405d828f04e309c47fb471181760db41b980851c7a02c40408249048a39341598e17051622b409488b71c321c440f18e04838b02f405d80b100524b9497387eb132e0dd41b9836d048238ac2e78e79038a1c4470284a103c51c460138017026a047c6ee41c5810a38f40f682c90176020c6fa80811b82021c73980b107b621742508e6303c621bc3758e051cee07140b5847d0e21265e4cb89370bda24fa4cbc5f10bea265a973c99b0be2250a948c5372522261a972c9a9132a02f405d8029127617ec4d18ecd048223f47158e5906ea0d0c7fb47618c6a1d82971c031005e0c82535d2e314d6150c53352e38a8a151c5f852e1985a15145364aa995522a4a96fc5450a862a2a96ed2dd0a8214fc53352dd94d215662a38bee88bb11742ac8532a5b702140438068856b0e2c10b82b4a40715ac90150f981ca49d25b4d0f916d217cc5b552d981e6069c09652d78a62438296ad1fd0bc54b4e079812ea5a307a411852cf83ae164a966c73110914b2e0d29180a59315cc0b952c78a8e29fa962c05124494b0e34e9224a5831a7434d8cc3199e17ec6314a559526042c52a52bf8a0a143451652bd85f2196433c4a178a1a285a95dc6bf06c14ae6189826b07054ade31685a90c3d384e313864d1c25473e3178e138dee4ab433c4b2d86de3bc250ec4db21d527f611f865b0b521adc2f149f18dfa0e1c1d2872693c30c5c70949c5938a289c4f089f1145923a631d88e893e317ec4fe49e98cb617824f0c631126221bc8e749c58b4218d42e08a0b2112080c2098411126221bc8e88a2d0d3a4ad410f89c5139e287451786f711fe1ad44f889e105d627a47994a1d90de24c48108e750a7e278450e8b2d0b4d27a61ca89e89f8f086c31b8fc6a56b086c31b85c290971bdc4258eb8a2c7458c0194fab89323eaa959c65b1d714ac635c85750de14abe36e818ea3c347848ee52ad9d723cec43652ab8c6a172220fc365083d4aa6325834ea54f021417091c4a0db41b42e8900ca54b0b3c1194bc58ba20b3c5e248678906219a951c0d100dd4a8633284990de14a7e1708286a53b122421e529ba1460e543d34f638dfa36ec3784eb781da164a755ceab02de05a475b4eab9d5605d47b14f23a5363a5a787ce9b1e1e05ac791529b9e3e05ac7854dd98276376294cc0f70259054e07b8152a52f0e240c752959fda09fa949c1b100a9397e2958e5ea52339dc2958e72a51f3fb488451e1a3c20bb2946c03700d90dfe18a837ea51704ec09a8dd49b9704ec6e55289a2761da23aec1eb05161d721bdc2c906f548a67478e8924523a32942c1351d214a0e1c7862d1bf529ce55189b9038629ca93fca7f0bf62aca93ec04d023d49ee07281e2a4f3123c1fd923ca4e7173c768877d101a180a938c5bf085a494e006801122553ca62e684331e52190a43cc62f10f1257e314925286f7257c1bd526f8ab614d2466c10b1199108e1b9821f24de0cd436e86d70846170a937c6910d2a1b3436a85c28b5716ac21a85e6a4db1a5c34884e4a4d318ac580464f890e193c30e519f894a467a931c38524c5499e1c2821f24c70d8c20f526180ba3b9292ec56b04e53b0e131828f1d851c36161870c9887310c2a18c2ea2ab06ac04180ed22a9470e0d5815c81230fbc23d807f033e1d0c8e587e322e21cc422b91c3029a024292cc1a7099e460292bc0e900c206d490d525588f60fbc21548e581ea065c0a941ff850609fc0ff861c8afb15f40ce88e49d9f00e476743c1879a0f0436f506b834e41aa929c5a30c3d493e3268678a46348c43df524d8c9a187a876c2e921d9492e113825aa4930364037523f8042005408f52338a7a24c27b7cf6f0769235646a8e5ea4631ea4916c31306fd48ae2a18930a42b1ae403284b70ad613aa905c7c5026a0eda781c6bb1e05482603186950d1a0d72757ceaf00dd481e37c8ea6a3ef0c541ca8346a3e7019403186bf23df3fd434a8360a3d33fb41434971870e25c28f2c13523c92a5e04e820a8e730e1439c4a89952e2a226e2c6191b8903760da80dc91a30354468496b8c5625aa045c0d30115255637b8954842718dc109477182721dc2435c07f10d50d160cd8344a1fb09b487e471180f61c42425c6b11095109e002801108f6112c213842aa3cb06648c04d5d8ef21ca40358005045d266603d89988607357487d42f586060bd406651df8b5610da4aac6af0dda0b9c4aa4d5f8716357a8eac6fb0b25474e13b86f2a3a318bc8e7d09911e147261c586de8e171a9438551c581da469a8dfc1ad145546f60ec8dbaa3770c4c083911a8f07195c3c151b988ba14ca7d5c2db1f5536ee1d483a7019922ae2d088aa996f36ec62f850f196d46c67a181371cb92ec604a8bb0a35f02040438476a11f) (ReplayFast.packedGroup 6 0x3dd41378f5f017a02c400b83af084604640ed88cf010e020403b808303463a147868f071e163bf406880370596066c225847b23d9108e0138081002e020c21148619b963bf2426cf910ba23de2137c081004e005c041826f0847108c3acc11f0315108e7af80bb0162078c38086b510ee38042c18e4684df3d7c05d80b103b6233c00b80270232021c040808304de206c8a4844b10c2108c225891b017a020401481bb1d0e3c64068803706da10fc2e585d104823c4a137c017004e0464426842304de223222bc6ab068e17443ac442386ea23da137c0bd01763dd41d781a306f209ba0d1c0851d66068c78a426f81023ad478d81a382762132048c087010201dc042808320023de4765901d20363f4c0f580d1006e03dc22583ef1d5d010604880410d6a3b343808b4480830104457888908464b6c04289ad135223040d1891704d6244446c862f115a094c91185c883470104457888911824b6c4d6891704d6115c13782450345115e0408085049a115a46cc4231352010496d89ad017e02f40428665135e18f446c904e915f108c048804125b602fc05e8085115e3d7418482fd135a26a448b8665135e2304135863d1c8a413c12588d98ba2401a457c8d9008202444578423116e0c0446089a925b626b4042824304a2244447ec26b122d23660208091115e108c45b862f0b862346349908f038922de45788b1935226bc2fa8942915f02f40588081010a1ad476686d50dae44bc18748ad9ffe174481e4423812239ec02040918082024421185a1115a4ad411448ad8b4202f405d83af256a02f405888f1061d108e048804125b602f404080850052090445b88d91276208c4b8824f11fa108c4888921051e22b445788d11161248670b85d11c19244671e85d11c4123f64118085122223f4490899f117609ac1ca8e3892e3010404888b7017a00a412087eb135238942e88e58927708a446cc0410c6e024496d80bf017a02ec040808512e24ad410d83010d1a0aec33286d7075e1bba45bc081010a236431b8971256a086c12a868d05761b5c36688b691b3094412a80bd016208a4187862f0b861a343d188b7817a02ec1d7802904822404491891713520e54836486f8d2a171240dcead1e45108e6e085d11b69024604880411112208a15cc6350b8509be040808504db21bc1368db3051636e2136c28d051e3842048c04125b6021c040808501060ae440d8423120226b44918917116e0e546f88e391b7a3994724826d04d609bc06a809091a322dc1ca85d11c4d108e020881b084522de04280831c7a22dc6fa44d78b421ac42f38f9b2111108e4368e470fd6380435792db017e02f4013802908460c8446882451dba1994317858109ae16f48d744d78d3a1a6426b851c91a302f4014825b048222f631a9088916b094c2e142b9810202141148637070e0ae2444c081010a2222440c0131101010640d804091330bf41144877817a02ec1d74823817a02ec11483ae8e9b1a443a6481b8162005c86d480785163a3a3f9ce890b6e3a52324c7072015115e12388b4838b261c29f89608083071402084571eea4b9a22bcf751351071602081c5017a00a41208087010a115c3f98e211c5a201c719847b07de17341668649132a267c40d91db22d2268c2fd842c8fe7174447e87f30ba22654043802b002e021449d8415088617ec71d8e6b1ce20b2423d83ef0c163ca222bc08700ee00ac00b80850106115c2e88995135238043f5893b082a110c2fd8e3b1cd637cc4d182c903da11ec339819f06ea208c89547f3825221da22bc0bd005209043f98e310dd6021471080831bd2389c1bc819f01ee115c015801710ba110c20a8e2890bb14fc4934457810e38b41f7847b010637a40aa87650fc6115a3f9c0831bd2067c0438e2d07de11ec269852b0aaa09c43f948079c42182c719460d82d60722138c7dd08ad068e0428e368083172c0e286b704e2068c478860d10ba266c4d689af0bf6201c1ac804111031bf41148727870e1c9a020c99b0082248a1acc23f0bce1a541ac480784e226b44cd86b70b96004c4918041047e47ba020c917010e020403b80850106240418883951b7a39946f88e3908f60fbc07b826f085a1f4438780430082201a009c369002521767238e0111e202c4427c58121a5183647886b70c1a1fac1b988d911c617ec465460d933626b4473860d0efe0dbc4f082288c1b26bc2fd85cb1246213c1b2860c909f020c48b8087010201dc0428901072a36f47328df11c7211ec1f780f704d609bc21688c10fa2085c38780411c29183618b80bd016208fc6af830f04bd068e13881a30fd626b404380851c6e396c306860b1cc118360d180871cb6020c6f787eb0dd6226472f89868347068c306836b0025208e05d8081104636e48c188809047035406991831bf91c4645e89ab04d62452306c0bd01760db41d741a384e2172c0e28087010201dc0428083133626b42cc87110c761bac32989af0bf6213c6fb8dc31c7e183473e881103461204411885d1c5a0b240f6912b01aa19aa42ec0870102021412282491d864192427c271135a1c443758899130e172c040847b07de10b43e887d70e6244b442790e310ba14ac6e38e31048a092470e88d11ca5217604080831bd236bc12282491bce23446f6484f810e02140418deb1c8614ac42e47118102)) (q (ReplayFast.packedGroup 6 0x1c8c74484691d2a0e6c6d6887f84a63a42439ce9d0a623a12322c00100161912430c065003e198c1d1485d9eae47e23f8c2451d211ef62e983eb090610ca288c7f1245913ae90884ea812b0e3c04a81928a0f141c28890210a2a143c5054335866a1ef402c811a90b714342898cb2856b18cc18082b490af14fc4da484d9f6a04fc6ff481781ae463a407c1ab0a691e3e25b87ae8f131b04272477f8df24ac23acc56502e51c4638885cf0ba236a2388cd810b9a35f233ac1b30205015e02b92c28c4b26e4546810b14a1181e2c080ed07a206bc0f1453b81d21e02220c4c5088227da22bc5b718b5109e18988cc8847402c1c4811c8787400c62c426f98ba14fc63b41e18a7e400c63941c59c0222e43268e131d7215242c087fa81770c241304041a5b6260200fc01f04de010448a85ff1209007e00f826f0176071209ec26b00ef0bac94d401f803e04f403b8857008209bc96d83c30be607841acc6351155078604080830316228c4cf90811175007e03b801e827b09bc02081e104de01dc02080810106007c0c58359084617e444f813d10e5108e0408083003e062c43f813d114d0f0e04080830316229c3888eb286b301044ae85f912a509be03b826e827b007c36180810106143409e902d200a147a182d0a5221e428a14ac081010a3d8209ec13d1e1d02ee03b8081004e005c041832301761d64133426f8102020c00f818b04cf099c2a385450942253a133c8950a86128444d40bb864601dc02080bb0bfe099c0408027002e020c3ac42679122151c49340bb80ee0c8c0408027002e020c08f895d0316151c453407780ee02ec1338077008217fc42e892e838b010447185ff119502ee0e280bb016212840f1842703b9071605d80b1038a078c25080770082078405d80b1038a076c1c681e30d3e07d631a917a838b07d431881c500ee01040f0c1e10bf2099e4c2853f12b907d644b81c506c61a7c03b804120160f043838357047e07842f785f9134507864bd853f12a50716933889680ef01dc05d80b1205a077203bd02d0106021c29c86970d1e02ec01380b103c60e2433a877f04520d8c1d2835a803f007c040802b004e005c014811b1fc6047a020c07711ea010400b802b0052009c0fa80770d6223fc0e281e10d9a01dc05881c5002e02ec47f81e30102020c0c5802710b5078636b8fbe838b02fc0158041086e01dc04380830a762a22091c28f051a3c9a03bc041017e00ac03b8e19086d024631c90b680ef40b40e2404180ee0244132804100ee024409189a91246499c973404180ee0244091826513524b9c0208077024602441d8826504ce264448b8365062e357c46089a900ce02ec05880850b6a4b6c10f89ad04c2038413582e9116e22a40f082950cce06f41e1844b1f51099e03b8041024602441d8826506ca019c133821f04c2128445b4267824626a44cd85ed094226ba132c3650fd5024603b809120b6245a048c077112e024482d89228123048c05e8029048201dc02080bb0162020c1d883af04ca416c4808395109a099c441826f01221744094813b12e63ee48f381e284df01dc05d80b10102020c10f8333133617b44d784a103c6062c75a88a884cf02f403b83b1024600a4120804100ce02c412e825f042e0c3c25088f484cb02f403b83b1024600a4120804100ce02c44d4837304ba097c10b830f0dfe222a091c07720b6172c03b804100ce0204042891704de240409185e5024a099411488c11046248c1ca8297135a09ac1338ed4852f021c042862484cf00dc0688087010a411421f904284cb020404282171abe092415941258d221a542f041238082019c03b826f01020214091838b042e0492091c901122e02f405880870102021404182291182208c49183950ca626bc18782eb1f1240c482e8edf20be099c132847b07de034401b812284df245c1b28317047e357c2f28ff504be0974460863b0b2a16a41748203135a068e149826b101e1e2203bc041034601dc137892306d20a5c35f83a506b10a5e02081a3060a2304473807704de248c48b831306d2019c00b80291352108c18482610406089c96d8879135a18ec2ce826b074a412c3078ef11026205c1c4830d0f1e22a4194816f052d108e02081a311610c1603b8041034609bc491836900ce020417e83051f8e097c4d7899b047e17b44d4426f84de128402081a311e90f0e01b86072546203439642958b3a020404282951dae1e242e6880e84df0ec403b80410346019c05f80bd016202144d7826f11820c3c17583c3135217b44cd92db135a199431e88fd20750f0e00b80290d7e08fc76e924a84df01040d189af076201dc137899b0bda26a411f88d11fe909be31b821b1112422445b41258c720aea08cc26b253503de040808520a101de02081a311ce24041888067010e020403b8027002e220c43088a90232041c88987990f3a2234440826f078a049479f8e911e8203dc211426f8726021c040808311ee09bc40d8eb308ae0f0c8a4819f027645cc78b488d802e009c08c80bb01620ddc0ed8d8a90c301040d18901110602ec05e842712460ddc4308917075e0e5409d8fae90c3240444180bb0162078c43b812923ce25ca213c389222d0496043808100ee020c7c78ea91f1a0494211c12907de034401b844b084e3aba137c067026e21820d1c0bb004e) (q (ReplayFast.packedGroup 6 0x154474982ed1d3a06bc389c7131d0d15460d681b1036a3a1c7748e9d105a11f426592791d310bb623e899d1d31008e0ca802305da3a1c11881ab035e06b46d68e851d3a3a4c3dd807b1d3e3a4412482451d1e3a2406c82c5007615448f6848108fa3a5c74c85dd13391546228844b1d2a3a5c2ee90c685db25c409d8023922e008c0f2c0db01b23a1c1188dac80473a4412680231d260b146d681e50e561e5c4b98e9d232622341228e89132a48bc8a3880712463a7c74381ab0aa23ba417681b905163a5c8558e8c804726548a3888d032a06c40888ee91d2e201c0968e9f004621d22a8c195035606b44c38e851dd23a4c1cb8395025a01ec0aa855122d504460ca81b1036a3ba40888e9c932b1c8c4b881e5922e223406380d900e647742258e891d2e07942ee88071d3d22363f8888c932301c4228844b1d2a431c74b488d9d12223448b4987835644fc742488d8c0236b401d833f01b201ac391914712a6456c491888d1d09254e0d681b112a63a1a4c0c88b1d2525ce0da81af12463a1a3ddc7bb113e3d5a3ddc0c9016a201c74582d10b9e3d5c09d8e87035a3a4c1a182330efa1eec323858d0cce12a244fc483090a11fc74b8e9d143a3a62218c4d30861201e40381ad1d0e227c09d89718c0236b2403c6011b5a201c03d8e8503563a1c09d8922900f36b474982d3032a201c09d8e911d0e092412281af1d1e3a2474e80d90cd200ec2428ea323da1fdc22584510c8e3a5c74a85cb218d201e6d68e9305a6248c74381ab035e3a1474e848512e200ec7448243100e03647474971835e3a7424282d3032a450c06c8917925e3a3a44fc601036a3a7424281b11d0a01ec0ca80c91b5a035c48b889e924724bc4914953a3ae3a12491c9531d3e36b47498195018e3a3c162895d067e248a4aecdad1d260ecc16280d70fe23a2401d91e105120a2c74681f7215642841408e970b96186421f8e9892a736b406b8e93125e3a3c33488410f2a1fc48c9894fa3ba3a22497c2491d21248e06b83b324720e82403c07b032a201c8a1489fa2f2227c74b4917819202d406380c11b5a029416682d3058e3a347498e8f03ee28c40d881b51d0e3a147748e9d0276090c744803b00d6456c391833f228e090441681b909963a5c2ec85691d2a17143f9845113fd227e03d89992286132c01e85691d29190e16885cf22561ffc00289a4846b019400f80cd1dde0b8c16c8e8d1d163a3c03e81ed046a03643218ed2804707dc74681ef1d1200a401189170bba23d444f8e96922f132c018891711ce3a5a48bc4972479236e0778e8e9147112c05680a5057e018c00f83ef1146172c85081e51d1a3a24160803b1d1e01bc39187cf0856134c0778e4f1d39228e052843f100f00ec46047d7858a0b4c7478e9f01de12348fe46039d2a0fac3014231846218061268e90846303947458601247608c474b891721ba49d4746801d006a3a243f981ed100d08c674585d112463a6c91d8e9508860fac4518e9d090210b43eb912d21c63a343ea90ef0c0208c41a18e93035a236a118c231001e41aa491c6011d16007c072806124463a54226848d12463a5c1f5892f1d1a28c41708e9307463a742408343178924be74589231d2e174430092231d2a113400f8061125e0b9c749834324021df43ec84d1085d24be74591c5035a06ac7498e85068648d23c9c1ed05923a5474487f300920a2c40587930411248e7458601122e3a340f6922301ca49d486d8e890fe6007401a88079d82172c87187750ede3a441048255100d18069118e8b1d3e3a5449786011d36113443f89228c033a7c4978e8b0b9e43e474487f31da21df4406858d0c0224ee3618524925f19a444a49239d121fcc939492188a2246e21c83f31d29245e24b80e500c2021451882e11d26033416781ab1d0a0d0c48b8755225a486445b49179d4a132c86e801d1f25236e03092a6846b007c2e885cf1d2e499474f400b834a0d0c005916b231a465c00782348017002400588da922b01f40f68ed292230afc16b82d91d163a4c0f6834311fb08d43a98ea491ef3a7c241848508fe3a5c74e8e9911ee16a477548f78ad6440a47ac8f501d236b247ac1eb0406177474b85cb019e00ec225806f087e1c9474c80ef0ede3a3c145820908d21fca473c4d311b31bac74e48d1a26201ba1afc2c105160d7c8f04353829e06d416f8d3b12c621a4316835321ee0eba1a9cd3b06a60d541e986990bb245fa467c0ed1d0d232e8648e9091833a441228e889177182414348b790fe3a223decfcd0f7a22c64408e98915f003c11748ad82ce0572455c07d059645aa454c2c305923a3c8ff8e8c914f018c69d91dd00d63a2401a81ef007a00cc8fa8e94914703940d78583236a49ec1c490d31472149244fce4f1de9220e24088831d39226e1ea8e90912b3a3c448c2551d21202e14582ee8c07173474a87f30886381c4058602911b06ac743488b869a3a421e7c07d079d222600f8e4e910711ec74c808724ad22062348e9490e714c488146438146173c871877d0f76190c304860b1d3221cc88146438cd2173c1618640850719a42e782c3110201f40058e8d21fe08bc16f82890efa0a0c3dd86090c852206161912b2246079c0f6828922123a32439c195110203b47438197033a21ca440c48f00ca173c7778e8d03da438c87f913d0516) (ReplayFast.packedGroup 6 0x3a4c1ad8e87074209241d98e8e850704bc74b8021004e00b400784790906120474f8e9d05ca471490e8241019a03a426e8dac824b052c097812502960a0c17183d9033e01ec0978e970bb60084013800f091a03343eb87230ffe191e24088d88bbf10c446c43d9825e1e440924345825e3a5c03d819f01e2176c8c684d11d36134c74e91b7246e472c89d905906f2490c0b38345076249047434283829604bc74b8021004e003c09282e50f220a0c23c80cd01da1f5c07780e91d0e1c8c7478dad228e475c09d833f12b90a0e097814b024a0b943c885cb033e01ec0978e970bb63a4412687151b5904968d181250bc21a4c081412f8bb634ec45d85cb07b204bc74585dd1d3e0a0c742807b033e177c8db87f7125e3a3c33486468bbf22ec0978e8b047a0084013800f019e487a141c0ff0202177a097c7b51b5a22ec2e5812f067e00bc1a182831d263a4405181a70332067c0938e9d1d0e3a1424a83c51b363a34871913d0e4601cc21b84db0fe50a0e09783431d26176c45d85cb07b223f419f800f1d220a0c8648e8e850704bc74883431d261ed46d688bb0b96176c078802f03ca0a0c24b8915078a3a1c09d8d5d21de23d248ac8bb0bb60f642e5812f06863a4c47e833f001e0eba141c1e507b204bc1a18e9305063a7a47ec2d905be3a3c74681e5079d1ed60978923001e22ec1ec82311d0e06643da85cb05b208f416f8e8f1d163a340f2891487b30f646d6812f11fa248e74983430c03180474548fd87b236b423c88bb005e0084013800f01d2033477782e711ee42f21ecc12f067e00b400788fd1eae04ec44f8e911d0e3a7c43a8e8b06860f6474948fd91fa029c05584791176172c2ed80f1005e01cc21b84cb025a43bc6ae8e8b0bba3a7c44f87f291fb00bc23c80f101561c8c8a388f5825a132c21b48918042009c0078890917700bc2cd48919e7603bc74991fd06863a2a1ecc3c524a10f462ed90a11d1a01f48f6412f8912006409790bf1b5904be4488e8f005e10dc25d84cb087203c40078d3b025e136c74e81a7026643bc45d813b1d223a1c076858d230612a41e883d91dc522ee0f285cb0bb634ec6ae8e8b0bbe177407f8e9f1d0a12144cc412f91223a3c0f2802f086e12ec8798e9b09ca3d5c09790ef0e524a1a454c39b1d2904be07884cb09b63d5c09746458c8a453a448c0f1005e224416b82d905aa3a2c7498e8d086e10e426585cb13061d4e3a9866e9123009c446c00f105d1d7e4978e8a8e771cec3af480783ca174c7c088b68fe7114c74d47bb801e08d2266c61709991dbe23c802d092e12642498e971d3a3a6429583ef0edd1b9e30b86e70d311e460108027001e033c8d345df8bb2177c34c476f9176116a2edc2bf0bb61e4474f802d0ede1eec32d82408faf03b40748e871b5a04ec22580728f771dbc4978e8f058a26023c8c7910edd1ed6010802701d2487a3c9c62b069d176e3b785db1d3e1e4616389168bb712343b782bf0042009c016800f019a0a1c74682c11d1e176c47a88c08bb70c2c33245d78bae176a3b7ce8b00421c4e1688e9f001e1234454464385a2134c2e988fc89bb3a1c0cc833f019e02c4747800f02763a441a68e930fae0ecc1d087b5232609144a743db8276066407880031dd222b48e342f185b6469a0a3c0d7028e01b2176c6eb1d2508b61a184dd25490826896866e8047007486d400f80463a3c00788911b59008e06480b5045a008c74582c3001e36b4063922321b649d43f992ab0036007401a8e8903d20bb411787750ede0824144828b1d1a0a0431584770c32186c74f8fe70cd2344a176c5cb0ba20bc2116c00f1b5a08c474380db00463a2c1618195016a199c43f8e89045a07a491190db0fe6409c00e893513fe0bb43ca8791232e1ffc11788070b960bc68608e9685db3a1c06d80231d160b0c42082f11d2606ec0d8818b14f908b6333800f1b5a488c3f980231d163a240f4800f1b5a08c474380db058602d474a87930092110c7468e9721b6006c00e90c10b9608bc3ba91970ede1e54104884105124424749400f80463a2c00780d71d0e06ac0d68e851d260d0c116898707b61d548778005225a1ca44c885cb254908b600780d71d0e036474780c9016a1eec7ab8e9f0b1a044633984a8801f0bb40118e8b032a003c74b85d1089649c41678e93124604448998072801f008c74587131d3a0bb40ca888d1d3201fc32187bb1d3e248c74981a9232e0b3c1a1914f045a172c00791fb1f4d248e0d6813b1d0d190e4468e9900fe008c74587131d3a0bb40ca86431d3e248c8ec91dd00d63a547448005218e172c8958ed305923a3c7d18e8c924701fc0118e8b032a032405a87230e52464c8a3922f1f861db40d482c905863a4c74781ad0362254c3398e871d0a12a4774852b0af2055494d81ca911b0fec0118e8b0192031c69d899d21d643cc2e584691d2a00f4228806f0e4644f48718e8d111a440c25b91e8911b16a430c85e285db029c3898e9d08fa3a64176845111010bb605387131d3a120474b82ed0e4611f474c806f007a2202389c0231d1606540da81af0e263a4a403c0ad00463a2c2e8848104663a740da83431d250bb689e9147015a008c74582ed0b9608bc119800f06863a4c0d681b51d0e3a74416847d099643ac74c45519d32186414342eda28e029c0118e8b032a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a740978e97001e132c2688e9b046607941418e8f0196160444882db05aa15dc74f8e8d0ba619bc8318354846704bc74b84d11d36132c0068e9d024a3a140108027046606640d28e871d260e8c2c180b7019643841d3815911d508ce0038e8b025e3a5c1d08e9304660b6416f82e71d1e3a3474f807d03da2d52119c23308b60d1474f4233800e3a2c119833f07423a4c0978e970ba2001c74581251d0a176c01683cf22563a340f491091b363a247d18289076244947474233825e3a5c00382331d150e860978e97000e3a2c1a1823384660e8474f845b0ba2176c003914f1d150e860038e8b025e3a5c2ed85d3229e0d160978e97000e3a2c2e9863b001a3a740928e85005e01f403f83811d1a3a64248853108ce186c2f54233800e3a2c0068e9d024a3a140978e97005e032c119807d00fe3a3474c82e10a62119c74f861b0ba617ac1c04233800e3a2c2ed916b232e08cc74f82e124023a32119c12f1d2e176c2e98232800f003474e800705ba3a341728e9f00fa176c16b8e8f03ca0b8c74981a50e861f8c1aa87ff0ece46dc91b916b22a6032c078800f068a3a1c1d983a10e7a20b4942824d1b590e860d284cb0aee15e40e5812907410d560928e85025e3a5c2938531107e3a621a2c00705ba3a3403e85db05ae3a3c0f282e31d2606943a187e305ca3a7c065800d1d3a0494742812f1d2e0d1426584d11d36160c15790e11d32149c41f4345846236b400382d71d1e07941718e93034a0b74746807d05ca032c05b800d1d3a049474285db01e2003c39e8f57236a160c0ac81e3108a15da157c49125ad001e0068e9d05060494742812f1d2e176c0108027001e0e8c2458e87019a06640748dad0276001c26584d11d3616042bb85270a621f4c74c4007825e3a5c2ed80f10e7a001c03f844511610a0e0108027001e033c90d400d855e3a2c00681e5122d00360928e850a920f44006833f005a0abc74582e3048234ec08080ff0bae0a0c746807d0b96069c0978e9709a6176c07880210e7a1d0c3ec843110660d1474c928522aa3a1a141cd9b0dfa1f9a006c2af1d160f4417181a7025e3a5c26981251d0a040407f85db01e200b469d906b0eae1f64141918d00fa01fc0068e8d1d3210cc2e589630482186c1aa8698850704bc74b879105050f461578e8b025e3a5c0108027001e0f441ec80cf03ca3a3c17882d705073a7c2e6828287b33a4c1ec812f1d2e03c41e8906b0eae1f648a982af1d16069c26981251d0a03fc2ed802d231a22ac0068e8d08660b742e582410d760d6a1ecc3d1025e3a5c078906b0eae1f641578e8b034e134c2ed8249068a3a3c21581e5001a46321e8c2af1d16069c0978e9709a6176c19f892f1d1e3a440f2824d048a0d146d68e89007601bc39683d123da1f642e58fce868b09342258dac855f0d14747812f1d2e0f6474f85d30aa2003c1578283067e1f5a2a8c12f1d2e03c416a82d91d1a3a4c1a1875320d50f661a28e8f034e04bc74b84d30bb603c400782db0f22116c8c683d9067e0d0c7438f9d1d25116e016807d00fe154474643d9868a3a3c16d8791034e04bc74b84d30bb603c439e813b250a09546d6439d8ba605521a2c1e5055f069c0978e9709a6176c2e881558b7e494c2194125824a0abc74f8021004e003c16d815501de03320aac2af091a3a7a092c2af1d3e123474781e5033e176c03d839d0e861fe40928e8b068a3a441a18e93067e05541578e9f0dd63a740978e9709a60abc74f819f005e003c69d86e30aaa149c2958e9908ce18541d783bd0dbd0e760928e8b068a0d0c74982af1d3e04bc3238e96868b3a3c0aa81251d1604bc74b8021004e003c1a28e93073a11e444180cd01da36b44138e86873b3a3c1a28e9303ca0abc74f819f00f604bc74b85db01e2239c8c6434582aa07941578e9f024a3a2c0cf807b025e3a5c2ed802d001e0e748e591b710760d143ee92370996134c2688e8d1d3a3a6c3b782870c12186474c83ef08b6149c2bb858307420ecc743439d8042009c0078479019a03a40768dad1ba23a1a0aac1e5055e3a7c0928e8b033e04bc74b85db01e200bc06582e705c23a4c746834306f21cec1a2815508f6149c74c865f08cd0abe0928e8b033e04bc74b85db0ba6120c1ce82af1d1e07941ec834311fa3a4a157c39d019604bc74b81251d16174c0cf80f1001e0b5416c8e8d1d2607b448883790686190c26584d1110e3a7474d877522760abc0aa439d825e3a5c0928e8b0ba6003c1ce871503ca0a0c74787d78686232c7494715825e3a5c24181251d16174c0cf807b0bb646dc3a1912d0fb20f6438a8e8f100e02bc6d68011000a10cc09491428e2b04947458e91025e3a5c241819f0bb601ec8db912d0ba6093c7688e8887b304bc74b8483033e176c03d81251d16174c8a7439d825e3a5c24181251d16174c0cf807b0bb60cfc8a78283825e3a5c0788021004e003c06780cd0916121c74e839d1d3104960978e9701e20084013802d001e049414180cf03ca3a3c16b91fd05e2487412084871d3e3a7419f8e990b9a0e72141c1250506067c03d812f1d2e176c1ec8e9f1d2209346d685cd0e291ed6245928087b301ec0cf85db02960494141873f21de46dc91b91a3025e3a5c078802d001e0b94120833f063e463483581030996134474e84bf1d3612642bb86eb0b06) (ReplayFast.packedGroup 6 0x440228e8b058608246d681e5001e1224005801f019a0b84746807d024a45ac1e791930b960e6c8638e94824b002c0618e9700ca1224007801f019a0b9c092400b80163a6474f80c31d2e12240068011008a3a2c16182091b5a079400786690b9e08d44358125834a3a4a005c0c31d2e26742e5804501863a5c0088e9f024a3a4c0068e8b0586079487584cb001504960618e970912003410487bb1b5900360618e9700ca00440228e8b058608246d681e5001e11e400681551eae3a4c7778e8d024a04bc74f90c71d2a00f40358723227a173c871412f801e030c74b8065024a3a7c23f8e9908f200440228e8b058607941048dad001a05547498eef11ee43aa092c1251d3a00440228e8b058607941048dad001a055474980c31d2e019444441258022011474582c303ca08246d6800d02aa3a4c0618e9700ca003c242847d1d3e3a641739156801b11e40618e9700ca00441048dad001e227c74f81251d3a11f474c9157133a003432a87b91d0d049644f8e9f01863a5c10484db004e21847d340c3824a02ac0614125808a3a2c2e882091b5a004416181e50465030e00880451d160b0c1048dad03ca3a4406185cb024a3a7c2258233228a120474c8e9d004e04bc1768343254a1de489e90ef0e46260c0019248825f161c26584d1055e3a6c30381912369049606185cb041236b400880451d160b0c0f2800f10ce120c1ce8449004a0f3c2698e9b1d1a3a742c0848b21a63bbc47840c38022011474582c3041236b40f280c31d3e174c241839d070244ac8a787ff000a04a44d240c38022011474582c3041236b400785d108960e04386914521b23a6474e802701863a34871913d0e4604ba061c939254d011609282dd1d1a0b9474f801103ca08246d686690fe23a2402280c30c161e5474c9193025f11a4454412580c6003c8ab8e99025e049474b412f80c6003c244812e824b018c00781251d3a122c097c01f019904960318011041236b4007801f019a123474f85cd058e069c8a240c38582202a008c0111d1d01be3a884a880231d7c008801f001e173c2e88e9f1d2e0b6c8304011841236b4092806300ca04bc7458e970896030c0d488fb06863a4c748824f1d1207a401d806f0e461f3c89e8011045e3a7c05685de835304941048dad00ca3a5c22580631d1604bc19f81a91d12093c74840c3841236b409280651d2e112c0318e8b025e1d34061833f0d7e0d741278e8903534b4401d88d081873a4409281a90186003c86441a9841236b40318e8b025e003c74982cf02aa069481a813b1d223a1c1ea9182824b08b474f801f041236b4007828305423a2c2f282d1046245440668e8d024a0b6403e90e31d26465c89e8723035201cc7ab81a50686227c32241a9841236b422884531d2a3a6c42a889f03523a72150c01f041236b400791fd05e23a5c1218e89025e0a82178c2d7003e2232141c2830ebd0a861048dad089600ec23c843f00de3a6439184910f9e10c474e4283845a3a7c00f82091b5a003c168823122a20334746812521c644f439182831d2e120c1194283841236b449082091b5a01bc01e891a84630b4400f82091b5a003c0658479046208cc4178e968467112c2144231841204bc6d6422d803e003c0534209912a21fc1168e9f003e0184074800f041212240668e890c0219a415f81e504623a1c2e781e9045e43fc8cb828b0f2a3a3442082df1d2508b600f806101d2003c1048489019a079417482311d0e0b9417082e71d163a3474983b310fe3a24914875d068643f2104c0e9003e08c47438061001e3a5c104822d1d3e123406682e505c20b9c7458e8d1d26438c8cb87950ce222da116ce970cd221fc9118602841303a400f8061001e17442e68e8b1d3e0b948d340af8276066419f8e8f03ca001c007888b1d260ecc0578e9106a20d2c45383db1fdd02be7498e8d01063a141bc8858802344f43e780af0022381a0aac1a510b904ce2d185c6825f04bc00f81e51d1e003c0338125105e3a5c22580d71d0e033c099924523063a7427484d313f104ce0f28e8f01ae226c743412f81ae3a1c0f28e8f001e3d5c44d9182824b36b40f28e8f05b60b5c16a8e9f1d163a342e790e30efa1f640978e97024a0fbc1f588b0825f36b406b8e8703ca3a3c0078e9107aa04bc8c18f56825f079474782d71d160b64749834305b63a7c2e782d51d1a438c89e87230ef243bc051822d0256132c001807108a2135474a41258896381a053c0ef05e1009e7438dad0276009c17680a70156018c078d0351d15009e00f800f004e0b6c90e40279d0e36b4747800d08f2003c06680271d161bac26e8dad001a04ec4ae40279ba20bb2006c2e505ce3a2c6e88e92800f34ec017812f1d2e049474280ff0202001c23c8483090211ec74f8e9d1d3214c43738466800f049474285db01e20084013800f001a3a741198133000e3a7c22d8499019a03b491380e91d0e3a3c6d6813b0541001e0978e97000e3a2c2e9800d1d3a04cc14182330bb60084013815503320e8c74341338466001c745812f1d2e176c09983451d3e174c0058e9305be3a34871877d0fb21ef2099c0cb0466001c745800d1d3a04bc74b80f101460794747889105b60b540998e9f1d1a1d542e98208868b08cc0038e8b0bb603c417382e11d263a340d28343241908ce0038e8b001a)) (q (ReplayFast.packedGroup 6 0x15543f384a101551556246800a8aa3391c1a180ab16ed15268f3800b22c914be1d58ea68a47156c5a58b5889ef156c75c4111891a044226ec4650daa188c31086930dc214ca02ac0550a6d124624880cd0ae23d8a248c56f0cba3732242c56d22ed120e94f82b288ff1c24805447988f213f4503447988f214042868c5488f327dc27989f888b713dc50a8c59141613fc64e443f80b61052194c313065110f67d2813b1c49095e12b837b85c609020f6c1ed06f506fe1d281be88630e7437844298a8a28fa099c6290265108618a882a87b715ac3c743d9808a1a4c40f43d5a0f214a440943d3860e0f9a1e8cbf90a8630321e7cccf0a86343a1e2c1990391050e0a187188783165c3548682877336ec3bf878287671adc2b283a18cc21bb21cec6fd07c20f7c7d586ee82c705740b181b30a650e6e1c68dfa8703016c717841486bf0f4c21b4355803600b408d435385c641d21a8c02d00621d8420a434b80b618fa1a2c625068a042408689d2868b283c0838b4886871adc37842f194561bc2177cdd31baa0a2c6e742ed81ea3b3a16ec47d1e9d0b461358fd681fb03f46fc42c38c1e40fc1be42b78b82483c2d28e6c855f1ae437c86ee85430e5485187210771000e0018585046617f42fb8d12846716141198d1a850715748bb42358c563e0a119c5b50b0a435a118c03104fe0a141708340845f11948ed422d8086034c0b588ee845718c438242098c9a1bba0fbc6f9257907be3288d4683d321bc880413183d21a8c67381310d4e2ed47cb8ce50bfa31ca0f4c13122ca1a943518cd30d4e2ebc7cb8cd10bfa31920f2c63900f9072e1c58217083d06fe1c2831724c60d8c8d983de83530e948f341a58a8e29ba098c6a50d461a9c00f81a50262194c32c86571772339c4be8cd323ce0eb43c241a58d4617fc63b8c730d4217e40d485ff0d4e06942b38591075a2e520d4ceff12f106963308663003e1d8a0d1cc5702ab151c53c413192da33aa097c12f0212042c529412f9522041c5a641258212042c52540f1810e018c1728e80819f1b5436e83de818706cc83340b98712064a057d1b1027e04e46eb40ad8e120e243db40ab96de17cc5ba40a99bb2213204ad1cd064901f634f91c880e70c444668837214d01162329220804f2aa42a38ef280231b5493b8476801f18f42ce81a2801b18dc10d908880170b9c7d6400987120f8a003c1b11fd5001616d8673061d000e29188a10a5e3262000c001000a3a2c0018e93058a245a001c0051d1624bc003833f000a3a2c1048dad00123a1c09d8001015a002c0678e8f058e0b040018e9f1d1a3a5c85088a30b963a6415b8880800f001474582091b5a0024743813b0002002c0678007008a3a3c16082c500063a347498e9703ee112c039800d0e46491c742400d9f76025488440058002002c0598712800700041628e9305823a341638e9f05863a2c44590aa8003002c07680010412001474c8e87001a3a5c6d6800f1d16000c3919147227a43ac4ce84cb0b9622bc4164005841211fc23e800480073a1c0078e8b041236b409d800b0002003474b80cf00d604bc0018e95218e13542e584cb1aba43bc416400f918208246d6813b008a3a3c008800b019e02dc00791dd0e561e5c0138e8d0ce20d7c74940278e561e5c39187db008a3a3c0088001001a3a5c00580cf214242ac2e58e9f0cd20bbc14484b50c121902008c001067e0044745800b041236b407680ef1d0e209c7474011867e003474b80ab0016033c1048dad0fe23a2407680ef1d0e04ec8ee80c322ba02bc3918ee90f2e451c09884cb00223a7c2ee8fa68023002c0778e8f01da3a1c0068e970cd212144208e9d06a63a4a006c00b0412120c24080ed000b3a7c0138e9c800300147458011001602dc1048dad001e000409d8e911d0e0d3475d4001824a0002004c0ed0015000600880051d1600040228e8f0016033c1048dad228600d4001803d0076453474a8e89067e06a2000c00b019e02dc1048dad000e003c69d807d00f602a400080091d1a3a1403581f71f761c8c8848963228e18b4095809507823be2002c00b041236b400680110016033c1048dad01720ec4002872901e21db47438199102e15140e540058016033c1048dad00d60494000800481e30f1474840b98022002c07880b90009049600580b98332233a002c0451d1e002c06780b9041236b43ff916b22863f7c3919197000a132c039822f0842172c21e8e9681e3002c06782091b5a01f403d80a91d1a3a141159134808b03bc00540118016033c1048dad1d2606940088e8f01d63a1c09d80f1122e004600580cf1d260694092916b22a61ffc3b380451d160d0c0084045808a3a4c0d282091b5a002c06781250ffe1c8c0978e9502aa00d401d8e89035307bc00580b7016602c41048dad000e09042e580331dca0fcc74c91451d2d055674981a5041236b400580cf024a00348a1412f841236b401e800b019e08246d6800d00d504960058e93119e08246d6807b1d0a0004003800f027622b40df4045808a3a4a061c12b22664772022c00b11b6011403d8e8500120cfc00582091b5a001c00780ed1d0e0ecc45691c0808b0cfc0d2800b019e1ffc8b5876722a600460d2800b041236b4003800f01da03bc7438e8f23ae0ecc74288ad102d003609d88ce801700340618e9700ca) (q (ReplayFast.packedGroup 6 0x184010801501663d140a888d481671204059415183ae046a060c2030e2d02ce29f85530fea45a4212842b09621322032c82d09da02cc012891909f201941b2837311da250406089670376205c3b940c1816601941b9869f105a0e34060822b0a4903060598025018224e40328373128217cc49e4065818202cc012882d00ca0ddc4b285250a4214fc360892d0aae3532032c0b309f2009403286c71eea23b44b2853f125a04a44948e19096e1fea060c82d016605447208f750d621b244b280250182150c29f8931125a20ce2ad82f082a3054401289291ea248544a4892d0ac248ca0a8c0b3105a13b46f1883d0f8a20dc3cd8f5b0d6e3bfc419839302a220e4101883b0bf2244c1b291ad11c120ee4858365235a235a41cc91900c601847b748338d6e3bfc7ad91f31082132c361851f0b22156c41989510bf2256a419c53f025223ca416c839106620ec35b8eff105a00942fc8932908321f42fc8870907f087c38b48339066009449c483b906600947ad8938906720cc41cce011c8120ce41985f3105920ce4b284a1245520b6012893c904f0e547f490a2902f0e54481480b871e027431c82bc87af0e3c31b8dfa876f1c7c33540a3814601b20f1c6fb20a502ce3f589190166078c4b2922b12ca3904012806500c213e4054850d0a420edc41b87a90a7e24b45568557096e052c481890f06fe23b21dbc025214a3c0c47641e3816648fc40b40b38fd6390448c80c1016613e40f181db036e00944b2850d076e23b4852880b107a263c3e2869f071a209c45983d7045624f2413c38d0d3e18e486743b780c60d5c9048393004a019403183b70f8220e47fa86c50d4624e240bc0611b1613e2405c6a70d8a20dc3cd806300c20c4419290ed1bbd1fee81587fa80fb18cc03e4807846a1a4c3d747f98d5a31c23fbcdbb08611fce30e862305c24a523bfc65b10950ee61d6877e855f0ee46dd82ae8fe31b6436986788fb7345c68c8e691a451f5e04189a08f7b339c29f8cb4844b08948b145778f7a15da206c4c5008e10323e9c699097b12fc25e80328f7b1bec37745938df616442aa85928f77151c667439987160e623dcc4f31409040e25f81028f6f02144314795899e176a3c8c0b5019212a23c7c4b709c91e2609789bb021a275a091c12300011e1606a808c8efb1bbc7d586f08ef300e406b814100d51dd607784a8873b3a841d2836307391dc637c924e8ea30e3c3a884a1004d1d461c78ab715061d442fd8ab08ea30e3c5418ab70bea1d423b7c6bb0ab616423a8c00d156907060a581c089071b5c36e830104361c5c33c86dd0436262410984828bab06cc0b041fba22607ec1bf43878d720fcc2ea8438869f196c1a741c1a4620eda092c12503820e3c5444125870e1b5c09284ed0ea21d723afc21b0602409c33c82130e2e120e23984828ebb1ae42b086f1237e224a3a9c08105651d46360812509da0e3c1c386d70ac2164c29680c9035a1e24274926d06c212e411f84388e9b14fc54f474983762a420d2c53f03491cee2a08c2a8e431584935452d9d6e076c2c94125871e1b5c1c381250ac23adc2c981db035a4ac2092c7210a3207041c7838b024a1cec2a3852d0726479a296c52d1412284c4f289f7029a158491687ab061a43ec2fb83450bfe2014508452d8376041c29687438a8232c2296c3b70f7e1f043cd88390a591cee2a38b33169e15842ff85f7169a20145a4412583820e3c1c581250e57292c29f8a48824b0e2c28c838f0e42070436b812514ce2a4c53a89b30d72158437883930e561cec362920b10791cee4d986a3068a20142ff812e8e5744743518a8d100a17fc4b641258af214fc54f89b514d204c4092911c8e4307041c7838b070e1c8436b8ad50a8e30ac4f68bdb020e1ae42b086f10626053487d8393230d1c86537853f14d907061c7838703811c6638c8a550212041c5a74719942626f408689d88dc72fdc2f98bf486ff0e541bf41c18dae15ac2cf86b90de2070437147158a8e2932389ceed14911c362a38a0e8d5312dc35446e796c2151452843ffa5c2151c53841c1896e1b6c36b856b24060704373853309260ffc48746a98d5214ca373c4b70ad61ae427246e383620bc2370c0f30afd0b3e16782cb1ffd1aa625b84e2838312dc2b5859f0d721bc473781b1038117562b985d48bbf065c2ef455581da15520f4c21f03d11a0e0d792448c9f189c327467787122ec2301c6930c05180630088f08ce311ec6f2411181de0442337c709259d082637c8208800b03bc002466186d227c232ac0d12519191e01b92a28b571af42d5464582724962321c16911c91906313924c87671bec1d9463f8c52483a312c6b92591186e31392a885f71c1c17d4615871a3ff2306c0f30ee1181e31391608c0712f481446019eb6426227ac69f19ad11e623c84f48bd73afc3a487fc818714c406145df81a618322edc19f25310f2e0d88eee877f0efc1e586de8baf1a3c33b45d3900a0d4c47845bf86d210c637e843082e715bc0b940ab815641cc5b145238e120e246bf80ac8157148c37d80aa8b0b08fc733456d8d6216848448f9b1f29157635886ca8aa31a7479a40ab8156237446f855116ee391c4aa851913aa2d4c84e83ad02522c722a8c4a1167d02ae25085510b263adc46e88df0aaa02ac75c8b768157237c46e8eb70b26) (ReplayFast.packedGroup 6 0x319c25b856b06da01921b3c06300de132c33f427588ca14da037c0630fd6018c357814d09f2146437b806f140631bc35a8129173d01be031814d0d5e13e40e2806f0a321bdc2a385ed04ea29dc4d886b50252295a13ac6af09f2156c2c883930a3213dc31d86f70d36024413a87f906ce154c085842721f6210456c4553937e1ad417585531076276a3fccad11652308418992b3184616643e1c26b0585109e00a86af0ab616441c98955205a0d9c18988cd0f7e04a41da909d05d60eb456043678dee2ae459e82eb25661ad40558119162909d62ad86af0b221bdc7fd836705e206c4235853680df1abc2ad8591072613e428c86f70d36322c60f8c6913fe151c53e809115be0bac3f583b50f7e04a45cc8367084e2cea031c1c5029a09d43e18c6300c601bc2ad81fa80df318c03781fa83c318e487b406f802a3a845d083150dfa250c25181e10ec6324c2cb849b1b763d8c03786f30d1e2b9431d926f0f5e052c8258c9680c7318c03181fb8a863212031cc6300c6151c5414063802a156c631894303f6309c5d08315072a018c57285d7192e166413587f9058612b431d916518e1175e2ad84650bae1ebc29b80450d1e366c2c847f98b3209ac3fc40638df6156c04890b90d0a018a3e1c14d10ba318443787c310ba318413a81c5029a21ac00a8ea1173e0c5437e893f094607843b18c910b2e126c7b18dbb00de1a3c3798ae324de1ebc31d814b209632523e1c85d18c205343e1886f8ab621aa3e1c1c510ba31840a682750f8621ae2a18c8290cf0ed413182e912191f0e3e184ed09e613e435c8c6e8f870054612893f10ce2e7c35d84f50b220b9c3e1486792da429441b87a906fe428c0a5826324de0f642558c950b32108242ec5f904e916fe35d85be90a3151453a4819872a428c1da826305d20bac4868adc84eb053462d82750c9e316c49b855b09461d8c2a38a7d090219ba3b1c0150d6e0ecc7b1427598b6193c00a81c504ea2cec0a68c5b126e156c2a38a7d03f61bec2ad8313191a2e6435380030d6e0d0c27c82f109da06c488d8537020a11b4003427598b609d4327c54318f909d600a869f183e05346458c5b126e07142ad86fb03ca2b7c175854714fa0e3492d8c8904d64a6c5cc81fb8d7613d427c85910a420b9c1d682750ec507160fd8bdf094207120fdc1fb17be24140a6864f038a205e00a855b12aa391c1d4909c8c9f2fac0fd8bdf029a07145ec869b0dee156c27b8e470c760e4c2a38a6501222b2c175864e8f870eb484e464f97b20ede1da83b70f8507ee5f3814d03f62fb45ef81c50ab620142f78be883f720645f641e1802a1a14344855b08ba128c6dd8590838b150c5f2414d8c9e1abc4c6814c830f0e2451c414d8c9e061c0f08c5717be316c60b81c514ea416c5998817029a07ec08389f6838b18c434d86f91ff602445998ad7038a205e7668b90838b3ac43cc9185214609ac0e28c5e8ff7459c5f646cf8d221a5418c820922121902327c1870c62078462d8c630967249c2f7860118b90e7653a854118ad07861ce81e081ef1be404886850602202c48681f101ee0f0e143929f05be1bba07bc015071e1be4048830101ee243434386850c9a08243278279233e1bb203ec6f900f90e762508187902e1fec42e8bdf18b6061c5998c57109a2b5c1e1839d0a8229d21cec20506260e246fd886318be09ac47c878b0f560a4c2a782e910a1061e00a892718ae1abc1b88385073a10c45c88393109a2b5c1e183150d9e49a462a8c5f0966061a42ec85d2231218e1c4926890c3151c540485d902e1fec63a853f0bda23fc63b41878d5a16641358186909b18e472847fb902e1bdc34d87fb18ae2f7c6308c5b182e2134599854114ea024456b82eb10b3081441d88558d6a2e42426cc170dee2f7c62b81e515ae0bac56b853d0a82316453a839b0c56317c1358265a53609945c847fb902e1fec88c905b0d361bdc3f5853f18362cdc2a3836d14f22e544fd8091072a422c56d88418f360bac8af483b872a3cca41cc62b069d055629f81548b7f00541d285be8d930dbc1c282fd042e1b2240ccbe70bf22faa3fcc31506fa0b0c3d5863b103245943fc41bf8d7606fa40bc81718c2316c2fc8c62905b18e404e82ba902f31d429f8c790bf231ea3fdc53f17c51fd62588773802a1aec7538f3b0dd91dc647f8c5c873b005435d839c8d930e64130917d07cd1b1e2c991648cff1474700461788ca4a4c29b45d78ab61a4c34685330c2e13d22a9c9cb040a27fa20dc015083513e600a855b205a164c27ac55b1cfd12c6313877089031484211c6b91a99057636e8422824f196c3f340c588ca18ac3d78537216a12fc0ae40b38ab64752054c62d0dbd019635786f700c745dc17840618d6e0d0c37683930c760df433f860e804b16a432d861f0daa1f9a010c015022e3fe200ac065002a0dd43f580158962019418480c50eea13e42408e4109ea01940eb8061004200544a680a9020a047c276852100c6132c0128f1112ca23b4852853f106e24b43f28557024e02ca23fc62b08fd018e90480628963390425884f580ca00944b2836906de13e447688c90a1a1a9c085911d120512c67ec80650856120601289250a8e223a215c709071245ba1b1c10b2239018e032806306c6175c27a422b8c6219220a8c13b026a349a059c57900ca)))) (q (q (ReplayFast.packedGroup 6 0x2fdc29f8c028a274afc65c851314210fde4a7886f07ee1fca448c8910be617fc1374891912217dc47b494f84420844019494d803e42247b4822100650f1e34a868d06c10ef61de83c68e0b0e34382494b889638224a4c6c1235506f653981bb037a28a24a1c509203d1c364a185f70e1a26e24a1c9b10a8e27da308c01f006618442088f6c91bb007c2e4841109651276252849d0199236646c84a111b9250664f853f19a124f6650853f19a524e635d83ad0ace1bc2280c501142e327a49bc53f187d245e62685f7183d237648b88dd00c624d62fe8992926714f465548dd922e018c2fe85f711b924c631d92068feb1be400f864d0fe924be31881f7003e0ee431284a5019924b68868c4a8a0b289c2828a0c92531514546492796c2150c5a44925988a150c618492399521504545462191ba33f2242c4b7090907fe0ff862092430eac066491b8dba3b6a2f2c5e50bc612548ef49198a7e150c5fe491791b222be00f88ae922b017481248db91b62d7a489c1b50199236646c89118bfa018a481c5f91206242e65c8545152124162a38a52920717e447ec5430a8e2a9a47dc547198d23de47b8d06908f3a8424c884691db0e94750884707ba23b424c82db019923de2a18cc691eb151c5a648f3969a150c5b248df986a150c62448d98d86000c46c8c8b11be23945b58cc10a1228cc085896d223a30422c9c5610b2523be0ec88ed86d20c1c1ee45018a0213cc50648eb8a8e14fc54c45938df6164a1b1c3631821239e29f8bfe91bf237c46b410382b2040a472c6bf062e0d94470c23f06b9237e46c8543198123762a18cbc91b7150c5a348d98bfe018a46bcc7d0bfe3402467c8cf1979235696f8aa10a8e32ca468d2df0a8e2a82467c54715552336641854318c1136625c84d891972ccc29f8b36919307641e944f786ce13da460c8b3150522ee1c28b2c91732e442a18b9689c712dc139852509d2138c21a899c8d930e3c2d843638a1a0d8a337c6311ff5148e38481d700110e661b78399042e0bf4364811704c21b5433b90da873b075c43d85230cdd05560aa839c916f2e4429f8b949167151c63147b78f6e29d2458cfed05091f0e1ca87c2915f18c430048ad84d641e2455c6fd0d9122a695086ee8baf0e542eb45938b261bb2453c2f305fe0332451c0b705ca228686d825a913f15cc06643c98dfa0f243be489d874a208c420489b8ace19943794895a32a05942b3859087431ae42b983a08b7f0e242df48919122320a449c203020a1f1444748918a7a31e241cc4651071206641e87c5106e1ea45f28c83183a20645cb488f90023b1c405482d871e20b2446cfdb05e2001c378488b84ba096407390da91134b8c1af4887836206b4441c475255d22060d88fd490ff042476c435586aa0cea42ec30710b91ede54184f314ed005600a87b68faf00543eb47f7802a1fda3e9c0150fa512f600a84bc8b2700542c94225802a08923bec0150ef9152600a85488aab00542aa43cb802a0f2a291c0150a45124600a849088630054218487d802a3af21a8c01506a103f600a80fc89b3005426c41ef802a07ba438c01522ad21be00a9260814f0054053400b802a002a308c0150c21217600a921690b300547b14855802a4742428c0152559213600a91ce85eb005417a4841802a36ea40bc01523791fe600a91548f0700543c147b3802a3eaa30ac0150c291e1e00a8ee4842b005410a4761802a32ea363c01521390c7600a831c85f7005417d464f802a426a259c0150ec1108e00a8eee8747005444e41cf802a073a16fc01507450abe00a8e4e84cb005479d41fb802a4872066c015019900ce00a8032821b18cc3004109821a04244e541c5802a1abc2b085190d8d05362ad87ae80c7018c0a6842300c60714250867e838b071462d806318c618c425941c580c6099400a81fb00c618c40a686f9071242d436f908f0d0a05cc0e284a5055d07160a680630df207ec31883890dbe1dc407b864909420714089851b0c9e150c6408add167209ac1028d8d233235d20fdc06303f60996250836683f705340e280630df218c407b8ffb094208bc327826505be07ea132c6f9096e1ae42b5925d22ee20144ce826485bf044c2a18c6719022ce416f84ad0d4a42a216fcde318cd08be318864d08ca08bc11a81ff0d1a0b7c10444238ad620142114771802a0e2437c864d0c4e22e44d386850d0e05cc1048dcd0c3a36ec29881d308da4a5a2a9c7b309e909964a582f080df005435d8591075a1e1a032c4b723ce0a0c3904063838a0534031806518b609940378c5910a2213456b8c6110c6317c13582a116660c4c10288f910263f5c3b842a186e21faa132c06518b6018c0e2814d05423164132885089ef214462c426598c2305c37b869b01222b5c17584f718be099442c8b3284cb1bdc34d809115ae09ac60b8c6105d6099227bc4650c560d3c2f68c5c854301946308c1700c61bdc0e2814d0d5e156c2c8839313ee13dc53a81bb0aa6317c2eb8b3303ca2b5c175826b054221522ebc1bb020e3dfa2a9c55b0c2d13de03186af029a156c2c884f712aa01946308c170dee0714493869b01222b5c175855318be09ac94d88548aa700542eb865d12fd109e0a5859e80cb018c7af806480df40b440b406580de01941b3c5470a8629ea032c14d00c601bc1b387eb0a86) (ReplayFast.packedGroup 6 0x19400f83dd0b562b5c3618c59022615ec213900287bb29d427b85410a050d9e032835902aa0d6c2ff80af1756019400f8b4d06ce0fdc1018e7509da13f465186bd0b250d9e65c850f097507d634e81f4863f22540ab883282ab0554032821f07ed05560aa835b094e0f74057801f0a7e0c7c1b3850389da1adc2c984f922210d9e3618945196e140c7ee82eb02321fea18fc50d14050556032835b07ba05542d0801f063e150c46585bf1f810c7e032835b094e0f740aa80af0a860c7c25d85a1015e007c2df88b6863f2e5c40c90a482ab1b0c057831f09da16841b3854702aa1edc2e285570d510c7e18f85470976295a1eec4a706b6019405785ff07ba16f4057806506b617fc1ee85a1003e150c29f8b650b7e2d6a2dec5090bfe0d6c03280af0a8614fc2de84bb0b42007c5de85bf8c6a17142ad90892272253a2decd0b18922f1c582810d181512ee2de8e7487bb241428483dc894f019437e84a709760e2433d44bb8a12195a253c67506b6019434e85bf094e12ea2dfc6750b7e019434e80af094e22f41018e75117119d62df8657803e0d9c0aa855b09461d8a2dfc5bf07121bf433d80648b7f17fc1ad8065015e16fa308d1e7094621022dfc90507bb0f742dec203117916ae34e84a68b4b11cc8c5457b8d8632dc95c87fa8977150c7e044a78c6a25721fbc8bd00c90f7673a854714c10e1e5d2854514b10d8e174863b12350d6e032801f10a901ce2a38a5c80cb02bc361806500c617f42ff8363115e1f6c6608bcd00e6313c1ee835b0c722dac34f838b22f60e1a1eecb0b021a3042039c0630bfe17f405788af179a33040328cdb0d861f6c1b183dd115601ca1eec5ff0bfa30441ee8b0a80e728cc0398b6a87bb1bf42ff85fd015e2f34356826b0a860f7468043d388621fdc40b83d287bb1b1441b853f0f522044678855b00c10d8e2fe84fd0a12327a086c26b0609019603185fd0bfe0194284850f19824314659406580c617fc2fe80af00ca0434660836307ba1bec0f243dd8bfe17f466083878a86235a1b1cbcd0d4e2dac1b18a3286b70c4435390a50a8e39d488d883d11262aba086c01f0219019603185ff0bfa02bc361801f06b622bc3ed8cc1070e151c2a1853f155e340467886fb00c90e1e58586bd0dfa0e141b783a1086230443fb912904d60c1c82083e7102e14921adc0630bfe17f405788af146633045b58bcd0216247a1a6c6a7062223121a4c4c31e010ce666085431a010c7e2a38a4685bf14fc5db4225982617dc5f542218b4a1712057c2250d76236434e801f015e168c31489fd0fea1c5c31f92b51ed2080c10f822106720c7c3e9892f05bd0ce631485a30d3a0fda057c8d9015e087c1b2831712b61b5c35d833906b616ac29d801f069a09dc3b942118bee17cc57140af815e1aec11286c30a4213e42d584a70e26084410182df92ce1b0c23c85e90d8a20dc3cd91ad0dc61fcc08585ff0af5091e1c785508423236405784a70df624e42d5801f04220eac36342118df61aec37788a905b608ec4518915070d040e1c7917a815f0f74057810304a60eb42d588d905be084436182250226147c35d8967097616f43a08de0815f236408185ab0422089436181130a3e088435d8967069216f41ae8247097602ba2dec6c312a617dc1e344bb84061a7408291eb1c5e03ec2f4843b0b7a1a9435188c718d50f7635d810311b208841a491a8878f15ec5014349803e1a542e2831c8423236408186590422088435d88b10c220eb418f91a885bf1aec00f83690dfa0e94750834911520c2416f83dc869316fc1b480b7018e077447641038b56236411292ab078e23743c184bb06920e9444886570206488c38644bb92e223642e186950d860f1c11281130a3e16ac46e84bb121e19d23c1c8d90c6a1e0a497c6a50d4624f23c1c8d911ba0f1c3c183690b861a5432b85ab044a1aec1b0824d0e1a243e08188908e1b1b0c089851f03be3784386478391b208dc2e1467592ce25347a1465791b218d425dc8d90b861724349902f01f20f1c2d5889108d214e21e3c8d9003e18bc25d8657078e0eb43c1887d01d20d321e3c6f90d761bc446c862f0e6e1a543498f690cb2408c30883c70cea22c600f849c878f236432c87370df21aec37886950d26089436181130a3e1a7400f811d078e03dc458835b1f6209240c48ec5093a15c438a475995ae17dc5764715a106424a389c22512da1a9435185ff18d5129e37d89390d76007c32c8759094e03322e2c4111df516ae46c86bb047e089427088d90b423bea08dc0fb023513862d08edd07e63e5225dc6f9003e1dcc33c44b98e2a1c4a1a6c261069a096a1c3c5c50b921a5436a86bb06c208ec454422591b216ac00f893b044a1bec2b083871b2e12ec4a784b9121d12ee6cb88dc844b24ec46c85ab0d3a1b0c00f892f0a4a12ec11082110b7a089418e83f309c112ee361852509762362270c4e1112112ee20888dd0976252246ec63511b924ee49d89718c6a23624a6c323068a17dc2f9887f18c124ee2d588d9003e17042e485a5129e24ec8b285611d82365a49dc8d90b8216ac34985a51276252232cc3ab0cb2481a2d5c8d90d3a1684625823f0b5618d44a6496792ce17cc7e54967968217dc5b8496582964ae24aec7092165256e10f841e92a7283c2a18a2892a328b42a18a108fe7)) (q (ReplayFast.packedGroup 6 0x116c1c2810306de1c241f3858d07ba4a7472b875888b70f7494e851d08b6231a1eec05b08fe0e141b783dc82070dbc02d838505ee1e1c93181030f12090412e478985ee0c1c18487888f0f0c2410f878700060bdc183830900b61e2623f8791022221c43c9478786de016c381847f208d1ce639c85cf0ba241fa39cd0110b9a406224fc787244103b638389a681770b8413f405b870a016c07680bb0e720dbc8be833c817703b402d836f017503b63c4821700b622ec0d680ed03ba127c44e47898e72016a12bc8d30632095a1b8c37121bd016e032805a8f0718d420889568eeb12243ba477b9426150c517477384be0dec1ef425784ae0f7a368c2451f2906fe38488c880b71dcc02d84ed08f20dc4368405b854223041b7877305421c241c2805b090606fc44b405b8a420e14001821f1086363c00e805b009a10ec3acc75920ed1dce1b780270a3a437a3a6c26b15e11d0e3a185470e991d0e3a18a9287bb1bf41ee87618eea478c1f3475fa0fe174480c47599cba111483d47419a16150c66543738d620dcc366473b995e1504548472b8d7613e2389c72b0a8e3d52386c73b14d91c16475892285ab202c41682d523d11b9e92e859f08c2056401942e585ca1bba371cac30a862b1a356d1ad17011aa62a38a428d4b3fcc70d41bd8d7206f218fc6fb063d12ee2d084ba8b8f1a5418d83190b8e104420980328d473cdc8348d568d0703d40f646759576150c55e466f9646150c59240b1816202f418746578ab6376a324c543165518ce29284e68c1b1a3c2c843bb87762eaa097c789025e28422f2c6f90cdd174e8f386fb0ac20b7c064926a8aeb15d444f4109821221fc52345c58d3e1c122c9c6b90b250bb601482ec842b1a4c10a44b3844212ca2dfc6fd037d1336076868288071bec49c42fb87120bea19ac31706690d4601c860c856f18d415b42ed80360d420a2c14505d9085620184cc82bb1b5c0ae4155842a05522d5cc470a8630ca26fc6390132137a15dc2bd0b560aea2dec82d101616ae17982868b2b194c35b88050ba617922bdc52106cd15ce54285411935155e2ab85470a7e296a2abcba30a8229621ddcba513ba2e241dd8ac28a1f1c542878f2104d62462287cf8504d614365f7853d17e114167a38ca68a0721142b9884089fb304c2f78c1089872f042a18ba689771adc3e944a7978e150c5d54485832245043eb439d86de0e72241c36f07a71c2435b83b307a50f76245848d0fcd0f1e47a8a52870f1ee4651850d14310d9e35b84f886b717cc108c2110a86151c5514355a3a60f8a1a4c8fd12150b7e8f3877b22c90ad62ce904a844b0b7c5d341bd890a15ac178418d90b61412086c155043a083c0864155871a038419e81170ec104361c680210ec20cda039c073070d040e18c835480cb019408681030d86000c10f818d021a0554032822482ab019408681030d86000c10f8155031b007c31a92ab082618520aac5ff021a17dc0328ab30bfe17dc47d410d820604340aa838d06cd055625084f7021b040c0328155021a0e342fb85fd015e18c47d88bcb0c920d6c28784a112690556057838b0c660ad410b830121420af403a825a821b17dc2fe810300ca1b0c31884a10c920ffc08690cb218e141c29281df037a3f14911894a821b234465e410380ca0434081818d00c60fdc34e86370a8e05541c783490be645ec435434980ca018c31b854702aa0e3c34e917b06910636081810d031a0e3c1b3cfb100c50d262a18c7e831b12840c643458c661d7a0c6c4f70207043403285fd0bfe17dc0c68d13198e1a7431b88f70a8e040c559418d89420434032818d068a17dc2fe834919790d6610d880a868b0d141a4c69d0df202421a2c06506cd0636086863300ca063424183011312086c23982bc844b129c1fb4211925232d2086c349068a043403286c309420fdc28683c682ab29fc2f98a80821b0d240328359068a0d2403284bb07ba0fdc03284270d4e08940aa810d1ed6130c2f98f010b3a32520aac065084e1a9c0eb838909fa17cc1088155192913f6647815515c112ee1a2806507ba0fdc03284a7a58e17cc4304225844a17cc5f44427815e2e6c2f98b9e87bb12841a4410d991e2b845f4810d18410d161a480650bfe17dc1a285090942331a1a2c345069201941acc4a112cd0d162fb85ff069201941a283590d4e12841128b0f1a3a043462881d7071205521adc5f70bfa01945848d11181e043448b43598bee17fc03280af09422f421a4c6c30a0e0d241ac8b330a862ce21acc34906b20d6c0318065123e39d410183dd0c6a170c2ca8f0109860fde62e85f318c10f7673a820300c61cdc37c85951e02109c1ee8ad717be317c0868c1687bb130c48f435b815e22e21acc4f7069301942fb89430bee01941ac83dd124e17dc2ff806511ee02bc03286f90bee0fdc48f8e7504061cdc2ca842706920d6a213c7370c5e442a1fbcba90a862f0a1eec5f70bfa32f41b3c54312690d662fb80650dce0d1603285f7015e0d141ac435b80ca33146188759021a2fd21a2c345123d0d665d4854714bd06362fb85fd119d055688e86c5020a20dc0c687a912c90196032800d00ca0d641ad815506ce318456b8c5f015e2e4459983f70406337c3cf878d07ba305c175829317bd0f761b38155166602bc5c883f70406337c3cc91851cea) (q (ReplayFast.packedGroup 6 0xb92242c5830681120e40d844b1b610fe61fc85ed19c22f4c0948a3688c71a3c937445f8ace0eba1c5d0b122521bba1a7c3af11510d0617881ad0de10cf64f58a3d1392278c4fa813d147509ee51e8bd703ff04a4671416184fe442406380cb0cbe15dc37a40e182c206c40d986f080fb1a7c070821707160194316829500fa0d3c30084df22f6117c254407d83fe01f40704021813a202c41682f304f6120c010834108c60cf454b4483890a064a0ffc1ff086b1b0c00143d98ae245da14bd0750dd908769458f17026e37f2070c0e103ff087c0dfc71700c905b60918f2481c305b407080650c96189c14b8600831b106c0df40e1831a05b403280e10c9a189c10e86c306821284252841500c607fc93a850706321d62070c16d00ca063436780e100ca08bc2508a88821b0e3434f847f02190e1633e85b324b90cbe80286e682db02bc0b642a18e76151c29f8a9c8387070c2a3854115cd05b61c280650d3e05b41c6847e82db0e14197801100ca0e1401282a102d9009635b865b0b5200942f1416d80220e14032814d0e0a4b742ab81a5072a42947258837107a1ea43e2837f076a05b40e182eb0bde2aca1c2c18d00ca120c086c38d00223efc08640258b52196c35b8869004a187c1a98fb2866f0dfc1ec90a28663162c27e42ef8d6e196c1cc418d85de01940c685e5045e2a22177c4a1031b0d9400882ef03190cbe37d80650c563fec0a68704854313b437d86c30eba17e415042ef8d3e1bec032862b1ff611fc197833105de13b43ae838485df01940a692dd0aae06940f483051c960e548528263037620f409a813b0f8a0ed417481c305de291409141c3947e14fc520414d8ab6053430b860c831b00441b280650c56120c7fd81c3031a1a8c62184c309ba098c19b83050777150c60341c3838617e428941c380220d94032862b09063fec2fc84a712a21a9c8528837107a1f1421083bb060a392c13181c309ba4252210cc0b0a862fda1ddc7a90c56108461683bb0a7a0c54615846509ba0d3c1318c310706165c0a584351055108631585430a7e2e3461e83db08ca30ec1a784ad188a165c21044ab97ba150c5ed44839206235223fc62b22f5116e49987bc888b270c29f89c0887313bc84a44358956207a1fcca35179e04a466e43d984c6052c1ec43e78a8e2eb21eecb050a862bba141c28301990e662d48eeb10d2178a1c2c5010bf20e1a150c387224d07fe4ce81ff00620a820adc15b0a690dc629f8547152906fe0df803286df33343a68bf886bb085c2de433d80620fe418d82170222202a086c10d046316bc0dfc231037d0a862d782a0866f2fcc6178305174d06960d2870c863718ac91080bb0c39016e18d805a866b182c3ed432d8e02079218dc5ff0bfa28ca18cc51d0a4a1acc3d141ff88723b044ce80cb03fd0a8631386070c39095e06380b5061d08ae35c865d212d07a62c4854710ad06fe231922082ab33cc29f8cc2822f14fc5df4115956a151c664404f9f0e333a026c065004d00461b78011009a0944027838521ba0a82026c011070a0cf48be82a100220e14410833c802316fc008804d06de02b434f895d110e00441b7804d085602b416c80fd90f61b1a026c04d07320042026c22900220dbc0268155070a087c3c1404d84560e141b780fd009a0cb415091e321aa12241b840fd861208a407e8011070a0dbc19b8117022a013434f810d09b20cb400140fd8d220dbc02688250d221a5c3ba8632802303f493380fd009a1b041b7831700220d741c2869f047e0cd423f892c81fb095c10b825700221c241b7804d070a08a40df83e701fa0cdc34b869106360c64275870906de01341c2864f086a1dca07ec011037e08a412b8059070a0dbc38483e7009a083c07e87730d7a07a20dfc01106de08a41ee8385037e126c42043dd85ee0e14008836f037e1c2402683e103a203342af882f0b1a13a212bc01106de01341ee889711a61a4434b8385067a1c241f3825703d307a427543dd85ee00441c2889709060f721facb0d0bf62c4a1eec36f07e900461b7804d00220cb63598824802316fc115844508b60cb44ce836f070a0f7410f8217041e087491280110ee50cb65a2844506de01341c28435065a0cf419b831b0c9d0cb6026844508b60dbc0f4c69f04c20164196820f03d2176412f445b8eea1116115844484af0e1412b4445912e116c22291010005111602686910889116e02686bd06de0e1422d820f043a1b5422283368dab1af407e863288b7013435e836f11a6111634b863287eb234c12e831904810f761b7826086e3149427442dfa2ca123416f416b8b5207a2081c81b1b6211147558001020605ac78441e99b4e136401941039e3a111478f404d86de040c026838503d2045c8be90db060e0a8637e83e683d30dbc081804d070a0cf412890f907ce01d47ed4103854214841b88103009a11c437e8ffa823714fc5d6410383d2013408d8709022608ac36a810321d6122423b809709510e765d683558a862f2208dc04d073a11e4115838506de1d842448103918e018a076c84106a9016e51e85fb146901361b7838501da0cf402d869f11a61a540268691023503b602d80e924e9016e02d83850d3e03b4081836f04c2016c10f821d041e085c1fa83dd00c504fe09f901487eb10541fa862b068216bc05d862287bb) (ReplayFast.packedGroup 6 0x31bc326884c87cf0dec63483e705d6109a1f3c37b18d2103c13180690dee1abc31485a30d3a1ad438b863f0d9a3da45c983e710de0a9412989f919be03ec3cd928b1549103e1bd8c69081e109e4bb8ad8881f0f9c84f878b061a46b45f043e786f6030463443c198de0bac5f084fd25360f047ba8c7087830a64213435f86f631a44af85a30df24ad41bd8c6905e30bc438b42b980422cd214cc063096a0d7c2da85cb0c0a003456c83c118de0d7c63888ff18322e4c2d085cb057220343968809227a0bac0108b350406337c3cf878d0fd6427c14c8253048a093c87186471c450d7e1af865b00c90f06329835f87820f9c637861b06be11a4207435f86be31c41b98c6887cf0d7c63883e70bf231a21f3c3c112be16a41f38fe10fdd0f9e006806287830d7c1c6c06518e10d7e425806286ab2c6c2a18b16864f01fc23d916a831f064c0c780f924f909fe0f891990c4e07dc13f42f183e209fc7d191990ca2189c33c41e58a0e110c2288e0482af07941c6411b82362efc0ab82f11792156c0764157975a0d540ab84a117ad055e0ab8bcf07ce298c1ce86fb0ab60c9a18fc465152e138a0abc62b07ce298c1ce869d12ba156c0ab42f18a862eb213cc889086d055e89c8b85175a199c34e8b8f1202008437d81bd1642091c5d98313159212b4175815717aa09ac13c831f05e241c429a82570d2e0d7c1c5903909a640ca13cc68f0d421adc2998bd308aa184a0abc80702ae10fc13c43278a5a2e14193854117ad0c9e5d686310b8a2c844f1831302160c9c3d081bd100a2ecc5e984ad078115062fd8ba08a5b1c2407680c582ae03121d7c0b7016a0eba0f9c4c103e5144e0d681af1c8d0d4e43683531d71141e7de844b1c051406339885089fb2e4c94d8be086b345048f1434f85b221b216ac6f70d5e0d3c0648567052d08ee17e835882bb08ec7ae836905aa1364089851f02ba3d0c057871889f300b400c8226852f0a5c75c44ef8d361bdc04844e98d7613a2275c7010d6913a601584f889c718d42d1813308ca118a26fc60f072624c226ec62f1ed2408c110803289b30e2416a44b58b4208842d344a58b4608d222fc6a505d61c52208c41108260c7222ecd0d1999043608686a915d1048e000812305223cc2200c53f19ed0f0e118838908ca006c04d831b12d61a4c1e1840121aa1eba21fc0b70d8d10a65bc85ed16e5100e87584d508ed08ee1d28847080623bc11d80cc842f150c4e7410d8a8610a2015c4030d76085a00bc0170056043220fd08f08ba033220ac0850ea5100620a843f21210fe634782f083cb1c240f243db8ade46e20fdc6391fe20e2437e910b21720274400929701f20f6c0fd83e287b7465411a86eb0f5d0e164868385101507ee64386f10dde06cc16d81fa878718c4383910a8173025c26e80b882af11940ab853687572b3c2a18acc81db21ec0eb87090712128c3b1849b01d90e3604e863903ae0e2482689f2870b07c41e1437b8b6a018a1b9c5b5122108ae384822b0c210d5e37d835686cb04941c8435788061aec10786ed1d4e1594490423b874a0da411d835686bb196c8b24341860e0bdc44c80cc842b124c10a433d85b6228a116c19704590a0e43d845d05050cee17383e2862f4b8c20042df8dfa1aec45441fda25212d414281fd25750b561d286bb086104f61d0813c859319344af42958726153a13dc2c90eb507e626081f882c305841424279a5b6083a10fc3ad1241085e2c086c707561642107c65f0cba03320d0cca302522eaa09ec57510b1031e7f683c280fb119445f40778dfa031c06483a91135008603b820f00ee239403e8021002206848f386fb155a06c4390407d827a01f4676413d80421bec008807722ca196c862807d03ca04f2010c0770042083e37b8372804300841078317042e01da107c07d00ee083c1bd85430676271210bc23f1dcd083e03b820f0d7e0c5c01088e0841f01dc2bd80770df6079417780110b2a01f409e41e38df6196c95b812703c609e422f402180ee1a7c35b820f071a087c13d82170c720274405802105aa0aec124869300623e5213dc01100fa087c1b2820f06f6179403b82ef06820cf210fc20f06ca179403b838d00fa004434f917b08fe18e42bd813c841f01f401380770af613620e5c2110c7a2a3a03bd05b00ed043620a91ae80ef01f40868077094a17941c6869f03960c5c4ad841f041e0e1416f8cec8397004425285e500ee043403e85d319da06862b584e2821b129403b838d00fa1a7c23f83db19d901de252807d0bca043403b81cb042e0d7431c8295003609ec30a83f880ef129403b838d12b61794001407780fa043425285e50022068419e8077027a087c1a0c543067733640948bc8827b01dc09e8f2a843f1bec2ad8341215d04f603b804f229614fc5df8aff027a33e203bcbf9175a30dc5788ccf06de01da0d0c4a5071a068410f85e500fa0fe413d421f843e18d42e3833a821b12941c6869f08fe0084086836509d10086008838d1f7e085c26f802089d312942f2807d04f620fc1fc44dd887e25aa1bdc37b1425136603e8742894b004403e80270e86156c24084a4894f488c12d44a58df613e42ad80b30d1e203c296429792aa1992104c6f90c9a0a5c10444638c46187432f8fa086f72eb40948ca48683156c37d817708c60d02172c24106f6))))) (q (q (q (ReplayFast.packedGroup 6 0x23fc106cbf50a86302204ac31300b2081404a829282370164102862b07a2117408d81ff852614a43c5411b80b218c4013807d07a218ac22e81fb072609ac10282e9019e0da43bd91ad1402046c3cf814b102a41e42cf866903fd07ee2cc826b062608142a782c30f561eb418688030f1a0ca47b98293098e19a466741f183e2150c68241f191fe3312086c059040a0dac8d68eb116fe150c5c1407d80fa18ac318863508721a8c0328ced11fe17b422d407d804e0e2403e8b0119d901f61ad8387004d0166086802700b201f40f8863903f607847f881d3039a1a1c107823480fb0164013810d047601f41ad8cec83e3043431c8059004e078437e8ff10d121a141ed83d905ea0e120e0c3bb17e50436086807d9ebe016603e8059042503de010866e80b303dc77083d50042009c04e8ced003e0e3c5b383d100b220b41ee8263020a223c0c887470f7d0166189809d071e080c1068219235a12f43cc83d907b64614453890d04c60e0c0a5819100b2041435d81c107260e3c2d881b706060ba448681f1097a46a429c846106390f7687d8799230a0c4c1c7882d1016098c17483830606052c0db85b087ab03dc1ce80271dc20f441b283ab80422d9a1b2c395038103de01380f70412244462140f7804e03dc104835b86e61a8a07bc065004e082405780f7004220e41988b6906e607041ca84c2842701f4086c715021a084c5758635037e019423285a308c50d2632c87370d26423c1ec849c84270dcc08641cb8c62005c300410d960e2bc203ec21300fa072c013810d15d62d140fb826782b20d12086c21304ce043403e85ed07b9099e7ba8266868b167c33f42d58dee01ca133c21315a6009c0e583ab0dc60e54010867500fa0f74189826715d60ad62fd806284cf1ac434d8635168a42240fb85a112b2080c0ac84bf227203ec38e8539036e11ba119c159097e207a109c4ef004d084610685ac8397009c277871480fb1a6c37f807d1dc5056e48c850c821b2c0c2a18aec80fb009c1c787150dfe3b34039ce01037a1472026c203037d009e0ad83491512013403988d50d3a18d436f86f7004e0194252865b06b501ce026821300e6008425c831102b60d241b980270d361bdc92d86df151e18e4086820500fa0ffc47f88f90422204c1688a6a80fb008425c821306e6009c34d804d0dee1b7c31c810d040a01cc0ad834905d620ec535404d809a23540108373004e1abc4c683650cfd01360ad8b45151207dc25f821300e6008425c83110dae013408686dd1ed2056c5a281f7046600640ad8b450db60d24544814b01fe29ac25d81cb00fa1c5a0e5c211151e072c15a42339512056c36e802109720d2440f8539151e1154119820304ce1e7c40a89470422168423485c084cf084c66f807284670d2484484f70bea08420fbc221129e12ca0adca890c62099c11988d509ba07dc25f849d0ae2056a119c63104ce180410885f109ed084e7ba80af004d04960108390821304244fb8a75020e2cca006c6370d3a00341a2821b04261c5c95a92ab0d1a104c87a8551009a049435a82d505ca02dc17988a0824b1c5c092406f89e61424037412580ca04543a882330bea1eea026c21b0aa2049495a868d04121c5c28e86cb00990aee34e81e08563108c00a8576846722cc3a8420992ee02741c786370436084c15d4115982a082408a823318a60ac45e98395004207045b942b1822a13641c9820900422dcc1198c530383070408290fb0f321e6c8c287bf10ce153a0e0c09d071e20040c881b7038108260108b730466314c58884011a2a43c48d6879b0f7e082469082eb10760ed45e9839309b108260108b730802345487891ad0f32461458886f9041212b468f826b07aa0ac42a744ad8fea08260108b730802345487891ad0f324614588823318a62f4c851897504c6347c32086270d1a07dc1044401895a008411984011a423ec41c88f8b1352156c89c84dc880308cc62984011621138e1198c5308030bac2008393072a2f4c26cccc90a8614fc684876f19ed10060108b730466314c1da87bf0f52153c131826b1a3e33242d18045080108ce08a8233095b34242a18cc887ab2c441358b7321e20f52119c3890e1219ec64984a1046510fe46183730e3110a62ad86fb0d121a1429a84f50de206c417386c6884f0084055440f87da0b743e3808c874b122c489431b88522db20b6c649165d048e091816c846f105c11b824b0e7108de2e68e6082bb182422c4029874a1c241b4872703520da4010815d0052021c11b831a87834424291438787121a7443242998782326449f88cd053213b42c9838685330f0464c80af00c6019438b8203173e1a9c36288370f36337c14c43e78b421ac436843c198c23dd45cf8a030a86320c1c6ce19025201ba15cc36b09b10a660108b4080df0ae40378c1906f631a414c8c6f071a31c443c864d00c90e360378f5f18310a660378c1905323d7c6384299853217cc635406f80de0e3456c435f84d6293c87d406f87820d7c62a892b0a8614fc6338c650ab601ba1afc35f18da0dec63483c1053231ac2ce892b172601941888c71109a18ec3e18be087830e3456c835f18da2f8413583c0871b0d7c5f0838d06f631a437b86b5048e2e4c53b85d713f10d7e1af8c6f053231ac1f385f318e10d7e326835e87cf0dec634892b07ce) (ReplayFast.packedGroup 6 0xf1205dc65501a2207204dc4cb099e10dc24a901680fb382c392407b87da1022008c09b1c4a04fc05d8fa50b1a01ec0ef809b1c4a04dc7968011023901ee0b380bb1f4a163404d8d79019e05dc0c28f7701b2403c7b2807b1d92026c712803701a2016486984a9202e121c03e40d9804216341c08525063218d45808358819f026c0678e24813701ec05d8fa500b2026c29d80c5a1ba49d400c80c50b1a0c641ac90d309521e441c4848703220594139851c818b16340ee81df0f223d4c292409b81ee031203dc0bb1f4a01ec04d80d921ba389207bc1392029036605d8fa500f6060c067c1371e5901ee05d8fa500b201d4712807b03ba163409f407b80ea3894239900f01763e940ca81ab035e06b47bb9017201a01ec09b8f2d040e402423680d9058a404c1f6847d240a0b7205dc0bb1c4a04d4062c53b1e590306028888b04a2439a05dc1b700ce10f204ac021023901f6207901280e73894225901080b303bc074825e80671bac806402788d2404a007c0b90066030400780c500fa0164039803304d64a6c05d80950c6a0ba418a80270dfe19e431d87c30b3a3fec329892680fb00cc03e4095806602e405d80950183008447940bb817601941d5409580421bfc31880c5001e0164039826b25360ba44ba87ad102a00cc46d8f7120f101ce01980b90176019401387410156117431886ff1ff500ce05c800f067e00cc05d8065004e01cc7be874101821172039c09500e6031405c80590176003c03289750f560c3475883391a06072c51c80cf0c410256039800f018a02e401980bb00ca016446f80951dc2310c1358a39040a3ac43cf878d102a0a4c1b1907880e702e4007833f006602ec032802700e610e416a83ce80e700cc05d806501ee1a940398ee081ef3ec431a80c500b20a2405d800f067e03dc08680731efa033c22d40738df2003c19f803300e6009a086c0c5001e02ec032805908ba033c08a40f791e2208c30040cf862a09ac2ce929b06c61f0a062c0b9004e02ec007833f006601940ad842107a2030637f8072817302e407b8027017602e4007806507a2056c333831101822d1406283250406099c25940c580b200cc05d80b909560bac03283d10f3e1e6c38f87bf076a0e4c436863b0cd5030605c82b5038102e601980bb00ca03147708059012a02e406092b902960d1435240b980b202ec062809504d600cc00780c10f561eb418688151d6246b47eb8c43040622f405c40c580b20a2405d800f00ca0bac1ca929b076a09ac28787bf08ba1ea41bf814b06890306060807d804201f2060c00f01760164175929b04d6109a05dc059051218ac01380c108ca03142d18463063e01a425282ed017503160608839001e00cc02c80cf021a031405c85ed1885043606780c1107208342f681c0819f01641448027018208bc315800f0066108446f8339066e0dcc3d583cf061a1bdc7588ffb11e50306315800f0066016401386a502b60e5406086a306e633b437b8ffb10be08147bd883b08720ba425840c1801e00cc352815b072a016414480cf059210e422f83b50f7e00843cd885f018246b2067c15b00661a9400780590512098c94d82eb08721be417840c585d60e543d38336801f003c0628505004e033c1ce806506e608cc2618b4503ed033e019800f004e0b5428240c5801e009c02c82890a0a00cc11786f900ca06f433f839c817300cc4924095806616aa007c0af001e1be404a86b519d902560078631003e180437c80af0d6a009c2f2805916ce0f4408a8095235a080c10283491a05003e057801f006601641448027017203147ba8ee1079e0f4408a82eb0bda340c31a81f71ed200641198159050a0cbc22e907104d6003c31e851f0226080c82b833d0cc9031605780c4817302bc05c80c59eea33b205cc01f00b20a2441c80b90d3a18d42d081fd0b82104c2088201097502e605780cf018a02e2067cf75079d03160628059040a02bc0198f751dc20f4422e82eb03fd031605780c4812b1e648c2879f102a33b41e88059051208bc22e859d04d60252062cf75075502e67ba8d02812b137c2a7407d82da00ce013807d00b20a2404a80650065025637e8387046218ac23280b9018a442c85a861d0c46456400a403380660eac1ba8f5d012a01641448229004e061c4318033004202ac4798355062a033c04a805904d60df43d6881500663f5c47f8926819f1c0c013838907260f841ef86af0791025607b8033804e0e1c1918027071200cc681911706ea009c02c81c110c6033c13583890d5e025414a8430819f423467f4095804e01641c481c1030e0ce419191170572130c43187ab0f5a0c3440a80950a8632fc1358fd711fe32f204accb32116289a019c0270712025437e86df004e0e2403e80951602016414483d10066117413580cf03f60e4c34286d307161bc42b581130a3e3632019c02700fa01641448095046208cc05c83c3003e106c019804504fa04343428490821b009c1c488528173074c05c40cf804e0e2404a8b0107a20c4c03e802707122c0402c83d1019e0e4c3b8845d0b3209ac74182c2819f01f401383890e0e42d48478c870e0e05cc37783d905f5025608d8059040a18ac3188213062607c413580950726412204ac05904d6025417480cf021a1e7c40a90790c7621b20f8c7410bda07c2109c4210bda)) (q (ReplayFast.packedGroup 6 0x3f440f58fff053e0574140407d810e404c02c82c505820b1c8068fff203202142468579095101ee8778729027d00de025807b02b600da03dc4cb09a61354808404b810e404c0138f2d01824054025847b202201f404f8e250072051c391914700f6403c1f9809b23c901ee0608087202601f480a80271e5a027c7128039028e1c943e484c500f5027e0609223201e022e0138f2d202a131400880f300ea15fc764407da02a114c7129223089a403a025c0c1202a012c2298e25019e030480a844d009702ec80c807d201a066c0609015202e021c809807f004e3cb402c804b1c4a00e406b814702261c9439482cf0e621db400a808b03663b247bb8169028a0372025c0bb203201f480680c1202a405c0439013004e3cb402c809f00960b141679009002a09440d98fd11eee03d40b49223201e16dc1f68143081a1f343a5409f818240540138f2d0022034c06d8ec9201211d412884731fa2172480785b7098a2832025d0170176406424c807d201a066c043901300fe009c7968059239646dc3ff87310f2e1d9c0458ec90102012c080816702d2027c7bb82890366033416d90ad201104060cd8087202601fc3ff8767002244dc086857902224022045c19b004e3cb40088175011604340e3828920120ec400240bb804e3cb40808ec902ea034c03e900d05a6066c0609015010e404c03f80bb1c4a0d448b540bb8176033a089d121028d040605d80dd88e6403a05dc0c1202a1134043901300fe030480a807d201a066c16980531c4a009c79684c5080a02ec06980db1d92402423a82511fa2172422b40bb810e404c03f819b05a60fb40138f2d098a011c8b587cb0811014e22780d72242014a03ec0c1202a021c80980271e5a02ec8078047098a0fb406e8e25089e01f402940dd804e3cb406090150176403c262901700220164080901901ba0abc76480830afe03d47bb4101804e3cb405d900f008e405c0da80590916108c7ff80c1059a0404132808301023ddc8378ec8820340247ff80872026182c31d80271e5a405480784c5089a19a414c88a518bd02ee0b980c1202a114c0138f2d08e63b240ba80ba8183044c80b810120220304221900e8183405c02c811302024044060844b1c49044e80b80271e5a0044089812b1c4a00e406b806d0e4a1cc4239811a825701640608113810e404c080901107de11ec8078165085a160408980d701b6402408882368227122c04390130202404423d83ef201e044c3b4874f004e3cb403f801100b206648e582bf01e604ac0b58081019a0e940d9900d1eee0e5c8c8416b80b2122c04385811f3212a20b2c0872026040480883ef0fa2044e3e480271e5a011c08941398f92044e1bd840a8203016407fc4db092a16042548dab02ca146a043c0ff1f4a04e404340ff810e121c2c6831923c5030e0dc84d30eae1f642124087810e11b47644087a02a009c7968011010e3e94234900f098a1b82043d015004e3cb407f8e2501a2021c0808f76810f03fc7128011202a021c80884490caa1ca43f687250f921c8c3e7845502ee405c0138f2d0a6211a41f2900f099613141f5817f085d021e22a80ff02ee405c02c8e25202a044c7bb8873035e021c2c380c3041e140c266411381a2009c796810182de044a07fd015004e3cb40088d7903060fec234900f098a42f40be84cb01fe3ddc3fe87450bb503fe88283fb091e43cc4ce90eb010e00b400c810101fe13940b588728307404480a80271e5a004402c90db00a21104807417f881a17bc28b417d804e3cb480a8469201e13141fd848f21e643ac0be878e82ef3894068817682fb149c0138f2d002214c47bb819f0bd505de80990151c4a009c7968039002211a4807844f00da1c8c8a38644817702ec0b9d2231c4902ee0138f2d007e004405d416d804e3cb400884cb25b105662c681591f4901e603c80271e5a004402c80f3034e1cf48c082bf0e9e1f5c39888491f49059637f888482b7009c79691e5259a1d3a09cc0271e5a11a42368139201e3b24399873522a61db40b68f7702b60594875416d804e3cb400880f50bbe14f4116415b804e3cb40ad81b30a621ed40b2c4cb23c9056e80880271e5a004480b819d09a646020acc0110af216040e4819d202d04fe01387791e5904e60138f2d08da046e4248ec882270514234900e821b036c90940f7890e0fec2368fc908d6100a042c059010a0abc80b80271e5a00442aa848d1f4a0f2c06d819d1eee05a429581c92512190a06cc52b1d7d014e01e8146808718d40314027812a010c80780271d92060c7d2817d1eee065c0c4800f02ce15e40088d7900a6389401e80d703921dac8c9806d089e247480a4053804e3b24029805921b5010e013803788e63b22013c0f71eee05fc0138fa501b23894021900f001e35e401b901508e20a6a01bc167006e03446bc8471011a433439a90170eda15f207bc0271f4a0364712803701a2003c0b3857900221b942ef40278086403c0b3800f02ee3ddc008819f0b0e163480b90150f2a1d3c89d81530a56009a06cc043019f488c8074043808603440698e2522fa3e92021c00f01b2405402181670af200442c680ce81b3036426790170086059c00785790022023439a876d078a161c7d240d98086059c7978167001e15e400890ef0eda176c1e28f7702ee3e92067cfa50dca) (q (ReplayFast.packedGroup 6 0x156c37d83430d6e006481681b124de14dc349869708da11a48838027000a0a9c048832d053a084408e87d30fd6095402f40278ab6002c37d85130d360d0c0d88537220e11b493780b5024e006401a8047004d00d600586fb0a26156c1a181b10a6e11a4235895900c61a6c883846d24de12fc09380f7032a00642bc852700fe02140b384ef073644a408f91eb006a07940a4826d0116024c397922f02a602366f984431be9022e6df84431b81021600c800b0ab61bec1a18127036249bc29b846d0d36441c04a807f800e009e3f58603004209144b1802680171284005855b00fe0a5c81689551c8e02143634087810e49fc55540878be217d45574085836209d2005c00b0166156c240407f8ab6121c246855280e706c4363400b80161634395405593922afc0858af080670cac264402785660e42005c4a1004e156c0058e470005008e0108376801700641d781ad003249440d68393004e002c02a82e30ab6006475c802106ee097c2ad8eb9004200641bb916509ea1a3c937814b0a6649e412c80230406045401991890661002e7cf800a80ab13d4347841e801703ac2ad86fb0b221bcc34782db0a66124c00540278032156c37d80270a6e14cc0d583f8804f00642ad86fb004e1bcc27a868f24de3ae401083771b36257c032811522ca49e43fc82e30e71009e250902d0926009c0e7814d0cc9002e816855b0fae002c306926e804f1bec00680270d1e49bc010801903ea05ec1c840198936156c03981d703a2015437d902d102e1bcc0ec80cd0b221a3c93791c30032028434282db01e2391c2a4858d08d625a423c90db1fc901ce251807280fb17cc2fb829880e702cc24d80730ab640b43b1889d1c8e1202039d02d00e501e6032811480e710a40f04039807201cc4e5807d13a200e42fa807913a501f62fd803880f301e403dce19001d01ce03989d880f3273410b82210c6a422438083e7110901ce2ff89ca80e3488c93a85c880db112c7a44067a336170a02cc24509c1014e28981da8097159c1a0404780ea1e040c5404580ea063a01fcb4d21a2003c471803f166201142748b1e807f00fc31a869d12ba0f1a022c065008e00fc2d1804504c60c145934047969a142414c403f86e62daa01cc9d7006f1284007403180620074113403396d20c6a013c55b09ea0b9c2c840238046173c3af4015816e0b6c96a401180220054807802308a23892008c0271e5a008c7128039002201c40439013002a403c1f680271e5a008c712803902721c9200ac0150066132c26a40338046389400a80872026009c7968059091213542398ec901a200cc229901501fe405c23e81a702da01e43a78f7722760362019c0271e5a03cc00f80231c4a004432a8723228e04b496581a7201a405c132825e804700540118fa50066163418c90c28067488c0138f2d202a403c2628011089a27da00ad01100463e9401b801509a240543bb80231f4a009c02c80c4802b00dc0138f2d01e6021c809901107de11ec0118fa500fe012c3a787dd0e6219c422c85270c12005480b852b1eee00cc0b381791d9200fc04680d501261c3c804828903ce09a47db8ffe8067008c7d281ab02be006486e4015a022021c809804b0e9e1f7433885270eaa48dc398913b00463e9402c81af008e00547ff803300a61bac80680670baa3dda033c2cb0762067c1bc839e8067059c03380331eed019e0b380231f4a009c796808302f21ecc7649009007e1e12019c0231f4a06bc02c80151ffe009c79680f320b200ca023d011010e404c1f7847b008e1ce42194053804615347d2404b810e404c808804707de11ec21980271e5a03cc00880590372176c96590171eee403404182af0e71011e0138f2d01e6021c80983ef08f6008c7d2801100b235e43e887d50fba43bc22c92d30372176c9658609067e405c7bb900d01060abc483814f1b360f3437480c6806f40440439013004e3cb40088e250072011c039803724a9011e0238e252022132c2699017089640440118fa5010e404c00883e50a4e11cc3388ec90fbe464c32a4047804e3cb4712803901e6021c809901108f6008c7d28011201e24240618047202e132c1f285270ce21f7c8c98070808f011c21280378faa1f64877872d01464602011c04b033a009c796801100fa008c764884907e21ccc2a5915323c9008e01b80232022019c03a8908804701ec0298023010e404c025847d033a01fc02c8d79010a05b4877873f01ae497c71240678046012c0ce80872026019c193916900d901f60439013006e403c1f6804b08fa09c403e406d80da4952042d0bd07fa00bc2448475010a06040b1408585361b7c25486ff0a3501f601180872026012c23e819d00fe019c8e5407b810e404c01b900f07da012c0138f2d1eee14ac32187650fc60b72033c0d301ae3b2403a8e2480a7008c0439013006e403c025847d033a01fc80a805301163892011c0671c4a01ec02c84cb00da404401190bc80db134c0254067806e403c228803700ce01f403d84cb014a009c796900f008e004403687290eda14740ac81670042042203ece25201e009c7968011202a131422789f680f70afc0439013006e403c1f680271e5a011c025847d033a01fc00880f323ca41543a787dd00f638940ad8ec9010a4024160807d1ffe0964151827e810b079c043901304a2) (ReplayFast.packedGroup 6 0xb4201844300b335cc1478d88805b35c41478d8680471a7436c8016802b005401682f7060e007c011404f80b211440274059814a34c40a08d5280471a14369813c802b00b400a801f0db2180200ac015005a095c05886870d0a03bc0539175061d005600a802d0d3a1b6c369869b0db21a7c037887700fa06b40d880231ac6030c09a86c900b101f61d088a680df0bcc17f802d0da60d0c00f8574802b0054016868b047e04b200ac02d0d0e1a1403780bd01960052037c02d047e1a7436c80170d0e1a1450d4059823a02ea016c02d0d3a1a6c001402d803e01bc02c80e7005a1a1c34d86d905f209544178d950022174408a806503de21c430e406f80b2039c0078563083a436c00e859a80b31a6c0128115005a0c24185801f018a0164101825d014220a202cc3010d0a1a2c02c8829049e34ac6b485d10b9e35cc6bb849710fa0d8409d81ad1ac1016634e86db0da61b6434f825d1a5e13e48f58137017500b6124824b05ae1b6c369869b0db21a7c69780590482006c016811f017604dc031c02501890166185801f0141013e0a88d28808701bc031804f0d62003c38086cd1c32010c844805912b101be007806f001609ba037c04f1ebe01bc045804e80df013c7ba806f001e002c88f808480df008403e804f00c6030418a869b00863da43f58037053201fc35786ab0b9601bc59482eb072a4a6c08c83b504c602ac3e0895f00d2168c38b863f0f4a1ec415288b510de0d1c07d85d11e7204dc726406f809e0304037800f015e046a060c00f17be02be005812e80df013c031803705320bac34d80430fd601fc3578395023201bc1da87bf0f36422c62f407d8086013c34d8ac1162a2e1c3578063006e01fc14c87eb16fa01bc5ce859d0c7a0d7c0858b9080df0bac7b485a30e2e18fc15288b508c6080c43791ad01f61e6c9459084809f00940078c630a7e002c63d403f801e00946618e19007e28345d38129193d00fe0128f751985009600780af007e009425086fb00ca00240f182470869009625080af009e002c0428065001217fc03e802519e9013e05780650942002429f80250181013696d84a306ad00fe1b9800b0e0a1bec33d8009024a0dcc00580d90e0900ce01980fd001e00fc00580210d5e42ea01fc0210d5e1adc00780fd0066128401f800b0a7e17cc5ab403381fa003c00586bb0d6e1ae4019804f094201bc026807d024e1c2c3cd853f01b9013e007803300161ae41b9894100661aec007800b06e6089401980fd09e6003c02786a100160dcc08b8de3107a1f1441a879d106e1ea43048e75021e239c182882704f647da08bc009001624da019c00f0272013c35786b9001612bc07e86bb018a11e408580330266101426487e90f42422c08b4033840600cc202863e8273003c25086af0d6e000a027c065009d04be29f8084809f003c250800b0d5e013c35786b7022a003c005812f0bea0212097c53f01fb003c35786b7094203f408a8ccf0bea318a07ec00f09421adc060c3f700fa17fc66340b583f20b92004c0090dfa003403280090e2e00242d1863508c611a477d4009801e04bc43d83890dfa002405a80c9075203042b3876310b21bcc13b868508fd002609781d70dfa03f409c86f30aca002209cc87b074e1b1a07ec6fd03ae0e2407e82db067504be04d83730e09004e010831708cd00261c4800907c2004c42e410f821e247a096c6bb075a0d82095c6391bf5049e007800b1279044e089811b015e30da08dcf750227044c61b8037186a17fc60b411380f62e244f6812918510436225841880c3003c8b291e7072615840868c6300c20d7432681150bea333a030c6fb186e0a2466684a1199e0bac1da85f50f7e04543d4881117f20dbc030410d92c2003c1158021169e003c0d48bad0622459431d91e707262fe437e828912c233341b782c30b3a04541d086108213159415840d5806e0352080c1b10366391a07fd1e909820a1a07bc0a710a103ce0dd8a9481e3261400781c519aa288c09484eb17790356042802101aa2d6c4c28caf0542003c0e284ef19aa2bf427882050b72288a06ac5fb010b035404240eba10e33a206ac0eb01aa082406c8c730a8a29e206eccdf0d59036637d800c81ab03ac06a80dd01b217e45ff8c3f1952151c54c8365015e2eda06ec0d9057619841b980dc81ab035463d40eb81d6035406c8c7b15b6306c5f182eb01e2080c41d80af172903c606a8c7b037e018a075c1a3070e018a06eca1f176e0d3465440db9496151c5a140d980422cda06ac6f718ae1ad45ca89fb0a860e3463940d381a60a3c1488d8281a735ac1468d6c81a31b4c36d83e31051033e8f88333138d031e667853f001633ea062c09b1449027608e809d2099030e02d807e8183073400440bb9aa21b7a05cc3a30ef902ce1b8857281530b6c1a740a59c0604dc78e40a3871e02a2050c62507721964066409f93ca14fc4f3809b8016003a049c0930e021a6c0488095801607a2049c00b088901fe04289f7017214fc03f408b8dee00340314085806e0a6203fc00b13f501ce0058894807f00fc5bc405f9062127a023c58f090900d6107895e803322b4474919c8017002c32b86630ab61bec1a1902d003201cc93740198032002c1b384b70a41009e09188c30bf604ba00cc00b0cae198c00c902d0d8d0066005869b0cae)))) (q (q (ReplayFast.packedGroup 6 0x5400781c502523342018c00105120054011802f0d5e0ec401b8e01008203c4175803b0b4618a40078031008e3da43f5871700ce093c0c680fb043900ee6008395076a1efc3cd908b19590056011803b1386035401789df006e03c41758045002a080c41d809e808b270c08c809e8077008c00480d50dee091c50f4031801e008c19183b100121abc7008047008a03a436e8070805f3dd4011c025001e008c2508cfa80470004004800f0df6024457f802116ba0314658810b180a43ec3cd87bf0f3e205404285fb19e60e1c620802305d62efc1da804d072633e48f382d1096a138a011c2eb072a046441d8f7b0406008c6794009801207a2008c0371779002604280210e2600243a18011001e15e4098851523761562008c0090042003c2bc8a4b153e04c428a86c5106e1f940178011150e17a488d82030d02132420388bd153100be54d80090bee2a7a004c02f00122a6c01b85f515390026004800f0e021572017c5470042047401781070012003c70c8c9b09fe3d0c1b68129174500260078519006200ec00481bb1eea04a452d40098012069201dc00901e630e2018c00f0a3202cc0048021023a00bc008803106da04a42ab403196f63c62017c02101b5008e0df871719f1005650f871714410046083810b150d00260048f5f0e85000e29f8112800300440118001002a1a7434386850d36000c12685e28047010c011802f088e3652017c043004600ec2268d928047000400a869d0d0e1a1434d80230022000c2f1824d1b31004600080110fe100b601281148047008c000801500221b4c36c867901d2213a011c02f000300c4012802d002a004436d869b0d3e094c03a80450e32008c12684a7000100c6012802d002a004436d869b0db21a7c072825322fa436c03a801b00a20af4000805500620b84140861908ed000636c80110db60af434e869b1a96353c6a980010b6e0a44586402d805a003a01dc0150d3a4b12016c015005a488c6c9402d8d36128434e8003002a03a40218011088636542ee90e6802b00dc00a40238d3e047200ac01500221a6c34e825b000608fc13088290086016c01186850d3e1a2401d848d0bba01bc1c084e7005a11e421f916d0b4a478a01dc69d0d36000c0218023002a004434386850db61b642f08049258200ec28582bd1a6e015c03c40498d0e1b6428a80651a6e187423480788077010c011801500221a7434d92c107ea142c6ba8d371b220a4403c84731a91008e00a80110d3a1a1434d869f0d12010c001808f04c2096c11f8239047a008c03785dd00b61494414804f023a00ec141880b073201940aa85fb018d00ee008869d0d0e1a6c36c80e30cee0f0430f803100ca0fd2011c01500221a6c34e825b000608fc130808f01a20054008802304b500b66aa844b1a4d008e36c80110db61a7423982bd08d21a6c001823d003e1a1c34f85250a42008c1c086c701be1774440861d087e44a40328123005900c600880d31a8234f41458d3e805f1a1436986ec805b1a6c88a40238d361494290858108390056011805d25860054122869b0d0a1a1c2f3869d0005008e011804308a2113469b8043002a1a7436d869b0d3e016c292858d009e0274067402380861a7434d8d3108a6368402d8525027616346b24015802a34bc6c9805d2586365400ec44b0085005669784510085004634d8015006200440218059005a125c2b4807f1a61004600a802d00b23e4c1f4801d005e125c2b48fa70b9643ac01d86850db61b4c36c869f04a209540118111152e100c090829f001603846c980111b0a35bc6ac80bb00921a0a02cc03b005a1a7434386850d36179c3398002807700c401d402d806200b401dc24b049234ba016c03b002a4a7401d802d00861a7434d80030e220c0408a85fd161100ee34386850bc63bdc36c8687002a43ac30e80310496090c69c8d2b08060194018801521d634d434e869b00ae26dc6988d2d0b6e182c68c40318086114401880150db243ac2018057217a00bc344805f152e0a7c0b182a90076007434f812107d24a742e580591b0e354c6ad85dd01ea07b46bd405f8062005436c8403011201f202cc031002a1b64201805721d6367c044869d0d0e1a6c30e8da300b226dc03e8d8706020cd202cc031002a4a7434386850bc500c602180150d36114c22585211b4900b602180150d3a1a1c342869f051200b401882511e0a090c7ca843b00dd00b61448015005a016402f84d500fa34c402180150d3601fe22685211a6d01f600a805f09aa010c00a869b08f2148403cc4511b4100ee01e803b1ae1017e02c804300be11cc037c06f044634ca037c443089634c202fcd450896349202cc24b04aa008c02c846d1a85016634286870bce1a7434d86d9000619cc388861d00f1008e12a824b0046005434386850db64a742f1800507a60442016c02d01120a2402f8043002a1a7434386850d3601bc02c8d9d08a211346998da50496146c2f384a1000501be00a86d90805017e021844b0086111c22184170112005434e86870d0a1b6c34d869f01de01646988d711b42092c28d87810b1a179c6bd8d53032635942e881750e35016617691a0805b022402180150d3a1a1c342869b0db200b4201805908960bb4037824b00a2179c02f800300ca0454339871080df34b41478d2a805b022402180150db2) (ReplayFast.packedGroup 5 0x14643808003000a11cc03a8053026a0792002c18b000e020c363400389421c0470085810b1a1abc2c880011d720014006848d003e008c0058009002e0bac00140238d5e3c5c94580750d6a223200fc87b10b2038c8c540179eea380428c800b001214fc0d0400d80021abc70085810b223ae4002858d00161fac0068017012a087400f898d05420bac0d2401f9c02160475c86af0b220004010866d131601441c840178002002c0e1400d8fd6380400086af0b02164475c8005008614640058021244601d40748253131a436c00d839102c200bc33682b7004e070a002c48d01de227400240019c02003400082530fd50006006821b004200342c687010046007c357800b0a32016c00080211062015c31c801700560c8200fc38f20990006250801f0a321abc2c08701001600342c6803f1d721234011802b01c2000201fc02309aa43ac105400d809a0bfc700804d007e003415682ab008900fe05f80c901ed0036380803f0c72003400b403f8a3202a43578701019a02e4080812b0a0218e41c7840300ba1c040068021023a010c2418011007e17ec548400180420474021800b0d5e082c08180012566021c021405d84aa1faa026c6af082a013415981c50946019475c848d082a013435782b3038a128c03289551d7216440058701043e18e402e8dc52566017c253847680cb002c2b3810880a71abc01086b500b1013620a87010942202c04c804d001a014c0218075038a002c357870104b61ad402f8353047221d423981e5012a004401f81130bf61d22008c00b0021004e005800880030004009405f800202d202ec00101fd016e00081f280b3000413c405780023d9a02ac00124b5014600083bc809f00044ae404d80020782024c001077d011e000834a808b00048bd404180024a3a01dc001012100c600080fa805f000414d4023800205c200ac0010d31004629f8009801e008c004801113de00bc5c58e19025230e2008cf5f00450026010802300f600245a8802f163204a401c40098046002437b802f0076004400a8247158900560188129002900c6008803b005e0104022803100450106011800903aa0f5c57940118022008c01d803701e2005401786f7010a0024175800f03aa010408c812917f501060118635044215b4020403b80460354017803b176d00c627780088023000401186f701aa0024008803119de028c57b40318022008c01780091c0200c40ea80eb12ee011683e8af48063008c37b80090062091c57d4031804600dc078808500121dfc28e92830bea2be2008c02301aa00bc0428031176e00445dd877f008317d45dc4031806200ee01180d512f6)) (q (ReplayFast.packedGroup 4 0x8401f811d007a3cf48748f3f003a488c6eb403d807a4a7479f403f8002002c082804f08ea462a01ec443008500be2b08064804b00dc03b400b801e002c0174019840a46b43cf8799102a46141898018804714fc0114003804a000a01cc02500c100c6012836e805f00943a1402b804a2582013c0251949008e0128b4e803f00945d6401b804a2bc200bc02517f100560128cce801b002c04b896e8013003c012800b1eb1001e1c48054800b21ec056842b110e0b64363400381360552000c4eb006e002c0018e010a32008471790e5217a160475c848d0d5e164400087010082001434a8007008e11a42dd84d700d20a5a003c021023a16042c6800701f20854441802f031211da003c021023a01cc27d92af042a11da002c031002a047c00d83208007000c0068e010b023ae424689550d5e16442c680430a32002c0048021000a0204239807508da00ac363810100b2024c0f2800708a2050403640038042380400186af0b023ae4246800d02ce16441c989550b1a010c28c800b001215e4002808108e601d4236802b0d8e0654080809f00b2008401c81e5000e035c0e4876d0e521f840358779007a3d2c2888f49234a3d32003c007002e14ac0464017821a39da003ce6b088639ca001c6af1c02160475c848d001a25542c8858d0086) (q (ReplayFast.packedGroup 3 0xec00b801b006e00540118033001a000c2f68019005a0bbc004400d8df600ec00d8037002a044c1758033001a1bec01d802b0996018c2b385210d8e02dc2b3801b006e0054175802b0df600cc0178035006204a481b801f05b614ba011c4cb08f1007600780230025003637686f10c760e4c1db40078072006a002c03d0e12001c0768005007a148c0da81570712075c006856511390016002830705fa1c241d9889d06861614025400585ee001400e862b004a1b1a00ec2f7060e0bf418480bf1132227401482de800b001400e403d800a002a00ec04f001500161ba801d085602b40028048803b359c28c88ff06ea) (ReplayFast.packedGroup 1 0x7800100420074005800f0df6000c01d8011000e009a001c00f000a004c29f86fb0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34257 : (runProg 6 (evenMask 217) (s34257,get4 s34257 0) p34257).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h11 h28 h30 h46 h52 h64 h75 h76 h84 h93 h100 h102 h104 h106 h116 h127
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s34257 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,Z7569,(R u1 Z4 1)⟩,⟨Z859,(R (R Z4844 u76 76) u100 100),Z859,Z859⟩,⟨(R u65 Z1703 65),(R Z5562 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 (R Z2688 u20 20) 52),Z6784,(R u52 (R Z2688 u20 20) 52),(R u52 (R Z2688 u20 20) 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4042 u76 76),(R Z7755 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1072,(R Z4999 u100 100),Z1072,Z1072⟩,⟨(R u7 Z1995 7),(R Z5689 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2947 57),Z6878,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4364,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1221 84),Z5292,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2252,Z5840,Z2252,Z2252⟩,⟨(R u126 Z3302 126),Z7056,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z686,Z4636,Z686,Z686⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5423 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u104 Z2485 104),Z6446,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3519,(R Z7333 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3825,Z7606,(R u65 Z25 65)⟩,⟨(R u84 Z906 84),(R Z4879 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1773,(R Z5593 u100 100),Z1773,Z1773⟩,⟨(R Z2769 u125 125),Z6806,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z302 7),Z4102,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1107,Z5036,Z1107,Z1107⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5756 u106 106),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z3018,Z6917,Z3018,Z3018⟩⟩,⟨⟨(R Z491 u106 106),Z4452,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R Z1282 u93 93),Z5325,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z5866,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3341,Z7076,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z719 7),Z4698,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1578 u63 63),(R Z5452 u100 100),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 Z2535 121),Z6614,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3570,Z7387,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R Z7648 u28 28),(R u1 Z41 1)⟩,⟨Z969,Z4929,Z969,Z969⟩,⟨Z1820,Z5630,Z1820,Z1820⟩,⟨(R Z2847 u63 63),Z6825,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u71 Z327 71),Z4248,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),(R Z5210 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2131 u106 106),(R Z5776 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z3060 121),Z6950,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z557,(R Z4506 u100 100),Z557,Z557⟩,⟨(R u11 Z1355 11),(R Z5360 u100 100),(R u11 Z1355 11),(R u11 Z1355 11)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6058,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3388,(R Z7131 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z776,(R (R Z4774 u76 76) u106 106),Z776,Z776⟩,⟨Z1635,Z5488,Z1635,Z1635⟩,⟨(R Z2607 u116 116),Z6724,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3616,Z7465,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4004 u76 76) u100 100),Z7705,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4963,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u102 Z1902 102),(R (R Z5669 u100 100) u106 106),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u127 Z2868 127),(R Z6847 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4302,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),(R Z5253 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2236,Z5809,Z2236,Z2236⟩,⟨(R u127 Z3245 127),Z6985,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4584 u106 106),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1393 u75 75),Z5398,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u127 Z2433 127),Z6294,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3446,(R Z7297 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z808,(R Z4806 u76 76),Z808,Z808⟩,⟨Z1655,(R (R Z5523 u93 93) u100 100),Z1655,Z1655⟩,⟨(R Z2660 u116 116),Z6744,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3666,Z7506,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3793,(R Z7578 u28 28),(R u1 Z12 1)⟩,⟨(R Z887 u20 20),(R (R Z4860 u76 76) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1734 u38 38),(R Z5567 u93 93),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2719,Z6789,Z2719,Z2719⟩⟩,⟨⟨Z247,Z4060,Z7770,Z247⟩,⟨Z1076,(R Z5014 u106 106),Z1076,Z1076⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5694 u100 100),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2952 121),Z6887,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z453,(R Z4396 u93 93),Z453,Z453⟩,⟨(R u84 Z1226 84),Z5298,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2256,Z5845,Z2256,Z2256⟩,⟨(R u126 Z3306 126),Z7060,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z695,Z4654,Z695,Z695⟩,⟨(R u126 Z1542 126),(R Z5433 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2490,Z6466,Z2490,Z2490⟩,⟨Z3527,Z7344,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3833,Z7619,(R u65 Z29 65)⟩,⟨Z917,(R Z4884 u76 76),Z917,Z917⟩,⟨Z1782,(R Z5608 u106 106),Z1782,Z1782⟩,⟨(R u126 Z2803 126),Z6810,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4116,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1114,Z5040,Z1114,Z1114⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5762 u106 106),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u57 Z3032 57),(R Z6922 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u11 Z503 11),(R Z4478 u100 100),(R u11 Z503 11),(R u11 Z503 11)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5340 u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u46 Z2304 46),Z5970,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3355,Z7089,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z725 7),Z4704,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u127 Z1589 127),(R Z5468 u106 106),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u121 Z2544 121),Z6650,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3591,Z7427,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3955,Z7661,(R u1 Z45 1)⟩,⟨(R u84 Z1001 84),(R Z4942 u106 106),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1827,Z5635,Z1827,Z1827⟩,⟨(R Z2851 u63 63),Z6830,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4266 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),Z5220,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2160 u58 58),(R Z5781 u106 106),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3116,(R Z6961 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R Z572 u28 28),(R Z4558 u106 106),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1368,(R Z5377 u106 106),Z1368,Z1368⟩,⟨Z2401,Z6086,Z2401,Z2401⟩,⟨Z3415,Z7145,Z3415,Z3415⟩⟩,⟨⟨Z780,(R Z4782 u76 76),Z780,Z780⟩,⟨Z1640,Z5492,Z1640,Z1640⟩,⟨(R Z2612 u116 116),Z6730,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3633,Z7475,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z152,(R Z4018 u76 76),Z7719,Z152⟩,⟨Z1030,(R Z4971 u93 93),Z1030,Z1030⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5674 u100 100),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u52 Z2885 52),Z6856,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4316 u93 93),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1182,(R Z5270 u106 106),Z1182,Z1182⟩,⟨(R Z2240 u75 75),Z5819,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u127 Z3256 127),(R Z6995 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z653,Z4602,Z653,Z653⟩,⟨(R u84 Z1425 84),Z5403,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2438,Z6350,Z2438,Z2438⟩,⟨Z3470,Z7303,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4819 u76 76) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,(R (R Z5527 u93 93) u100 100),Z1659,Z1659⟩,⟨(R Z2664 u116 116),Z6766,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3715,Z7516,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3803,(R Z7590 u28 28),(R u1 Z17 1)⟩,⟨(R u84 Z894 84),(R (R Z4865 u76 76) u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u102 Z1744 102),(R Z5574 u93 93),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6795,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4076 u100 100),Z7797,(R Z271 u38 38)⟩,⟨Z1088,(R Z5018 u106 106),Z1088,Z1088⟩,⟨(R u71 Z2018 71),(R Z5699 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2957 121),(R Z6891 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z461,(R Z4404 u93 93),Z461,Z461⟩,⟨(R u57 Z1239 57),Z5305,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2260,Z5853,Z2260,Z2260⟩,⟨Z3320,Z7068,Z3320,Z3320⟩⟩,⟨⟨(R Z703 u110 110),Z4668,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1547 u93 93),(R (R Z5444 u100 100) u106 106),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u104 Z2500 104),Z6518,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3545,Z7363,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3841,Z7634,(R u65 Z33 65)⟩,⟨(R (R Z941 u3 3) u20 20),(R Z4890 u76 76),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R Z1790 u3 3),(R Z5612 u106 106),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6815,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4204,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1121,Z5045,Z1121,Z1121⟩,⟨(R u57 Z2091 57),(R Z5766 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3046 121),Z6928,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u11 (R Z518 u3 3) 11),(R Z4486 u100 100),(R u11 (R Z518 u3 3) 11),(R u11 (R Z518 u3 3) 11)⟩,⟨Z1326,Z5349,Z1326,Z1326⟩,⟨Z2336,Z5998,Z2336,Z2336⟩,⟨Z3373,Z7107,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4739 u76 76) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1606,Z5478,Z1606,Z1606⟩,⟨(R u121 Z2551 121),Z6716,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3606,(R Z7446 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3986 u76 76),Z7674,(R u65 Z65 65)⟩,⟨(R u84 Z1008 84),Z4947,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u52 Z1834 52),Z5644,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2855,Z6835,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z335 7),Z4278,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R Z5235 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u11 Z2198 11),Z5790,(R u11 Z2198 11),(R u11 Z2198 11)⟩,⟨(R Z3123 u116 116),Z6971,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z620,(R Z4566 u106 106),Z620,Z620⟩,⟨Z1376,Z5382,Z1376,Z1376⟩,⟨Z2412,(R Z6130 u28 28),Z2412,Z2412⟩,⟨Z3425,Z7154,Z3425,Z3425⟩⟩,⟨⟨Z794,(R Z4793 u76 76),Z794,Z794⟩,⟨Z1644,Z5500,Z1644,Z1644⟩,⟨(R u52 Z2623 52),Z6735,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3644,(R Z7491 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),(R Z4026 u76 76),(R Z7737 u28 28),(R (R Z165 u3 3) u20 20)⟩,⟨Z1044,Z4984,Z1044,Z1044⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5678 u100 100),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u104 Z2912 104),Z6862,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨Z387,(R Z4332 u106 106),Z387,Z387⟩,⟨(R Z1207 u20 20),(R Z5275 u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2244,Z5825,Z2244,Z2244⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7016,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R u46 Z659 46),Z4614,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1433,Z5409,Z1433,Z1433⟩,⟨(R u127 Z2443 127),Z6370,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3491,Z7313,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z843 65),(R Z4831 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1678 1),(R (R Z5544 u93 93) u106 106),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u52 Z2669 52),Z6770,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3741,Z7540,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3818,(R Z7596 u28 28),(R u65 Z21 65)⟩,⟨(R u84 Z902 84),(R Z4873 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1767,(R Z5589 u100 100),Z1767,Z1767⟩,⟨Z2761,Z6800,Z2761,Z2761⟩⟩,⟨⟨(R u102 Z289 102),Z4092,Z7819,(R u102 Z289 102)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5030,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),(R Z5705 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6895,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4422 u100 100),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 Z1270 121),Z5319,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2274,Z5858,Z2274,Z2274⟩,⟨Z3325,(R Z7072 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u11 (R u7 Z710 7) 11),Z4686,(R u11 (R u7 Z710 7) 11),(R u11 (R u7 Z710 7) 11)⟩,⟨Z1564,(R Z5448 u100 100),Z1564,Z1564⟩,⟨(R u57 Z2512 57),(R Z6554 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3563,Z7377,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,Z7640,(R u1 Z37 1)⟩,⟨(R u84 Z947 84),(R Z4898 u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1814 u100 100),Z5617,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6820,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4228,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1126,(R Z5196 u100 100),Z1126,Z1126⟩,⟨(R u121 Z2123 121),(R Z5771 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z6939,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u11 Z550 11),(R Z4494 u100 100),(R u11 Z550 11),(R u11 Z550 11)⟩,⟨Z1338,(R Z5356 u100 100),Z1338,Z1338⟩,⟨(R (R Z2346 u110 110) u125 125),Z6026,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3382,Z7121,Z3382,Z3382⟩⟩,⟨⟨Z769,(R Z4746 u76 76),Z769,Z769⟩,⟨(R (R Z1630 u30 30) u64 64),Z5483,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6720,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3611,Z7454,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3996 u76 76) u93 93),(R Z7691 u28 28),(R u65 Z69 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4956 u106 106),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1894 u38 38),(R (R Z5665 u100 100) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2860 127),(R Z6841 u28 28),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4292,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),(R Z5249 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2217,Z5800,Z2217,Z2217⟩,⟨(R u126 Z3204 126),Z6976,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z632,(R Z4576 u106 106),Z632,Z632⟩,⟨Z1389,Z5393,Z1389,Z1389⟩,⟨Z2429,(R Z6254 u28 28),Z2429,Z2429⟩,⟨Z3434,Z7162,Z3434,Z3434⟩⟩,⟨⟨Z804,(R Z4797 u76 76),Z804,Z804⟩,⟨Z1651,(R (R Z5509 u93 93) u100 100),Z1651,Z1651⟩,⟨Z2655,Z6739,Z2655,Z2655⟩,⟨Z3651,Z7501,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4034 u76 76),(R Z7748 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1053,(R Z4994 u100 100),Z1053,Z1053⟩,⟨Z1977,(R Z5684 u100 100),Z1977,Z1977⟩,⟨(R Z2926 u116 116),Z6868,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4344,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1215 84),Z5287,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2248,Z5833,Z2248,Z2248⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7024,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z680,Z4626,Z680,Z680⟩,⟨Z1461,Z5415,Z1461,Z1461⟩,⟨Z2454,(R Z6410 u28 28),Z2454,Z2454⟩,⟨Z3503,Z7323,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4840 u76 76) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1695 65),(R (R Z5549 u93 93) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2677 52),Z6775,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3757,Z7553,Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3778,Z7571,(R u1 Z5 1)⟩,⟨Z864,(R (R Z4846 u76 76) u100 100),Z864,Z864⟩,⟨(R u65 Z1704 65),(R Z5563 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6785,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4044 u76 76),(R Z7756 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1073 u93 93),(R Z5000 u100 100),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u7 Z1996 7),(R Z5690 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6880,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4374 u93 93) u100 100),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1222,Z5293,Z1222,Z1222⟩,⟨Z2253,Z5841,Z2253,Z2253⟩,⟨(R u126 Z3303 126),Z7057,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z689,Z4638,Z689,Z689⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5424 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2487,Z6450,Z2487,Z2487⟩,⟨Z3521,Z7334,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3827,Z7612,(R u65 Z26 65)⟩,⟨Z908,(R Z4880 u76 76),Z908,Z908⟩,⟨Z1776,(R Z5594 u100 100),Z1776,Z1776⟩,⟨(R Z2770 u125 125),Z6807,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z4104,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1108,Z5037,Z1108,Z1108⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5758 u106 106),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u57 Z3020 57),Z6918,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),Z4464,(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨Z1288,(R (R Z5330 u93 93) u106 106),Z1288,Z1288⟩,⟨(R (R Z2293 u76 76) u100 100),Z5869,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3351,Z7078,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z720 7),Z4700,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1579 u63 63),(R Z5465 u106 106),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2538 121),Z6626,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3572,Z7405,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,Z7653,(R u1 Z42 1)⟩,⟨(R u84 Z997 84),Z4930,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u52 Z1821 52),Z5632,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2848,Z6826,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z328 71),Z4256,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),(R Z5212 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u46 Z2143 46),(R Z5777 u106 106),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3071,Z6953,Z3071,Z3071⟩⟩,⟨⟨Z559,(R Z4508 u100 100),Z559,Z559⟩,⟨(R u11 Z1358 11),(R Z5374 u106 106),(R u11 Z1358 11),(R u11 Z1358 11)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6062 u28 28),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3390,(R Z7133 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z777,(R Z4776 u76 76),Z777,Z777⟩,⟨Z1637,Z5489,Z1637,Z1637⟩,⟨(R Z2608 u116 116),Z6725,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3617,Z7468,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4010 u76 76) u106 106),Z7706,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,Z4964,Z1023,Z1023⟩,⟨(R u102 Z1903 102),(R (R Z5670 u100 100) u106 106),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u127 Z2869 127),Z6849,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4304,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1172 71),(R Z5255 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2237 u75 75),Z5814,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R u127 Z3246 127),Z6986,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R Z650 u93 93),Z4590,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1421,Z5399,Z1421,Z1421⟩,⟨Z2434,(R Z6310 u28 28),Z2434,Z2434⟩,⟨Z3447,Z7299,Z3447,Z3447⟩⟩,⟨⟨(R Z809 u76 76),(R Z4811 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1656,(R (R Z5524 u93 93) u100 100),Z1656,Z1656⟩,⟨(R Z2661 u116 116),Z6745,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3670,Z7508,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3799,Z7582,(R u1 Z13 1)⟩,⟨(R Z888 u20 20),(R (R Z4861 u76 76) u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1735 u38 38),(R Z5569 u93 93),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2735,Z6790,Z2735,Z2735⟩⟩,⟨⟨Z268,Z4064,Z7776,Z268⟩,⟨Z1077,(R Z5015 u106 106),Z1077,Z1077⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5695 u100 100),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2953 121),Z6888,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z456,(R Z4398 u93 93),Z456,Z456⟩,⟨(R u84 Z1227 84),Z5300,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2257,Z5847,Z2257,Z2257⟩,⟨Z3317,Z7061,Z3317,Z3317⟩⟩,⟨⟨(R Z700 u110 110),Z4655,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 Z1544 126),Z5435,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u104 Z2497 104),Z6470,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3530,Z7347,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3835,Z7620,(R u65 Z30 65)⟩,⟨Z928,(R Z4885 u76 76),Z928,Z928⟩,⟨(R Z1787 u3 3),(R Z5609 u106 106),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6811,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4192,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1116,Z5042,Z1116,Z1116⟩,⟨Z2083,(R Z5763 u106 106),Z2083,Z2083⟩,⟨(R u57 Z3033 57),Z6924,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u11 (R Z514 u3 3) 11),(R Z4480 u100 100),(R u11 (R Z514 u3 3) 11),(R u11 (R Z514 u3 3) 11)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5342 u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2310,Z5974,Z2310,Z2310⟩,⟨Z3357,Z7095,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z733 71),Z4712,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u127 Z1597 127),(R Z5470 u106 106),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u121 Z2547 121),Z6662,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3593,Z7428,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3974 u76 76),Z7667,(R u65 Z62 65)⟩,⟨(R u84 Z1002 84),Z4944,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u52 Z1828 52),Z5636,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2852,Z6831,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z332 71),(R Z4268 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),(R (R Z5223 u93 93) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2189,(R Z5783 u106 106),Z2189,Z2189⟩,⟨(R Z3118 u116 116),Z6962,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z599,(R Z4560 u106 106),Z599,Z599⟩,⟨Z1369,(R Z5378 u106 106),Z1369,Z1369⟩,⟨Z2402,Z6114,Z2402,Z2402⟩,⟨Z3420,Z7146,Z3420,Z3420⟩⟩,⟨⟨Z783,(R (R Z4787 u76 76) u100 100),Z783,Z783⟩,⟨Z1641,Z5494,Z1641,Z1641⟩,⟨Z2613,Z6732,Z2613,Z2613⟩,⟨Z3635,Z7476,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R Z4020 u76 76),Z7722,(R (R Z162 u3 3) u20 20)⟩,⟨Z1032,(R Z4972 u93 93),Z1032,Z1032⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5675 u100 100),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z6857,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4318,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1197,(R Z5271 u106 106),Z1197,Z1197⟩,⟨(R Z2241 u75 75),Z5820,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u127 Z3257 127),Z7003,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z654,Z4603,Z654,Z654⟩,⟨Z1427,Z5405,Z1427,Z1427⟩,⟨(R u127 Z2439 127),Z6354,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3471,Z7308,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4824 u76 76) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1663 1),(R (R Z5529 u93 93) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,Z6767,Z2665,Z2665⟩,⟨Z3722,Z7518,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3805,(R Z7591 u28 28),(R (R u1 Z18 1) u3 3)⟩,⟨Z897,(R (R Z4866 u76 76) u106 106),Z897,Z897⟩,⟨(R u102 Z1757 102),(R Z5578 u93 93),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6796 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4082 u106 106),Z7799,(R Z272 u38 38)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5019 u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),(R Z5700 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),Z6892,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z462,(R Z4410 u93 93),Z462,Z462⟩,⟨(R u57 Z1242 57),Z5310,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2261,Z5854,Z2261,Z2261⟩,⟨Z3321,Z7069,Z3321,Z3321⟩⟩,⟨⟨(R Z704 u110 110),Z4674,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1553,(R Z5445 u100 100),Z1553,Z1553⟩,⟨(R Z2503 u110 110),(R Z6538 u28 28),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3546,Z7364,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,Z7636,(R u65 Z34 65)⟩,⟨(R (R Z942 u3 3) u20 20),(R Z4891 u76 76),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨(R Z1791 u3 3),(R Z5613 u106 106),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u126 Z2813 126),Z6817,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4206 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1123,Z5048,Z1123,Z1123⟩,⟨(R u57 Z2095 57),(R Z5768 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3047 121),Z6934,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u11 (R Z519 u3 3) 11),(R Z4490 u100 100),(R u11 (R Z519 u3 3) 11),(R u11 (R Z519 u3 3) 11)⟩,⟨Z1328,(R (R Z5353 u100 100) u106 106),Z1328,Z1328⟩,⟨(R (R Z2342 u110 110) u125 125),Z6002,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3375,Z7109,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4741 u76 76) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1614,Z5479,Z1614,Z1614⟩,⟨Z2556,Z6717,Z2556,Z2556⟩,⟨Z3608,(R Z7447 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3988 u76 76),Z7675,(R u65 Z66 65)⟩,⟨(R u84 Z1010 84),Z4949,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u52 Z1838 52),Z5645,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u127 Z2856 127),Z6836,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4284,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),(R Z5237 u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u11 Z2207 11),Z5791,(R u11 Z2207 11),(R u11 Z2207 11)⟩,⟨(R u126 Z3200 126),(R Z6972 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z621,(R Z4568 u106 106),Z621,Z621⟩,⟨Z1378,Z5386,Z1378,Z1378⟩,⟨Z2423,Z6138,Z2423,Z2423⟩,⟨Z3427,Z7155,Z3427,Z3427⟩⟩,⟨⟨Z798,(R Z4794 u76 76),Z798,Z798⟩,⟨Z1646,Z5501,Z1646,Z1646⟩,⟨Z2632,Z6736,Z2632,Z2632⟩,⟨Z3645,Z7492,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),(R Z4028 u76 76),(R Z7741 u28 28),(R (R Z166 u3 3) u20 20)⟩,⟨Z1046,Z4986,Z1046,Z1046⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5680 u100 100),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u104 Z2914 104),Z6863,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u11 (R u1 Z389 1) 11),Z4338,(R u11 (R u1 Z389 1) 11),(R u11 (R u1 Z389 1) 11)⟩,⟨(R u84 Z1209 84),Z5277,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2245,Z5826,Z2245,Z2245⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7018,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u46 Z661 46),Z4616,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u84 Z1435 84),Z5410,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u127 Z2444 127),Z6374,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3498,Z7314,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z845 65),(R Z4834 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),(R (R Z5545 u93 93) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u52 Z2671 52),Z6771,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3752,Z7546,Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3821,Z7598,(R u65 Z22 65)⟩,⟨(R u84 Z903 84),(R Z4874 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1768,(R Z5590 u100 100),Z1768,Z1768⟩,⟨Z2764,Z6802,Z2764,Z2764⟩⟩,⟨⟨(R u102 Z291 102),Z4096,Z7827,(R u102 Z291 102)⟩,⟨Z1103,Z5031,Z1103,Z1103⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5753 u106 106),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6897,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4424 u100 100),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u121 Z1271 121),Z5320,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2289 u100 100) u106 106),Z5860,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3326,Z7073,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z713 7),Z4688,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1565,(R Z5449 u100 100),Z1565,Z1565⟩,⟨(R u57 Z2515 57),Z6578,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3564,Z7379,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,Z7642,(R u1 Z38 1)⟩,⟨(R u84 Z948 84),(R Z4899 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1815 u100 100),Z5618,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2825,Z6821,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z324 71),Z4236,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1127,(R Z5198 u106 106),Z1127,Z1127⟩,⟨(R u121 Z2125 121),(R Z5772 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6940,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u11 Z551 11),(R Z4496 u100 100),(R u11 Z551 11),(R u11 Z551 11)⟩,⟨Z1339,(R Z5357 u100 100),Z1339,Z1339⟩,⟨(R Z2347 u125 125),Z6030,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3384,Z7122,Z3384,Z3384⟩⟩,⟨⟨Z770,(R Z4748 u76 76),Z770,Z770⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5484,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2592,(R Z6721 u28 28),Z2592,Z2592⟩,⟨Z3613,Z7455,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3998 u76 76),(R Z7693 u28 28),(R u65 Z70 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4958,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1897,(R (R Z5666 u100 100) u106 106),Z1897,Z1897⟩,⟨(R u127 Z2862 127),(R Z6842 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z342 7),Z4294,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),(R Z5250 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2220,Z5804,Z2220,Z2220⟩,⟨(R u126 Z3206 126),Z6978,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z638,(R Z4578 u106 106),Z638,Z638⟩,⟨(R Z1390 u75 75),Z5394,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u127 Z2430 127),Z6262,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3441,Z7293,Z3441,Z3441⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4801 u76 76) u100 100),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1652,(R (R Z5511 u93 93) u106 106),Z1652,Z1652⟩,⟨Z2657,Z6740,Z2657,Z2657⟩,⟨Z3661,(R Z7502 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4036 u76 76),(R Z7750 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1056,(R Z4995 u100 100),Z1056,Z1056⟩,⟨(R u7 Z1990 7),(R Z5685 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2941 57),Z6870,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4350,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1217,Z5288,Z1217,Z1217⟩,⟨Z2249,Z5835,Z2249,Z2249⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7026,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z681,Z4628,Z681,Z681⟩,⟨Z1464,(R Z5418 u93 93),Z1464,Z1464⟩,⟨(R u46 Z2458 46),Z6418,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3505,Z7325,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4841 u76 76) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1698 65),(R Z5551 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2678 52),Z6780,(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3759,Z7554,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3780,Z7572,(R u1 Z6 1)⟩,⟨Z882,(R (R Z4847 u76 76) u100 100),Z882,Z882⟩,⟨Z1712,(R Z5564 u93 93),Z1712,Z1712⟩,⟨(R u52 (R Z2690 u20 20) 52),Z6786,(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4056,(R Z7758 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1074 u93 93),(R Z5012 u106 106),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u7 Z1997 7),(R Z5691 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2949 121),Z6885,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z440,(R (R Z4376 u93 93) u100 100),Z440,Z440⟩,⟨Z1223,Z5295,Z1223,Z1223⟩,⟨Z2254,Z5843,Z2254,Z2254⟩,⟨(R u126 Z3304 126),(R Z7058 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z690,Z4640,Z690,Z690⟩,⟨(R u126 Z1539 126),(R Z5429 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u104 Z2488 104),(R Z6454 u28 28),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3522,Z7336,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3829,Z7614,(R u65 Z27 65)⟩,⟨Z910,(R Z4881 u76 76),Z910,Z910⟩,⟨Z1777,(R Z5595 u100 100),Z1777,Z1777⟩,⟨(R Z2771 u125 125),(R Z6808 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z305 7),Z4108,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1110,Z5038,Z1110,Z1110⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5759 u106 106),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u57 Z3021 57),Z6920,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u11 Z496 11),(R (R Z4474 u100 100) u106 106),(R u11 Z496 11),(R u11 Z496 11)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5333 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),Z5954,(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨Z3352,Z7083,Z3352,Z3352⟩⟩,⟨⟨(R u11 (R u7 Z722 7) 11),Z4702,(R u11 (R u7 Z722 7) 11),(R u11 (R u7 Z722 7) 11)⟩,⟨(R u127 Z1586 127),(R Z5466 u106 106),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u121 Z2541 121),Z6638,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3575,(R Z7413 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,Z7654,(R u1 Z43 1)⟩,⟨(R u84 Z998 84),Z4932,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1822,Z5633,Z1822,Z1822⟩,⟨(R Z2849 u63 63),Z6828,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4260 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),Z5214,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2151,(R Z5779 u106 106),Z2151,Z2151⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6955,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z561,(R Z4554 u106 106),Z561,Z561⟩,⟨(R u11 Z1361 11),(R Z5375 u106 106),(R u11 Z1361 11),(R u11 Z1361 11)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6074,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3412,(R Z7134 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z778,(R Z4777 u76 76),Z778,Z778⟩,⟨Z1638,Z5490,Z1638,Z1638⟩,⟨(R Z2610 u116 116),Z6727,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3619,Z7470,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4012 u76 76) u106 106),Z7712,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1025,(R (R Z4967 u93 93) u100 100),Z1025,Z1025⟩,⟨(R u102 Z1905 102),(R Z5672 u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2874,Z6850,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z365 71),Z4306,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1174 71),(R Z5256 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2238 u75 75),Z5817,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R u127 Z3247 127),Z6988,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R Z651 u93 93),Z4594,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u84 Z1422 84),Z5400,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u127 Z2435 127),Z6318,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3449,Z7300,Z3449,Z3449⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z4816 u76 76) u93 93) u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1657,(R (R Z5525 u93 93) u100 100),Z1657,Z1657⟩,⟨(R Z2662 u116 116),Z6764,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3708,Z7511,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3800,(R Z7588 u28 28),(R u1 Z14 1)⟩,⟨(R u84 Z891 84),(R (R Z4862 u76 76) u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1736,(R Z5570 u93 93),Z1736,Z1736⟩,⟨(R (R Z2740 u54 54) u61 61),Z6793,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4068 u93 93),Z7778,(R Z269 u38 38)⟩,⟨Z1079,(R Z5016 u106 106),Z1079,Z1079⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5696 u100 100),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2955 121),Z6889,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z459,(R Z4400 u93 93),Z459,Z459⟩,⟨Z1228,Z5301,Z1228,Z1228⟩,⟨Z2258,Z5848,Z2258,Z2258⟩,⟨Z3318,Z7062,Z3318,Z3318⟩⟩,⟨⟨(R Z701 u110 110),Z4660,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u126 Z1545 126),Z5436,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u104 Z2498 104),Z6478,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3531,(R Z7355 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3837,Z7622,(R u65 Z31 65)⟩,⟨(R (R Z938 u3 3) u20 20),(R Z4886 u76 76),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨(R Z1788 u3 3),(R Z5610 u106 106),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u126 Z2807 126),Z6812,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4196,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1118,Z5043,Z1118,Z1118⟩,⟨(R u57 Z2086 57),(R Z5764 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),Z6925,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u11 (R Z515 u3 3) 11),(R Z4482 u100 100),(R u11 (R Z515 u3 3) 11),(R u11 (R Z515 u3 3) 11)⟩,⟨Z1322,Z5344,Z1322,Z1322⟩,⟨(R Z2321 u61 61),Z5982,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3359,(R Z7097 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z739 71),Z4716,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u127 Z1598 127),(R Z5471 u106 106),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u121 Z2548 121),Z6713,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3594,Z7438,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3976 u76 76),Z7669,(R u65 Z63 65)⟩,⟨(R u84 Z1004 84),Z4945,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u52 Z1832 52),Z5638,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u127 Z2853 127),Z6832,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4274 u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1145 7),(R (R Z5225 u93 93) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2194,(R Z5784 u106 106),Z2194,Z2194⟩,⟨(R Z3119 u116 116),Z6964,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z609,(R Z4562 u106 106),Z609,Z609⟩,⟨Z1372,(R Z5379 u106 106),Z1372,Z1372⟩,⟨Z2403,Z6122,Z2403,Z2403⟩,⟨Z3422,Z7149,Z3422,Z3422⟩⟩,⟨⟨Z787,(R (R Z4789 u76 76) u106 106),Z787,Z787⟩,⟨Z1642,Z5496,Z1642,Z1642⟩,⟨(R u52 Z2619 52),Z6733,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3641,Z7478,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z4022 u76 76),(R Z7734 u28 28),(R Z163 u3 3)⟩,⟨Z1038,(R Z4981 u106 106),Z1038,Z1038⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5676 u100 100),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u104 Z2907 104),Z6859,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4322 u100 100),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1203 u20 20),(R Z5272 u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2242,Z5821,Z2242,Z2242⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7009,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R u46 Z656 46),Z4610,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u84 Z1429 84),Z5406,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2440,Z6358,Z2440,Z2440⟩,⟨Z3472,Z7309,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4828 u76 76) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1666 1),(R (R Z5530 u93 93) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 Z2667 52),Z6768,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3729,(R Z7525 u28 28),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3806,(R Z7593 u28 28),(R u65 Z19 65)⟩,⟨Z899,(R Z4869 u76 76),Z899,Z899⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5579 u93 93),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2748,Z6797,Z2748,Z2748⟩⟩,⟨⟨Z287,(R Z4084 u106 106),Z7800,Z287⟩,⟨(R (R Z1100 u30 30) u54 54),Z5021,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),(R Z5702 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2962 121),Z6893,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z472,(R Z4412 u93 93),Z472,Z472⟩,⟨(R u57 Z1248 57),(R Z5315 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2262,Z5855,Z2262,Z2262⟩,⟨Z3322,Z7070,Z3322,Z3322⟩⟩,⟨⟨Z705,Z4676,Z705,Z705⟩,⟨Z1554,(R Z5446 u100 100),Z1554,Z1554⟩,⟨Z2507,(R Z6542 u28 28),Z2507,Z2507⟩,⟨Z3547,Z7370,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z35,Z3858,Z7637,Z35⟩,⟨(R Z943 u3 3),(R Z4892 u76 76),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1805,(R Z5614 u106 106),Z1805,Z1805⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6818,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4216 u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1124,Z5049,Z1124,Z1124⟩,⟨(R u57 Z2097 57),(R Z5769 u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3048 121),Z6937,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u11 Z547 11),(R Z4491 u100 100),(R u11 Z547 11),(R u11 Z547 11)⟩,⟨Z1336,(R Z5354 u100 100),Z1336,Z1336⟩,⟨(R (R Z2344 u110 110) u125 125),Z6006,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3376,Z7112,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z751 71),(R Z4743 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5481,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2560,Z6718,Z2560,Z2560⟩,⟨Z3609,(R Z7449 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3990 u76 76),Z7677,(R u65 Z67 65)⟩,⟨(R u84 Z1013 84),Z4950,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1871,(R (R Z5663 u100 100) u106 106),Z1871,Z1871⟩,⟨Z2858,Z6838,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z337 7),Z4286,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),Z5240,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2210,Z5793,Z2210,Z2210⟩,⟨(R u126 Z3201 126),Z6973,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z625,(R Z4570 u106 106),Z625,Z625⟩,⟨Z1385,Z5390,Z1385,Z1385⟩,⟨(R Z2427 u63 63),Z6142,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3428,Z7159,Z3428,Z3428⟩⟩,⟨⟨Z799,(R Z4795 u76 76),Z799,Z799⟩,⟨Z1649,Z5504,Z1649,Z1649⟩,⟨Z2651,Z6737,Z2651,Z2651⟩,⟨Z3647,Z7494,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4030 u76 76),(R Z7742 u28 28),(R (R Z189 u76 76) u100 100)⟩,⟨Z1047,(R (R Z4992 u100 100) u106 106),Z1047,Z1047⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5681 u100 100),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u104 Z2920 104),Z6865,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u1 Z392 1),Z4340,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1210,Z5285,Z1210,Z1210⟩,⟨Z2246,Z5829,Z2246,Z2246⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7021,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z663,Z4622,Z663,Z663⟩,⟨(R u84 Z1438 84),Z5412,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u127 Z2446 127),Z6386,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3500,Z7320,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z847 65),(R Z4836 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1692 65),(R (R Z5546 u93 93) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2672 52),Z6772,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3753,Z7548,Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,Z7599,(R u65 Z23 65)⟩,⟨(R u84 Z904 84),(R Z4876 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1770,(R Z5591 u100 100),Z1770,Z1770⟩,⟨(R Z2766 u125 125),Z6803,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u102 Z293 102),Z4098,Z7829,(R u102 Z293 102)⟩,⟨Z1104,Z5033,Z1104,Z1104⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5754 u106 106),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6898,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R Z4430 u106 106),(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨(R u121 Z1276 121),Z5323,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),Z5863,(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨Z3333,Z7074,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z714 7),Z4695,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1574,(R Z5450 u100 100),Z1574,Z1574⟩,⟨(R u57 Z2518 57),Z6602,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3566,Z7384,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,(R Z7645 u28 28),(R u1 Z39 1)⟩,⟨(R u84 Z950 84),(R Z4901 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1816 u100 100),Z5625,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2826,Z6822,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z325 71),Z4244,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1128,Z5201,Z1128,Z1128⟩,⟨(R u121 Z2126 121),(R Z5774 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3058 121),Z6942,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u11 Z553 11),(R Z4502 u100 100),(R u11 Z553 11),(R u11 Z553 11)⟩,⟨Z1340,(R Z5358 u100 100),Z1340,Z1340⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6046,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3385,(R Z7129 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z774,(R Z4749 u76 76),Z774,Z774⟩,⟨Z1633,Z5485,Z1633,Z1633⟩,⟨Z2596,Z6722,Z2596,Z2596⟩,⟨Z3614,Z7461,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4000 u76 76),Z7698,(R u65 Z71 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4959,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u102 Z1899 102),(R (R Z5667 u100 100) u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2865 127),(R Z6844 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4298,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),(R Z5251 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2221,Z5805,Z2221,Z2221⟩,⟨(R u126 Z3208 126),Z6981,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4580 u106 106),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1391 u75 75),Z5395,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2431,Z6266,Z2431,Z2431⟩,⟨Z3443,Z7295,Z3443,Z3443⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4803 u76 76) u106 106),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1653,(R Z5514 u93 93),Z1653,Z1653⟩,⟨Z2658,Z6741,Z2658,Z2658⟩,⟨Z3663,Z7503,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4038 u76 76),(R Z7751 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1062,(R Z4996 u100 100),Z1062,Z1062⟩,⟨(R u7 Z1992 7),(R Z5687 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2945 57),Z6871,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4352,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1219 84),Z5289,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2250,Z5838,Z2250,Z2250⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7053,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z683,Z4630,Z683,Z683⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5419 u93 93) u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2461,Z6422,Z2461,Z2461⟩,⟨Z3506,Z7326,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4842 u76 76) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),(R Z5559 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2680 52),Z6782,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3760,Z7567,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3783,Z7577,(R u1 Z7 1)⟩,⟨(R Z885 u20 20),(R (R Z4859 u76 76) u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1726,(R Z5566 u93 93),Z1726,Z1726⟩,⟨(R u52 (R Z2692 u20 20) 52),Z6787,(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4058,Z7769,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1075 u93 93),(R Z5013 u106 106),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5693 u100 100),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2951 121),Z6886,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z452,(R (R Z4384 u93 93) u106 106),Z452,Z452⟩,⟨(R u84 Z1225 84),Z5296,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2255,Z5844,Z2255,Z2255⟩,⟨(R u126 Z3305 126),Z7059,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z692,Z4644,Z692,Z692⟩,⟨(R u126 Z1541 126),(R Z5431 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u104 Z2489 104),Z6462,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3524,Z7337,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,Z7617,(R u65 Z28 65)⟩,⟨Z915,(R Z4883 u76 76),Z915,Z915⟩,⟨Z1779,(R Z5596 u100 100),Z1779,Z1779⟩,⟨(R u126 Z2800 126),Z6809,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4112,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1113,Z5039,Z1113,Z1113⟩,⟨(R u104 Z2076 104),(R Z5761 u106 106),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u57 Z3022 57),Z6921,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u11 Z499 11),(R (R Z4476 u100 100) u106 106),(R u11 Z499 11),(R u11 Z499 11)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5337 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2295,Z5958,Z2295,Z2295⟩,⟨Z3353,Z7084,Z3353,Z3353⟩⟩,⟨⟨(R u11 (R u7 Z723 7) 11),Z4703,(R u11 (R u7 Z723 7) 11),(R u11 (R u7 Z723 7) 11)⟩,⟨(R u127 Z1588 127),(R Z5467 u106 106),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u121 Z2542 121),Z6642,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3589,Z7417,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3895 u76 76),Z7660,(R u1 Z44 1)⟩,⟨(R u84 Z999 84),(R Z4940 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u52 Z1826 52),Z5634,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R Z2850 u63 63),(R Z6829 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z330 71),Z4262,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),Z5215,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u46 Z2154 46),(R Z5780 u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3107,Z6959,Z3107,Z3107⟩⟩,⟨⟨Z564,(R Z4556 u106 106),Z564,Z564⟩,⟨(R Z1363 u28 28),(R Z5376 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6078,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3413,Z7139,Z3413,Z3413⟩⟩,⟨⟨Z779,(R Z4780 u76 76),Z779,Z779⟩,⟨Z1639,Z5491,Z1639,Z1639⟩,⟨Z2611,Z6728,Z2611,Z2611⟩,⟨Z3620,Z7471,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z141,(R Z4014 u76 76),Z7714,Z141⟩,⟨Z1028,(R (R Z4969 u93 93) u106 106),Z1028,Z1028⟩,⟨Z1923,(R Z5673 u100 100),Z1923,Z1923⟩,⟨Z2878,Z6852,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z366 71),Z4308,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),(R Z5269 u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2239 u75 75),Z5818,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R u127 Z3254 127),(R Z6994 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z652,Z4598,Z652,Z652⟩,⟨Z1424,Z5401,Z1424,Z1424⟩,⟨(R u127 Z2437 127),Z6326,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3469,Z7301,Z3469,Z3469⟩⟩,⟨⟨Z811,(R (R Z4818 u76 76) u93 93),Z811,Z811⟩,⟨Z1658,(R (R Z5526 u93 93) u100 100),Z1658,Z1658⟩,⟨(R Z2663 u116 116),Z6765,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3712,Z7513,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3801,(R Z7589 u28 28),(R u1 Z15 1)⟩,⟨(R u84 Z892 84),(R (R Z4863 u76 76) u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1738 u38 38),(R Z5572 u93 93),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6794,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4074 u100 100),Z7783,(R Z270 u38 38)⟩,⟨Z1082,(R Z5017 u106 106),Z1082,Z1082⟩,⟨(R u71 Z2016 71),(R Z5698 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2956 121),Z6890,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z460,(R Z4403 u93 93),Z460,Z460⟩,⟨Z1232,Z5304,Z1232,Z1232⟩,⟨Z2259,Z5850,Z2259,Z2259⟩,⟨Z3319,Z7064,Z3319,Z3319⟩⟩,⟨⟨(R Z702 u110 110),Z4666,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u126 Z1546 126),Z5441,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2499,Z6510,Z2499,Z2499⟩,⟨Z3534,(R Z7356 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3840,(R Z7633 u28 28),(R u65 Z32 65)⟩,⟨(R (R Z940 u3 3) u20 20),(R Z4887 u76 76),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R Z1789 u3 3),(R Z5611 u106 106),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R u126 Z2809 126),Z6814,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4200 u93 93),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1119,Z5044,Z1119,Z1119⟩,⟨(R u57 Z2089 57),(R Z5765 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6926,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u11 (R Z517 u3 3) 11),(R Z4484 u100 100),(R u11 (R Z517 u3 3) 11),(R u11 (R Z517 u3 3) 11)⟩,⟨Z1325,Z5345,Z1325,Z1325⟩,⟨Z2334,(R Z5990 u28 28),Z2334,Z2334⟩,⟨Z3372,Z7101,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z740 71),Z4724,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1600 u93 93),Z5473,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u121 Z2550 121),Z6715,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3596,(R Z7444 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3984 u76 76),Z7672,(R u65 Z64 65)⟩,⟨(R u84 Z1007 84),Z4946,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1833,Z5640,Z1833,Z1833⟩,⟨Z2854,Z6833,Z2854,Z2854⟩⟩,⟨⟨Z334,(R Z4276 u106 106),Z334,Z334⟩,⟨(R u7 Z1146 7),(R Z5228 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u11 Z2196 11),(R Z5786 u106 106),(R u11 Z2196 11),(R u11 Z2196 11)⟩,⟨Z3120,Z6965,Z3120,Z3120⟩⟩,⟨⟨Z615,(R Z4564 u106 106),Z615,Z615⟩,⟨Z1374,(R Z5380 u106 106),Z1374,Z1374⟩,⟨Z2406,Z6126,Z2406,Z2406⟩,⟨Z3424,Z7152,Z3424,Z3424⟩⟩,⟨⟨Z788,(R Z4792 u76 76),Z788,Z788⟩,⟨Z1643,Z5497,Z1643,Z1643⟩,⟨(R u52 Z2620 52),Z6734,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3642,Z7489,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R Z4024 u76 76),(R Z7735 u28 28),(R (R Z164 u3 3) u20 20)⟩,⟨Z1041,Z4983,Z1041,Z1041⟩,⟨(R u102 Z1957 102),(R Z5677 u100 100),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2908,Z6860,Z2908,Z2908⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4330 u106 106),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1205 u20 20),(R Z5274 u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2243,Z5824,Z2243,Z2243⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7010,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z657,Z4612,Z657,Z657⟩,⟨(R u84 Z1431 84),Z5408,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u127 Z2441 127),(R Z6362 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3489,(R Z7310 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z840 65),(R Z4830 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1672 1),(R (R Z5543 u93 93) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 Z2668 52),(R Z6769 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3738,Z7533,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3809,(R Z7594 u28 28),(R u65 Z20 65)⟩,⟨(R u84 Z901 84),(R Z4870 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1765,(R (R Z5588 u100 100) u106 106),Z1765,Z1765⟩,⟨Z2757,Z6799,Z2757,Z2757⟩⟩,⟨⟨(R u102 Z288 102),Z4088,Z7802,(R u102 Z288 102)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5029,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),(R Z5703 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2963 121),Z6894,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z483,(R Z4416 u93 93),Z483,Z483⟩,⟨(R u121 Z1265 121),(R Z5317 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2266,Z5857,Z2266,Z2266⟩,⟨Z3323,Z7071,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z707 7),Z4684,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1558,(R Z5447 u100 100),Z1558,Z1558⟩,⟨(R u57 Z2509 57),(R Z6546 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3550,Z7371,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3859,Z7639,(R u1 Z36 1)⟩,⟨(R u84 Z945 84),(R Z4896 u76 76),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1813 u100 100),(R Z5615 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u126 Z2816 126),(R Z6819 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4220,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1125,Z5054,Z1125,Z1125⟩,⟨(R u121 Z2121 121),(R Z5770 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6938,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u11 Z548 11),(R Z4492 u100 100),(R u11 Z548 11),(R u11 Z548 11)⟩,⟨Z1337,(R Z5355 u100 100),Z1337,Z1337⟩,⟨(R (R Z2345 u110 110) u125 125),Z6014,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3378,Z7119,Z3378,Z3378⟩⟩,⟨⟨Z758,(R Z4745 u76 76),Z758,Z758⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5482,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2576 52),Z6719,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3610,(R Z7450 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3992 u76 76),Z7684,(R u65 Z68 65)⟩,⟨(R u84 Z1017 84),(R Z4954 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1893 u38 38),(R (R Z5664 u100 100) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2859 127),(R Z6840 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u7 Z339 7),Z4290,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),(R (R Z5248 u100 100) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2216,Z5794,Z2216,Z2216⟩,⟨(R u126 Z3203 126),Z6975,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z629,(R Z4571 u106 106),Z629,Z629⟩,⟨(R Z1388 u75 75),Z5392,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2428,Z6146,Z2428,Z2428⟩,⟨Z3430,Z7160,Z3430,Z3430⟩⟩,⟨⟨Z800,(R Z4796 u76 76),Z800,Z800⟩,⟨Z1650,Z5506,Z1650,Z1650⟩,⟨Z2652,(R Z6738 u28 28),Z2652,Z2652⟩,⟨Z3649,Z7495,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z194,(R Z4032 u76 76),(R Z7744 u28 28),Z194⟩,⟨Z1049,(R Z4993 u100 100),Z1049,Z1049⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5682 u100 100),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u104 Z2924 104),Z6866,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u11 (R u1 Z398 1) 11),Z4342,(R u11 (R u1 Z398 1) 11),(R u11 (R u1 Z398 1) 11)⟩,⟨(R u84 Z1213 84),Z5286,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2247,Z5830,Z2247,Z2247⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7023,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z679,Z4624,Z679,Z679⟩,⟨(R Z1443 u76 76),Z5413,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2449,Z6398,Z2449,Z2449⟩,⟨Z3501,(R Z7322 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4839 u76 76) u100 100) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),(R (R Z5548 u93 93) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2674 52),Z6773,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3756,Z7549,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3824,Z7605,(R u65 Z24 65)⟩,⟨(R u84 Z905 84),(R Z4877 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1771,(R Z5592 u100 100),Z1771,Z1771⟩,⟨(R Z2767 u125 125),Z6805,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z294,Z4100,Z294,Z294⟩,⟨Z1105,Z5034,Z1105,Z1105⟩,⟨(R u104 Z2064 104),(R Z5755 u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6900,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z4450,(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R u121 Z1277 121),Z5324,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2291 u76 76) u106 106),Z5864,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3335,Z7075,Z3335,Z3335⟩⟩,⟨⟨(R u11 (R u7 Z716 7) 11),Z4696,(R u11 (R u7 Z716 7) 11),(R u11 (R u7 Z716 7) 11)⟩,⟨(R Z1577 u63 63),(R Z5451 u100 100),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u57 Z2521 57),Z6606,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3568,Z7385,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R Z7646 u28 28),(R u1 Z40 1)⟩,⟨(R u84 Z952 84),(R Z4927 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1817,Z5626,Z1817,Z1817⟩,⟨Z2831,Z6823,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z326 71),Z4246,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1129,Z5206,Z1129,Z1129⟩,⟨(R u121 Z2128 121),(R Z5775 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),Z6947,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u11 Z555 11),(R Z4504 u100 100),(R u11 Z555 11),(R u11 Z555 11)⟩,⟨Z1341,(R Z5359 u100 100),Z1341,Z1341⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6054,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3386,(R Z7130 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z775,(R (R Z4772 u76 76) u100 100),Z775,Z775⟩,⟨Z1634,Z5486,Z1634,Z1634⟩,⟨Z2605,Z6723,Z2605,Z2605⟩,⟨Z3615,Z7462,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4002 u76 76) u100 100),Z7699,Z87⟩,⟨(R (R u84 Z1021 84) u116 116),Z4961,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u102 Z1900 102),(R (R Z5668 u100 100) u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2866 127),(R Z6845 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z362 71),Z4300,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),(R Z5252 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2223,Z5808,Z2223,Z2223⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z6983,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨Z647,(R Z4582 u106 106),Z647,Z647⟩,⟨(R Z1392 u75 75),Z5397,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2432,Z6270,Z2432,Z2432⟩,⟨Z3445,Z7296,Z3445,Z3445⟩⟩,⟨⟨(R Z807 u76 76),(R Z4805 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1654,(R (R (R Z5522 u93 93) u100 100) u106 106),Z1654,Z1654⟩,⟨Z2659,Z6742,Z2659,Z2659⟩,⟨Z3665,Z7505,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4040 u76 76),(R Z7753 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1070 u93 93),(R Z4997 u100 100),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1993 7),(R Z5688 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2946 57),Z6873,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4356,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1220 84),Z5290,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2251,Z5839,Z2251,Z2251⟩,⟨(R u126 Z3301 126),Z7054,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z684,Z4631,Z684,Z684⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5421 u93 93) u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2479 u40 40) u64 64),Z6426,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3517,Z7332,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4843 u76 76) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1701 65),(R Z5560 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u52 Z2683 52),(R Z6783 u28 28),(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z3763,(R Z7568 u28 28),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34257 ok34257)
