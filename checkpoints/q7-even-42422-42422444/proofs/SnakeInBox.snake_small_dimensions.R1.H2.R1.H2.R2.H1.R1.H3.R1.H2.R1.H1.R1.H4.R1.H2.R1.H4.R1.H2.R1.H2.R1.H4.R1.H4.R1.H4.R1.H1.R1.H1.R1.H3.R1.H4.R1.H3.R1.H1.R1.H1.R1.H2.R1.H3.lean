import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s24628 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8264952076524132401176) (lf 90117) (lf 90117)) (node (lf 15637815433) (lf 1035927976699265078) (lf 15637815433) (lf 15637815433)) (node (lf 66526963769431) (lf 130853024677926) (lf 66526963769431) (lf 66526963769431)) (lf 3522869)) (node (node (lf 1433735) (lf 810733698726395932) (lf 1433735) (lf 1433735)) (node (lf 11216124826914795126800) (lf 1116998268758032448) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 13208400242012120989734) (lf 1044949476047454278) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3457393)) (node (node (lf 1261056276323049494) (lf 819749694074175532) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 864795044384964764) (lf 87970057289736) (lf 864795044384964764) (lf 864795044384964764)) (lf 132506789224625) (lf 1116987274916986924)) (node (node (lf 123705863954589) (lf 8855301945472603127860) (lf 123705863954589) (lf 123705863954589)) (node (lf 1695947) (lf 855766398478565398) (lf 1695947) (lf 1695947)) (lf 3227907) (lf 126452897726536))) (node (node (node (lf 89070240874630) (lf 864774695634288664) (lf 89070240874630) (lf 89070240874630)) (node (lf 95668988559498) (lf 1116998268757737530) (lf 95668988559498) (lf 95668988559498)) (node (lf 23354671132) (lf 1044939578563608618) (lf 23354671132) (lf 23354671132)) (lf 3522881)) (node (node (lf 5436219409) (lf 8855256896282189807644) (lf 5436219409) (lf 5436219409)) (node (lf 16174686353) (lf 1117015860944044104) (lf 16174686353) (lf 16174686353)) (lf 136905372803303) (lf 3359103)) (node (node (lf 1946378253) (lf 7896071249239915102252) (lf 1946378253) (lf 1946378253)) (node (lf 105565935550638) (lf 127552476348424) (lf 105565935550638) (lf 105565935550638)) (lf 1859763) (lf 98965107064884)) (node (node (lf 8265006124671624741008) (lf 8486511179185817124916) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 7449731143) (lf 10335485978) (lf 7449731143) (lf 7449731143)) (lf 3244301) (lf 123154631262304))) (node (node (node (lf 79791760533807327459983364) (lf 963853888912949272) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6936768500368374268044) (lf 1117015860944044090) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53332690018385) (lf 130854635290686) (lf 53332690018385) (lf 53332690018385)) (lf 3244369)) (node (node (lf 10403111059) (lf 8855301932278463594524) (lf 10403111059) (lf 10403111059)) (node (lf 169328347856932) (lf 1035945568885309526) (lf 169328347856932) (lf 169328347856932)) (lf 7584211051) (lf 963853892201398296)) (node (node (lf 6375612447) (lf 8855446056262632734764) (lf 6375612447) (lf 6375612447)) (node (lf 869299194305052832) (lf 7010528436916257636364) (lf 869299194305052832) (lf 869299194305052832)) (lf 16577781975) (lf 4832313351)) (node (node (lf 1351717) (lf 1008906378532044854) (lf 1351717) (lf 1351717)) (node (lf 12396644407632502259728) (lf 936836689329520672) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3490073) (lf 1117019160754192486))) (node (node (node (lf 9887580933094851559428) (lf 8855446045267516456984) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11879702699) (lf 1080969471201968192) (lf 11879702699) (lf 11879702699)) (node (lf 6913040483) (lf 15972810840) (lf 6913040483) (lf 6913040483)) (lf 3457381)) (node (node (lf 84023517546408279848181766) (lf 8855446047466539712540) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 855784546461073558) (lf 1117015860944126048) (lf 855784546461073558) (lf 855784546461073558)) (lf 1080995317645164718) (lf 85771235917852)) (node (node (lf 14966841503) (lf 819754095341912116) (lf 14966841503) (lf 14966841503)) (node (lf 126457663250566) (lf 8781505939988143390732) (lf 126457663250566) (lf 126457663250566)) (lf 17181802684) (lf 963875882433953856)) (node (node (lf 12282290339) (lf 100062269603894) (lf 12282290339) (lf 12282290339)) (node (lf 52232775720983) (lf 104464611000356) (lf 52232775720983) (lf 52232775720983)) (lf 3309863) (lf 6715389545532692463640)))) (node (node (node (node (lf 155659) (lf 8855247886883911794712) (lf 155659) (lf 155659)) (node (lf 127554490237064) (lf 1035927976967716918) (lf 127554490237064) (lf 127554490237064)) (node (lf 66526426882073) (lf 1071947978161979430) (lf 66526426882073) (lf 66526426882073)) (lf 3522871)) (node (node (lf 1695919) (lf 810733701544968220) (lf 1695919) (lf 1695919)) (node (lf 132503030849709) (lf 1116998268758081600) (lf 132503030849709) (lf 132503030849709)) (node (lf 131407277777095) (lf 1044957172628963398) (lf 131407277777095) (lf 131407277777095)) (lf 3391859)) (node (node (lf 88520954929289) (lf 8486322023603420708908) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738356211759) (lf 104462731952136) (lf 35738356211759) (lf 35738356211759)) (lf 8892402629997261095088) (lf 864790088797028363)) (node (node (lf 88521223381137) (lf 98962757976116) (lf 88521223381137) (lf 88521223381137)) (node (lf 1941713) (lf 8781541974282720559126) (lf 1941713) (lf 1941713)) (lf 3482023) (lf 136348502523976))) (node (node (node (lf 1105927) (lf 83569595072536) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 126450682888250) (lf 24741897609229) (lf 24741897609229)) (node (lf 12913153249393488019486) (lf 108863462883376) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3227975)) (node (node (lf 14026940557) (lf 963856087936090140) (lf 14026940557) (lf 14026940557)) (node (lf 3691421747) (lf 136347495727176) (lf 3691421747) (lf 3691421747)) (lf 136355549880550) (lf 3473791)) (node (node (lf 88521223397517) (lf 94564711465004) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015575691422) (lf 693631314334793740) (lf 105015575691422) (lf 105015575691422)) (lf 8121147495) (lf 1116991672695062580)) (node (node (lf 2885984291) (lf 1035926877187637300) (lf 2885984291) (lf 2885984291)) (node (lf 14966989007) (lf 91270202834976) (lf 14966989007) (lf 14966989007)) (lf 3211535) (lf 1080987063388209163))) (node (node (node (lf 83572548509830) (lf 83569997840408) (lf 83572548509830) (lf 83572548509830)) (node (lf 8707709974640019669132) (lf 136347495727162) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223393) (lf 122059079008326) (lf 6510223393) (lf 6510223393)) (lf 3424599)) (node (node (lf 1286291) (lf 85768618442780) (lf 1286291) (lf 1286291)) (node (lf 12685058213) (lf 1035945569153761366) (lf 12685058213) (lf 12685058213)) (lf 7584210991) (lf 1035911486239457304)) (node (node (lf 4228112407) (lf 1080958476085919788) (lf 4228112407) (lf 4228112407)) (node (lf 1153027620231053472) (lf 96766418878476) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 206716307161176) (lf 123151745236999)) (node (node (lf 10773348927599370608674) (lf 1080963973643714614) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 16174948559) (lf 1044957170078826528) (lf 16174948559) (lf 16174948559)) (lf 3440925) (lf 1117024658312331376))) (node (node (node (lf 774704907479523466) (lf 1080947480969642008) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12819226795) (lf 8486466149786613104704) (lf 12819226795) (lf 12819226795)) (node (lf 15504007331) (lf 8191246185913173721150) (lf 15504007331) (lf 15504007331)) (lf 3424615)) (node (node (lf 118209782145171) (lf 1116978477548732444) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107989974220062870) (lf 1117019159478976612) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1974385) (lf 1116978477548142603)) (node (node (lf 53330676293663) (lf 963869282075623476) (lf 53330676293663) (lf 53330676293663)) (node (lf 44535120453641) (lf 1071984264059142156) (lf 44535120453641) (lf 44535120453641)) (lf 210014640521278) (lf 105562445217856)) (node (node (lf 15503646887) (lf 1116992771199664182) (lf 15503646887) (lf 15503646887)) (node (lf 103367511432038939215151126) (lf 15570599972) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3391789) (lf 7895981166252251250712)))) (node (node (node (node (lf 548883) (lf 819738699897421848) (lf 548883) (lf 548883)) (node (lf 58827831877675) (lf 1116992771199942710) (lf 58827831877675) (lf 58827831877675)) (node (lf 66526426767385) (lf 7305703380186586021930) (lf 66526426767385) (lf 66526426767385)) (lf 3473723)) (node (node (lf 2214731789) (lf 9150395794262824747036) (lf 2214731789) (lf 2214731789)) (node (lf 12953460909) (lf 1035945568885194824) (lf 12953460909) (lf 12953460909)) (node (lf 127008828350631) (lf 127557308186704) (lf 127008828350631) (lf 127008828350631)) (lf 3424633)) (node (node (lf 85231410240267290920763402) (lf 864785690750566444) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228341815) (lf 122054918258696) (lf 4228341815) (lf 4228341815)) (lf 974947) (lf 1008905279020367879)) (node (node (lf 123708011454621) (lf 1116991671688036404) (lf 123708011454621) (lf 123708011454621)) (node (lf 1695823) (lf 127553415872534) (lf 1695823) (lf 1695823)) (lf 3178761) (lf 1035945568885194759))) (node (node (node (lf 581639) (lf 1116976278525132824) (lf 581639) (lf 581639)) (node (lf 1351104630041640972) (lf 1008923970718318650) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 123710025162911) (lf 130853695766576) (lf 123710025162911) (lf 123710025162911)) (lf 3457353)) (node (node (lf 11879587985) (lf 85769020981276) (lf 11879587985) (lf 11879587985)) (node (lf 12148170915) (lf 131948912394312) (lf 12148170915) (lf 12148170915)) (lf 1630363545428901930) (lf 810731499300257799)) (node (node (lf 12684894365) (lf 1116987273641525292) (lf 12684894365) (lf 12684894365)) (node (lf 175926223028256) (lf 7305649320498383061004) (lf 175926223028256) (lf 175926223028256)) (lf 974935) (lf 864791188308672523)) (node (node (lf 12013838499) (lf 1035926877456089140) (lf 12013838499) (lf 12013838499)) (node (lf 16040714443) (lf 114359947362336) (lf 16040714443) (lf 16040714443)) (lf 3326223) (lf 126450683117579))) (node (node (node (lf 352267) (lf 963853889852588056) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 131948912394298) (lf 3288719399) (lf 3288719399)) (node (lf 123710025113761) (lf 13556711498) (lf 123710025113761) (lf 123710025113761)) (lf 3178845)) (node (node (lf 1482905) (lf 1116978477548503068) (lf 1482905) (lf 1482905)) (node (lf 11437260579116744491030) (lf 1035951066443448416) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7449960495) (lf 1080947480969019403)) (node (node (lf 10805829783) (lf 9150620983040286703660) (lf 10805829783) (lf 10805829783)) (node (lf 47833655337027) (lf 1044931879968833548) (lf 47833655337027) (lf 47833655337027)) (lf 140754200477928) (lf 9328951354)) (node (node (lf 12148121765) (lf 8265006136212335362102) (lf 12148121765) (lf 12148121765)) (node (lf 16174948497) (lf 7305676355290286866468) (lf 16174948497) (lf 16174948497)) (lf 3277089) (lf 7084252369413516525592))) (node (node (node (lf 1187975) (lf 9150620972045170425880) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 1008911876358930496) (lf 16040583343) (lf 16040583343)) (node (lf 195719848542244) (lf 936853182003937342) (lf 195719848542244) (lf 195719848542244)) (lf 3441003)) (node (node (lf 7896026202252887867526) (lf 1116978477548781596) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1414164371814563866) (lf 1117019159479009382) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 202317723467824) (lf 94561892663307)) (node (node (lf 53330676293661) (lf 98963160514612) (lf 53330676293661) (lf 53330676293661)) (node (lf 1477224663142154248) (lf 96767089967126) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 17249018049) (lf 117653516124167)) (node (node (lf 11208532105) (lf 963870382929657910) (lf 11208532105) (lf 11208532105)) (node (lf 135804653068487) (lf 96768163708966) (lf 135804653068487) (lf 135804653068487)) (lf 3211569) (lf 774702705905336344)))) (node (node (node (node (lf 1335431) (lf 8486322012608304431128) (lf 1335431) (lf 1335431)) (node (lf 783720904639398026) (lf 1008911876090232890) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1818778) (lf 108863060230186) (lf 1818778) (lf 1818778)) (lf 3375425)) (node (node (lf 3288473609) (lf 8264961085922410414108) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607917) (lf 123152013983816) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076870068535266394278) (lf 130857453863000) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539321)) (node (node (lf 711654513434574986) (lf 94564711350316) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 96111964126363120197550110) (lf 8191246156226359771144) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 679987) (lf 98962757812235)) (node (node (lf 7084274890716363292816) (lf 963869283418030132) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 7449747535) (lf 104463939911706) (lf 7449747535) (lf 7449747535)) (lf 3293449) (lf 117657073172566))) (node (node (node (lf 1630343) (lf 8486367048604578218008) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 123152013983802) (lf 95119232770189) (lf 95119232770189)) (node (lf 1843297) (lf 114361960628286) (lf 1843297) (lf 1843297)) (lf 3293515)) (node (node (lf 1812127763) (lf 7896071240443822080028) (lf 1812127763) (lf 1812127763)) (node (lf 819754100241744018) (lf 8486511197877514797142) (lf 819754100241744018) (lf 819754100241744018)) (lf 16175177901) (lf 83571943882776)) (node (node (lf 1302559) (lf 9150548925446248644652) (lf 1302559) (lf 1302559)) (node (lf 141300197744817) (lf 7010510422517748121612) (lf 141300197744817) (lf 141300197744817)) (lf 7986667575) (lf 100064618643510)) (node (node (lf 15235080355) (lf 1116991671688314932) (lf 15235080355) (lf 15235080355)) (node (lf 1712209) (lf 7674701306558673305632) (lf 1712209) (lf 1712209)) (lf 3277079) (lf 131948912345099))) (node (node (node (lf 1400971) (lf 9150548914451132366872) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 1008911876090298432) (lf 4228243499) (lf 4228243499)) (node (lf 140752589668512) (lf 15570960464) (lf 140752589668512) (lf 140752589668512)) (lf 3514795)) (node (node (lf 47830433718291) (lf 9150548916650155622428) (lf 47830433718291) (lf 47830433718291)) (node (lf 11437512784544503480342) (lf 1035951066711900256) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 132507192058063) (lf 85765799510027)) (node (node (lf 12819095707) (lf 7896026217641687826484) (lf 12819095707) (lf 12819095707)) (node (lf 98531217785703672605851654) (lf 114358605185036) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 17181909224) (lf 136348770959418)) (node (node (lf 10846928735012479320070) (lf 8855301946572114755638) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5839151123) (lf 7010555471708161441828) (lf 5839151123) (lf 5839151123)) (lf 3162407) (lf 702645111867277336))) (node (node (node (lf 1302667) (lf 7895981168451274506268) (lf 1302667) (lf 1302667)) (node (lf 62126769446957) (lf 9150593972437638709312) (lf 62126769446957) (lf 62126769446957)) (node (lf 65427854647335) (lf 127556100227134) (lf 65427854647335) (lf 65427854647335)) (lf 3309935)) (node (node (lf 18143619768329) (lf 8264952087519248678956) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953559197) (lf 5903633718300100444168) (lf 12953559197) (lf 12953559197)) (lf 132507057856721) (lf 94564711235595)) (node (node (lf 87046200935750735069642768) (lf 8265006135112823734324) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1663051) (lf 10067050518) (lf 1663051) (lf 1663051)) (lf 1157561459784024256) (lf 123154362794056)) (node (node (lf 15637733513) (lf 8486511180285328752694) (lf 15637733513) (lf 15637733513)) (node (lf 122060220711062) (lf 114360350015526) (lf 122060220711062) (lf 122060220711062)) (lf 3391797) (lf 810731499703140376))))) (node (node (node (node (node (lf 155653) (lf 810731502521712664) (lf 155653) (lf 155653)) (node (lf 96768164659336) (lf 100062672486454) (lf 96768164659336) (lf 96768164659336)) (node (lf 53332287348761) (lf 1044939578295173158) (lf 53332287348761) (lf 53332287348761)) (lf 3359031)) (node (node (lf 1695879) (lf 7084360458003596869660) (lf 1695879) (lf 1695879)) (node (lf 11216124835161333678096) (lf 1035933474525855808) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 131407277777123) (lf 8781587036667273412678) (lf 131407277777123) (lf 131407277777123)) (lf 3482023)) (node (node (lf 10330573015638421454856) (lf 7084369473998944649260) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1564735) (lf 91268592222216) (lf 1564735) (lf 1564735)) (lf 141303419117745) (lf 819754091852234763)) (node (node (lf 106113677910169) (lf 9150449850652492824628) (lf 106113677910169) (lf 106113677910169)) (node (lf 1712331) (lf 8191210135125922136086) (lf 1712331) (lf 1712331)) (lf 3318163) (lf 9060565064))) (node (node (node (lf 872488965) (lf 83567716024344) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 117653516124218) (lf 1417261) (lf 1417261)) (node (lf 1826911) (lf 8781505956480817807402) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 9731940489) (lf 9150404801462079504412) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607889) (lf 126450683117640) (lf 132504104607889) (lf 132504104607889)) (lf 16175145191) (lf 3383707)) (node (node (lf 2214830093) (lf 864785693166534700) (lf 2214830093) (lf 2214830093)) (node (lf 105565935550622) (lf 675616915825278988) (lf 105565935550622) (lf 105565935550622)) (lf 16510632114) (lf 98963160465419)) (node (node (lf 8265006124671490523280) (lf 1008905279691817012) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 7449862223) (lf 15570518042) (lf 7449862223) (lf 7449862223)) (lf 3260685) (lf 1035951068658057312))) (node (node (node (lf 9740205138888510980100) (lf 1008889885857742872) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707709976289488486564) (lf 126450683117626) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53332690018337) (lf 111063962566726) (lf 53332690018337) (lf 53332690018337)) (lf 3342673)) (node (node (lf 12013723795) (lf 9150449837458353291292) (lf 12013723795) (lf 12013723795)) (node (lf 20669964324) (lf 117654858530902) (lf 20669964324) (lf 20669964324)) (lf 7584211047) (lf 1008889888475185176)) (node (node (lf 2080595991) (lf 9150593961442522431532) (lf 2080595991) (lf 2080595991)) (node (lf 1153027620231151792) (lf 7305676342096147333132) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 16577781943) (lf 9060286522)) (node (node (lf 55528894275619) (lf 100062269489206) (lf 55528894275619) (lf 55528894275619)) (node (lf 12396716473473078771728) (lf 1044949473497317408) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3162395) (lf 131948912394251))) (node (node (node (lf 9887652990688889487364) (lf 9150593950447406153752) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819243183) (lf 1116998268757803072) (lf 12819243183) (lf 12819243183)) (node (lf 7181475939) (lf 15571075166) (lf 7181475939) (lf 7181475939)) (lf 3539301)) (node (node (lf 100615582834835) (lf 9150593952646429409308) (lf 100615582834835) (lf 100615582834835)) (node (lf 1107989974220161190) (lf 9150666047623862812768) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 131957436039342) (lf 85769020735499)) (node (node (lf 1318945) (lf 8855256909476329340980) (lf 1318945) (lf 1318945)) (node (lf 126458200121478) (lf 8191246158425383026700) (lf 126458200121478) (lf 126458200121478)) (lf 7449862207) (lf 963875879145439243)) (node (node (lf 15503515811) (lf 1035927976699035702) (lf 15503515811) (lf 15503515811)) (node (lf 48934106488855) (lf 108862657576996) (lf 48934106488855) (lf 48934106488855)) (lf 3326247) (lf 774702702684110872)))) (node (node (node (node (lf 286731) (lf 9150395792063801491480) (lf 286731) (lf 286731)) (node (lf 127555161342088) (lf 8855473083357955145782) (lf 127555161342088) (lf 127555161342088)) (node (lf 66526963769417) (lf 1044957170481479718) (lf 66526963769417) (lf 66526963769417)) (lf 3359035)) (node (node (lf 7600842271574581133446) (lf 8486313007608072929308) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460911) (lf 9150666030031676768320) (lf 12953460911) (lf 12953460911)) (node (lf 135805324288199) (lf 1071984267951456326) (lf 135805324288199) (lf 135805324288199)) (lf 3252619)) (node (node (lf 10805780617) (lf 819749697295401004) (lf 10805780617) (lf 10805780617)) (node (lf 4362592311) (lf 108860778528776) (lf 4362592311) (lf 4362592311)) (lf 9445818464107209818288) (lf 98965106786356)) (node (node (lf 106113677893785) (lf 1035926877187407924) (lf 106113677893785) (lf 106113677893785)) (node (lf 1712269) (lf 936831191771381782) (lf 1712269) (lf 1712269)) (lf 3514795) (lf 136348770959432))) (node (node (node (lf 73735) (lf 1035911484024504344) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 7114129466) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101321431) (lf 114361021104176) (lf 15101321431) (lf 15101321431)) (lf 3260743)) (node (node (lf 10805715081) (lf 1008892084880883740) (lf 10805715081) (lf 10805715081)) (node (lf 3959857203) (lf 126450951569480) (lf 3959857203) (lf 3959857203)) (lf 61030076604459) (lf 3539327)) (node (node (lf 10537361549) (lf 1035922479140896812) (lf 10537361549) (lf 10537361549)) (node (lf 1581121) (lf 87970325725196) (lf 1581121) (lf 1581121)) (lf 8121147479) (lf 1116991671687872523)) (node (node (lf 2886000675) (lf 98963160858676) (lf 2886000675) (lf 2886000675)) (node (lf 16040730831) (lf 96767761055776) (lf 16040730831) (lf 16040730831)) (lf 3244303) (lf 1117015861950873696))) (node (node (node (lf 1138699) (lf 1080947480969412632) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488437388) (lf 126450951569466) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53332287299617) (lf 15570878534) (lf 53332287299617) (lf 53332287299617)) (lf 3178841)) (node (node (lf 1482899) (lf 1035913683047874588) (lf 1482899) (lf 1482899)) (node (lf 103366241173668) (lf 8855473100950141190230) (lf 103366241173668) (lf 103366241173668)) (lf 7449960551) (lf 83569997447175)) (node (node (lf 6375596055) (lf 1116987273641754668) (lf 6375596055) (lf 6375596055)) (node (lf 1153027620096835744) (lf 7010555458514021908492) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 25233924214) (lf 123151745237003)) (node (node (lf 10773348923200854310916) (lf 1116992771199549494) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 132506252353743) (lf 91270471270436) (lf 132506252353743) (lf 132506252353743)) (lf 3178785) (lf 6346382606463792283672))) (node (node (node (lf 385055) (lf 1116976278525476888) (lf 385055) (lf 385055)) (node (lf 16040452267) (lf 963875880487796800) (lf 16040452267) (lf 16040452267)) (node (lf 15436898466) (lf 1044943977952362558) (lf 15436898466) (lf 15436898466)) (lf 3457383)) (node (node (lf 118209782210711) (lf 1035913683316555804) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638576050203) (lf 131948912394340) (lf 34638576050203) (lf 34638576050203)) (lf 62129856716849) (lf 1116978478823964700)) (node (node (lf 35736342732825) (lf 1008905279020417076) (lf 35736342732825) (lf 35736342732825)) (node (lf 48933166964745) (lf 693636811892932630) (lf 48933166964745) (lf 48933166964745)) (lf 210014103650366) (lf 105560230330379)) (node (node (lf 127005875298467) (lf 8265105215404137693238) (lf 127005875298467) (lf 127005875298467)) (node (lf 103367511405016791359471638) (lf 1071946878650351652) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3457325) (lf 8264916047727113371672)))) (node (node (node (node (lf 548899) (lf 7896026202248525037592) (lf 548899) (lf 548899)) (node (lf 58827831894059) (lf 9150666024534118629430) (lf 58827831894059) (lf 58827831894059)) (node (lf 12691792317210438467608) (lf 792726998811541546) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3522875)) (node (node (lf 3288473613) (lf 819740897981153308) (lf 3288473613) (lf 3288473613)) (node (lf 11879686289) (lf 117654858416200) (lf 11879686289) (lf 11879686289)) (node (lf 135805726941351) (lf 1071971067906162768) (lf 135805726941351) (lf 135805726941351)) (lf 3449251)) (node (node (lf 10404098780955983101962) (lf 94562832302124) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 4228341807) (lf 15570370568) (lf 4228341807) (lf 4228341807)) (lf 974899) (lf 1008905281637974068)) (node (node (lf 123705863905425) (lf 8265105214304626065460) (lf 123705863905425) (lf 123705863905425)) (node (lf 5436465227) (lf 91269800181786) (lf 5436465227) (lf 5436465227)) (lf 3211529) (lf 1035945571099918422))) (node (node (node (lf 1122439) (lf 864774696171208728) (lf 1122439) (lf 1122439)) (node (lf 97318390292645) (lf 117654455763002) (lf 97318390292645) (lf 97318390292645)) (node (lf 14967038159) (lf 127555160703024) (lf 14967038159) (lf 14967038159)) (lf 3490121)) (node (node (lf 14027071633) (lf 1080949679992553500) (lf 14027071633) (lf 14027071633)) (node (lf 12148170899) (lf 136347495776328) (lf 12148170899) (lf 12148170899)) (lf 1630361895557480490) (lf 810731504870522904)) (node (node (lf 103914654638221) (lf 8265105209906579554348) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926222913568) (lf 738667310608580620) (lf 175926222913568) (lf 175926222913568)) (lf 974903) (lf 100064618414134)) (node (node (lf 15235063971) (lf 8855473082258443518004) (lf 15235063971) (lf 15235063971)) (node (lf 14966972615) (lf 10738139168) (lf 14966972615) (lf 14966972615)) (lf 3162391) (lf 126453166162020))) (node (node (node (lf 614411) (lf 8486466127796380549144) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 136347495776314) (lf 4228259887) (lf 4228259887)) (node (lf 141302345375905) (lf 15570911306) (lf 141302345375905) (lf 141302345375905)) (lf 3277151)) (node (node (lf 1482909) (lf 963856088875843612) (lf 1482909) (lf 1482909)) (node (lf 11437512784544503578662) (lf 123152416669792) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 7449927759) (lf 1116976279532273688)) (node (node (lf 12819112095) (lf 1116987273641803820) (lf 12819112095) (lf 12819112095)) (node (lf 47834058006599) (lf 104463000387596) (lf 47834058006599) (lf 47834058006599)) (lf 140754200477928) (lf 7114014731)) (node (node (lf 98967590576290) (lf 864791190724673590) (lf 98967590576290) (lf 98967590576290)) (node (lf 132506252353681) (lf 765702102512386084) (lf 132506252353681) (lf 132506252353681)) (lf 3195173) (lf 702645109585575960))) (node (node (node (lf 1302673) (lf 1116976278525526040) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 8486511185782886891584) (lf 1450033) (lf 1450033)) (node (lf 23891583012) (lf 8191291221909447508030) (lf 23891583012) (lf 23891583012)) (lf 3457387)) (node (node (lf 7896026205551489900678) (lf 9150666010240467468316) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1414162721943142426) (lf 9150666050922397696102) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 141303419363561) (lf 864785690750451723)) (node (node (lf 53328528744465) (lf 1116991671687921716) (lf 53328528744465) (lf 53328528744465)) (node (lf 1477229061188665352) (lf 104463671476246) (lf 1477229061188665352) (lf 1477229061188665352)) (lf 17248952545) (lf 117656804573256)) (node (node (lf 15637733541) (lf 8855401025763917086774) (lf 15637733541) (lf 15637733541)) (node (lf 122609976533143) (lf 104464745218086) (lf 122609976533143) (lf 122609976533143)) (lf 3244337) (lf 8855211858086892765208)))) (node (node (node (node (lf 1204363) (lf 819738702179123224) (lf 1204363) (lf 1204363)) (node (lf 783720904639398026) (lf 105559827677242) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14899822746) (lf 114360618450986) (lf 14899822746) (lf 14899822746)) (lf 3408193)) (node (node (lf 5435957257) (lf 819740900799725596) (lf 5435957257) (lf 5435957257)) (node (lf 132503030833297) (lf 1035951066443415624) (lf 132503030833297) (lf 132503030833297)) (node (lf 8781695141208057757862) (lf 1071984269562069086) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3187075)) (node (node (lf 1286173) (lf 94565114003500) (lf 1286173) (lf 1286173)) (node (lf 106115691372719) (lf 1044943974328483848) (lf 106115691372719) (lf 106115691372719)) (lf 1666396739890462770) (lf 98965375451188)) (node (node (lf 8264866511433774596240) (lf 8855401024664405458996) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 5302214727) (lf 108861986488346) (lf 5302214727) (lf 5302214727)) (lf 3326217) (lf 1080981567373705302))) (node (node (node (lf 1122313) (lf 864774698452910104) (lf 1122313) (lf 1122313)) (node (lf 103915728511141) (lf 1035951066443415610) (lf 103915728511141) (lf 103915728511141)) (node (lf 6510338137) (lf 12751405118) (lf 6510338137) (lf 6510338137)) (lf 3342667)) (node (node (lf 1237139) (lf 864776897073512476) (lf 1237139) (lf 1237139)) (node (lf 1482805) (lf 1008923971389489238) (lf 1482805) (lf 1482805)) (lf 1941677) (lf 83572212318232)) (node (node (lf 2214846491) (lf 1008900881242652716) (lf 2214846491) (lf 2214846491)) (node (lf 141300197744801) (lf 7453232280287582666764) (lf 141300197744801) (lf 141300197744801)) (lf 16712130791) (lf 100064618692662)) (node (node (lf 12013887651) (lf 9150666023434607001652) (lf 12013887651) (lf 12013887651)) (node (lf 62127843434569) (lf 855771896036704288) (lf 62127843434569) (lf 62127843434569)) (lf 3293463) (lf 136347495727115))) (node (node (node (lf 1663115) (lf 1008889886126374936) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 105559827742784) (lf 7449468971) (lf 7449468971)) (node (lf 1153045214564843680) (lf 130855843250256) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3375461)) (node (node (lf 47832447000599) (lf 1008892085149630492) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642841239) (lf 8855473106447699329120) (lf 105015642841239) (lf 105015642841239)) (lf 132507192058031) (lf 864776894657298443)) (node (node (lf 14966579355) (lf 8264961099116549947444) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821735768226848774) (lf 9395961868) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2105581) (lf 105557948628999)) (node (node (lf 10847144907794593103878) (lf 9150449851752004452406) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1761367) (lf 7305703376888051138596) (lf 1761367) (lf 1761367)) (lf 3211559) (lf 8855139800492854706200))) (node (node (node (lf 1433739) (lf 8486276978811053899804) (lf 1433739) (lf 1433739)) (node (lf 62125695672337) (lf 1035933474257403968) (lf 62125695672337) (lf 62125695672337)) (node (lf 13208400242012121219142) (lf 1071961172301512766) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3375473)) (node (node (lf 48930482233367) (lf 810742497637990444) (lf 48930482233367) (lf 48930482233367)) (node (lf 12685058221) (lf 82472499068936) (lf 12685058221) (lf 12685058221)) (lf 132507057660081) (lf 94565113888779)) (node (node (lf 87046201075363972919787536) (lf 864790091213045812) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1486230763019452426) (lf 122055857782806) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 3187075) (lf 123151745351691)) (node (node (lf 11879620745) (lf 1008906379203444790) (lf 11879620745) (lf 11879620745)) (node (lf 135254830145686) (lf 11140792358) (lf 135254830145686) (lf 135254830145686)) (lf 3424565) (lf 7084360455804573614104))))) (node (node (node (node (node (lf 286725) (lf 8486313005409049673752) (lf 286725) (lf 286725)) (node (lf 127555161342116) (lf 1080963973644058678) (lf 127555161342116) (lf 127555161342116)) (node (lf 66526426882121) (lf 936839987864404006) (lf 66526426882121) (lf 66526426882121)) (lf 3408183)) (node (node (lf 1433759) (lf 810733699665920028) (lf 1433759) (lf 1433759)) (node (lf 11879702701) (lf 8855473088855513284672) (lf 11879702701) (lf 11879702701)) (node (lf 128108608643271) (lf 127556637098054) (lf 128108608643271) (lf 128108608643271)) (lf 3539313)) (node (node (lf 10805780631) (lf 819749695013699628) (lf 10805780631) (lf 10805780631)) (node (lf 35738356244535) (lf 747672310840082440) (lf 35738356244535) (lf 35738356244535)) (lf 9445818464107210014928) (lf 98959939239947)) (node (node (lf 123705863954585) (lf 963869282075738164) (lf 123705863954585) (lf 123705863954585)) (node (lf 1941707) (lf 891795195497594902) (lf 1941707) (lf 1941707)) (lf 3350935) (lf 9329000520))) (node (node (node (lf 2483101701) (lf 963853888912834584) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 123151745351738) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510338135) (lf 1071984266072408106) (lf 6510338135) (lf 6510338135)) (lf 3162439)) (node (node (lf 10805715085) (lf 864776894657544220) (lf 10805715085) (lf 10805715085)) (node (lf 8855301943827497320592) (lf 7114358856) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 16712016103) (lf 3408255)) (node (node (lf 1279039888305635340) (lf 9150449846254446313516) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105565935485086) (lf 8781325796003048243212) (lf 105565935485086) (lf 105565935485086)) (lf 2023543) (lf 98965375500340)) (node (node (lf 1335331) (lf 8855446060660679245876) (lf 1335331) (lf 1335331)) (node (lf 14027448523) (lf 936833390794637338) (lf 14027448523) (lf 14027448523)) (lf 3293453) (lf 123154362876000))) (node (node (node (lf 9740205143287027277830) (lf 83569595187224) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8707655931444491223180) (lf 7114358842) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53332689952801) (lf 114362497499206) (lf 53332689952801) (lf 53332689952801)) (lf 3359063)) (node (node (lf 12013756563) (lf 963856087936204828) (lf 12013756563) (lf 12013756563)) (node (lf 12685058227) (lf 1080981565830103126) (lf 12685058227) (lf 12685058227)) (lf 62129856897071) (lf 1008889888743620632)) (node (node (lf 4228112411) (lf 1035922479141126188) (lf 4228112411) (lf 4228112411)) (node (lf 1153027620231151776) (lf 765688908372852748) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 16577650871) (lf 4832313355)) (node (node (lf 55528894341157) (lf 1035927976698921014) (lf 55528894341157) (lf 55528894341157)) (node (lf 101553901350691461298454544) (lf 999887084515426336) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3195163) (lf 136347495776267))) (node (node (node (lf 11611021453) (lf 1035911484024848408) (lf 11611021453) (lf 11611021453)) (node (lf 16040468655) (lf 8265105220901695832128) (lf 16040468655) (lf 16040468655)) (node (lf 6778806307) (lf 15973810286) (lf 6778806307) (lf 6778806307)) (lf 3359079)) (node (node (lf 118208171548823) (lf 1035913683048103964) (lf 118208171548823) (lf 118208171548823)) (node (lf 1107989974220161174) (lf 126450951569508) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1080995317645164718) (lf 1116978477548142599)) (node (node (lf 35736342749213) (lf 9150404814656219037748) (lf 35736342749213) (lf 35736342749213)) (node (lf 1035945575865442438) (lf 8781541968785162420236) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 210014640652382) (lf 1008911876090232843)) (node (node (lf 12282355879) (lf 100062672257078) (lf 12282355879) (lf 12282355879)) (node (lf 52232641372183) (lf 114360215797796) (lf 52232641372183) (lf 52232641372183)) (lf 3195179) (lf 7084324427007554584600)))) (node (node (node (node (lf 548875) (lf 819738698957897752) (lf 548875) (lf 548875)) (node (lf 127555161325704) (lf 9150620988537844842550) (lf 127555161325704) (lf 127555161325704)) (node (lf 53332287234073) (lf 96768432144426) (lf 53332287234073) (lf 53332287234073)) (lf 3391803)) (node (node (lf 1187857) (lf 810733701947621404) (lf 1187857) (lf 1187857)) (node (lf 16174686383) (lf 1008923970718318664) (lf 16174686383) (lf 16174686383)) (node (lf 131407143526599) (lf 127556905533514) (lf 131407143526599) (lf 131407143526599)) (lf 3375481)) (node (node (lf 87971199107208) (lf 8855256905078282829868) (lf 87971199107208) (lf 87971199107208)) (node (lf 4362592287) (lf 114358336749576) (lf 4362592287) (lf 4362592287)) (lf 9445818464106941382832) (lf 963869285364187188)) (node (node (lf 106113677893777) (lf 98963160629300) (lf 106113677893777) (lf 106113677893777)) (node (lf 1941645) (lf 8191291199919214952470) (lf 1941645) (lf 1941645)) (lf 3547567) (lf 1008923973335646294))) (node (node (node (lf 188423) (lf 83569997725720) (lf 188423) (lf 188423)) (node (lf 1351106279510458404) (lf 131948912115770) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15101321423) (lf 11811881008) (lf 15101321423) (lf 15101321423)) (lf 3293511)) (node (node (lf 11879456905) (lf 85768618328092) (lf 11879456905) (lf 11879456905)) (node (lf 3959873587) (lf 1080990361923141704) (lf 3959873587) (lf 3959873587)) (lf 1630363545429098570) (lf 117656804573195)) (node (node (lf 12684861595) (lf 94565114118188) (lf 12684861595) (lf 12684861595)) (node (lf 35738356162593) (lf 90169349013516) (lf 35738356162593) (lf 35738356162593)) (lf 8121147447) (lf 1116991672963498036)) (node (node (lf 11208532131) (lf 1080962874132430900) (lf 11208532131) (lf 11208532131)) (node (lf 13893198023) (lf 104464342564896) (lf 13893198023) (lf 13893198023)) (lf 3260687) (lf 1117015862219309152))) (node (node (node (lf 106507) (lf 1116976278525247512) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 1080990361923141690) (lf 1433647) (lf 1433647)) (node (lf 12986944728738332016672) (lf 130855172161606) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3227993)) (node (node (lf 12147990681) (lf 85769021095964) (lf 12147990681) (lf 12147990681)) (node (lf 1499191) (lf 1117010363385987158) (lf 1499191) (lf 1499191)) (lf 61030076833839) (lf 83569997447179)) (node (node (lf 6375858207) (lf 1035922479409578028) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 7305703363693911605260) (lf 5033746499) (lf 5033746499)) (lf 206716307161176) (lf 123154631229498)) (node (node (lf 11611185315) (lf 864791188845625398) (lf 11611185315) (lf 11611185315)) (node (lf 16175079633) (lf 93469494558756) (lf 16175079633) (lf 16175079633)) (lf 3211553) (lf 6641530511643681980440))) (node (node (node (lf 81605370723245044590002182) (lf 1035911484293300248) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 8855401031261475225664) (lf 12819226791) (lf 12819226791)) (node (lf 23891583074) (lf 8781541996272953114686) (lf 23891583074) (lf 23891583074)) (lf 3359083)) (node (node (lf 6715326495144419672198) (lf 9150620974244193681436) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1414164371814629418) (lf 136347495776356) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 202317723713616) (lf 810742494416699403)) (node (node (lf 53328528777241) (lf 98962757861428) (lf 53328528777241) (lf 53328528777241)) (node (lf 48933703852041) (lf 87970996813846) (lf 48933703852041) (lf 48933703852041)) (lf 17249018097) (lf 1080969471201902603)) (node (node (lf 8486322024707295297670) (lf 963870382527004726) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 103367511432038939215052822) (lf 1071984265669754916) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3522861) (lf 774702705502683160)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8264961083723387158552) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 105557948629050) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966939803) (lf 1044931881982099498) (lf 14966939803) (lf 14966939803)) (lf 3277119)) (node (node (lf 5435957261) (lf 7084369465202851627036) (lf 5435957261) (lf 5435957261)) (node (lf 16174686381) (lf 1080981565829988424) (lf 16174686381) (lf 16174686381)) (node (lf 131407143297191) (lf 1044957173300052048) (lf 131407143297191) (lf 131407143297191)) (lf 3473785)) (node (node (lf 10671595675) (lf 963864884029112364) (lf 10671595675) (lf 10671595675)) (node (lf 4228341791) (lf 855758701897170952) (lf 4228341791) (lf 4228341791)) (lf 811091) (lf 1008905279020367883)) (node (node (lf 123708011454617) (lf 963869283015376948) (lf 123708011454617) (lf 123708011454617)) (node (lf 5436465223) (lf 93468823470106) (lf 5436465223) (lf 5436465223)) (lf 3227913) (lf 1035945571368353878))) (node (node (node (lf 1237127) (lf 8265006119719660945432) (lf 1237127) (lf 1237127)) (node (lf 103915728511147) (lf 1035945568885194810) (lf 103915728511147) (lf 103915728511147)) (node (lf 14967038111) (lf 1071984266475061296) (lf 14967038111) (lf 14967038111)) (lf 3162443)) (node (node (lf 14027202705) (lf 1116978477548388380) (lf 14027202705) (lf 14027202705)) (node (lf 12282388643) (lf 1117024657037197384) (lf 12282388643) (lf 12282388643)) (lf 13355938164155175485482) (lf 810731499300257803)) (node (node (lf 12684861581) (lf 963864884968865836) (lf 12684861581) (lf 12684861581)) (node (lf 106115691421857) (lf 1044925282898968588) (lf 106115691421857) (lf 106115691421857)) (lf 7986798679) (lf 963870384875814966)) (node (node (lf 11476983971) (lf 9150620987438333214772) (lf 11476983971) (lf 11476983971)) (node (lf 16040714439) (lf 15570567200) (lf 16040714439) (lf 16040714439)) (lf 3211543) (lf 9060565092))) (node (node (node (lf 1155211) (lf 963853890255241240) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 1117024657037197370) (lf 7449485359) (lf 7449485359)) (node (lf 140752589668560) (lf 13959364688) (lf 140752589668560) (lf 140752589668560)) (lf 3318163)) (node (node (lf 98966516727954) (lf 8486466129995403804700) (lf 98966516727954) (lf 98966516727954)) (node (lf 11437512784544503578646) (lf 1080987063388242016) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 7449927727) (lf 810733703893778460)) (node (node (lf 14966595743) (lf 9150666019036560490540) (lf 14966595743) (lf 14966595743)) (node (lf 56630687899719) (lf 108861046964236) (lf 56630687899719) (lf 56630687899719)) (lf 17181909238) (lf 131948912001035)) (node (node (lf 1368103) (lf 8486367065097252634678) (lf 1368103) (lf 1368103)) (node (lf 1080987069898670224) (lf 1044928583044513828) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3227941) (lf 702645111464624152))) (node (node (node (lf 1433745) (lf 9150666008041444212760) (lf 1433745) (lf 1433745)) (node (lf 35737416622125) (lf 1008911876761583680) (lf 35737416622125) (lf 35737416622125)) (node (lf 1892455) (lf 8781587032269226901566) (lf 1892455) (lf 1892455)) (lf 3539307)) (node (node (lf 7896026205551422750854) (lf 6715425585324827770924) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953559221) (lf 1117024657037197418) (lf 12953559221) (lf 12953559221)) (lf 132507192074449) (lf 94567060275244)) (node (node (lf 53330676293657) (lf 864790089333997620) (lf 53330676293657) (lf 53330676293657)) (node (lf 12101460473106039095304) (lf 108861718052886) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 17248952513) (lf 117653516124171)) (node (node (lf 11879637129) (lf 9150548930943806783542) (lf 11879637129) (lf 11879637129)) (node (lf 135804653068439) (lf 108862791794726) (lf 135804653068439) (lf 135804653068439)) (lf 3309873) (lf 9150359763266782461976)))) (node (node (node (node (lf 1335435) (lf 8855256894083166552088) (lf 1335435) (lf 1335435)) (node (lf 95669055742090) (lf 1035933474257109050) (lf 95669055742090) (lf 95669055742090)) (node (lf 1654938) (lf 11409227818) (lf 1654938) (lf 1654938)) (lf 3440961)) (node (node (lf 3288604689) (lf 8486322014807327686684) (lf 3288604689) (lf 3288604689)) (node (lf 12953460881) (lf 123152416637000) (lf 12953460881) (lf 12953460881)) (lf 9076843046387410583718) (lf 3219847)) (node (node (lf 18143888236557) (lf 1116987273641410604) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691372703) (lf 1044949471886704648) (lf 106115691372703) (lf 106115691372703)) (lf 2023651) (lf 1035926877187244039)) (node (node (lf 8265006124671624773784) (lf 9150548929844295155764) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 7449731147) (lf 111061009776666) (lf 7449731147) (lf 7449731147)) (lf 3178765) (lf 1117010364392734806))) (node (node (node (lf 40133852274697) (lf 8855301930079440338968) (lf 40133852274697) (lf 40133852274697)) (node (lf 103915728511117) (lf 123152416636986) (lf 103915728511117) (lf 103915728511117)) (node (lf 6510338129) (lf 122058542137406) (lf 6510338129) (lf 6510338129)) (lf 3178833)) (node (node (lf 1269907) (lf 8486367050803601473564) (lf 1269907) (lf 1269907)) (node (lf 169328347856932) (lf 8855446079352376918102) (lf 169328347856932) (lf 169328347856932)) (lf 1957999) (lf 83571943997464)) (node (node (lf 2214846487) (lf 8486511174787770613804) (lf 2214846487) (lf 2214846487)) (node (lf 106115557105825) (lf 8191102043237306908684) (lf 106115557105825) (lf 106115557105825)) (lf 16712130775) (lf 1080963973643681803)) (node (node (lf 15235113123) (lf 100060390441014) (lf 15235113123) (lf 15235113123)) (node (lf 62128917192777) (lf 8191210140623480274976) (lf 62128917192777) (lf 62128917192777)) (lf 3326231) (lf 136348770959460))) (node (node (node (lf 1155085) (lf 8486511163792654336024) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 1035933474257174592) (lf 4228243495) (lf 4228243495)) (node (lf 140752589553824) (lf 14898937944) (lf 140752589553824) (lf 140752589553824)) (lf 3391845)) (node (node (lf 84022336846697872777953286) (lf 8486511165991677591580) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642742935) (lf 9150621011627589025888) (lf 105015642742935) (lf 105015642742935)) (lf 131957436235982) (lf 963856091224653852)) (node (node (lf 12819095703) (lf 819754094939258932) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821735768159698950) (lf 15570403340) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2105533) (lf 105562176553024)) (node (node (lf 10847144912193109417990) (lf 963870381587365942) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 52232775721043) (lf 792723700276658212) (lf 52232775721043) (lf 52232775721043)) (lf 3227943) (lf 9150287705672744402968))) (node (node (node (lf 1695883) (lf 8855211860285916020764) (lf 1695883) (lf 1695883)) (node (lf 62126769446929) (lf 105560230625344) (lf 62126769446929) (lf 62126769446929)) (node (lf 13208400242012121219110) (lf 1071984267414585406) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408241)) (node (node (lf 48929945346057) (lf 810742498040643628) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685058205) (lf 7305586267904576503816) (lf 12685058205) (lf 12685058205)) (lf 141303419314385) (lf 94567328989228)) (node (node (lf 87046201075363972785569808) (lf 8486367063997741006900) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 12175328513094792527882) (lf 15570485270) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 3195139) (lf 123154631229512)) (node (node (lf 15637815461) (lf 8855446061760190873654) (lf 15637815461) (lf 15637815461)) (node (lf 135254360244374) (lf 122056931524646) (lf 135254360244374) (lf 135254360244374)) (lf 3473717) (lf 810731500642664472))))) (node (node (node (node (node (lf 548869) (lf 810731502924365848) (lf 548869) (lf 548869)) (node (lf 1044931881714614408) (lf 1116992771199893558) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 48934106505241) (lf 127554489614374) (lf 48934106505241) (lf 48934106505241)) (lf 3424567)) (node (node (lf 1695903) (lf 8264952078723155656732) (lf 1695903) (lf 1695903)) (node (lf 106114751783085) (lf 9150620994035402981440) (lf 106114751783085) (lf 106114751783085)) (node (lf 135805726957799) (lf 1071965570348023878) (lf 135805726957799) (lf 135805726957799)) (lf 3359091)) (node (node (lf 10268893321) (lf 819749696892747820) (lf 10268893321) (lf 10268893321)) (node (lf 4362592315) (lf 96766150443016) (lf 4362592315) (lf 4362592315)) (lf 9445818464107210014896) (lf 864790093561856052)) (node (node (lf 123708011454623) (lf 1008905279020531764) (lf 123708011454623) (lf 123708011454623)) (node (lf 1663117) (lf 1044943975268007958) (lf 1663117) (lf 1663117)) (lf 3449251) (lf 131950455947336))) (node (node (node (lf 2483134469) (lf 1008889885857628184) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131661) (lf 6711476282) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376054815) (lf 104465416306736) (lf 6376054815) (lf 6376054815)) (lf 3211591)) (node (node (lf 11879456909) (lf 85766739279900) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 131948912345160) (lf 1466419) (lf 1466419)) (lf 16712081641) (lf 3441023)) (node (node (lf 10805813403) (lf 963864884029227052) (lf 10805813403) (lf 10805813403)) (node (lf 864796144030826654) (lf 7453178237092054122508) (lf 864796144030826654) (lf 864796144030826654)) (lf 991351) (lf 1080962874132037643)) (node (node (lf 2617548835) (lf 9150593965840568942644) (lf 2617548835) (lf 2617548835)) (node (lf 14027448519) (lf 90170691190816) (lf 14027448519) (lf 14027448519)) (lf 3162383) (lf 123152416636939))) (node (node (node (lf 10268844169) (lf 1035911484024619032) (lf 10268844169) (lf 10268844169)) (node (lf 8707709976289488486540) (lf 131948912345146) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510288929) (lf 13288276038) (lf 6510288929) (lf 6510288929)) (lf 3408215)) (node (node (lf 1253523) (lf 1008892084880998428) (lf 1253523) (lf 1253523)) (node (lf 12148170917) (lf 1117010363385938006) (lf 12148170917) (lf 12148170917)) (lf 7584211023) (lf 83571944226840)) (node (node (lf 6375596059) (lf 94565114347564) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933595480224) (lf 1044928581433901068) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 2039929) (lf 117656804573242)) (node (node (lf 55528894275589) (lf 100062672142390) (lf 55528894275589) (lf 55528894275589)) (node (lf 15101206735) (lf 127554086961184) (lf 15101206735) (lf 15101206735)) (lf 3244315) (lf 136348770959466))) (node (node (node (lf 11611119757) (lf 83569998069784) (lf 11611119757) (lf 11611119757)) (node (lf 11745452199) (lf 963875880085143616) (lf 11745452199) (lf 11745452199)) (node (lf 7181492323) (lf 891817185730150462) (lf 7181492323) (lf 7181492323)) (lf 3408231)) (node (node (lf 118209782161559) (lf 85769021325340) (lf 118209782161559) (lf 118209782161559)) (node (lf 1107986125593821334) (lf 1080990361923141732) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 131407076245678) (lf 1116978478555529244)) (node (node (lf 35736342749209) (lf 98960878813236) (lf 35736342749209) (lf 35736342749209)) (node (lf 48933703852103) (lf 8781650055176219508748) (lf 48933703852103) (lf 48933703852103)) (lf 210014640652350) (lf 105559827677195)) (node (node (lf 15503581351) (lf 1080963973643829302) (lf 15503581351) (lf 15503581351)) (node (lf 103367511432038939215151174) (lf 11006574628) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3244331) (lf 774702703623634968)))) (node (node (node (node (lf 286739) (lf 7084369463003828371480) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 1080963973644107830) (lf 1400875) (lf 1400875)) (node (lf 66526963769369) (lf 7010555475006696325162) (lf 66526963769369) (lf 66526963769369)) (lf 3440955)) (node (node (lf 1140957193) (lf 8855247889082935050268) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607919) (lf 117654455763016) (lf 132504104607919) (lf 132504104607919)) (node (lf 131407143526567) (lf 999913472794493008) (lf 131407143526567) (lf 131407143526567)) (lf 3408249)) (node (node (lf 1269787) (lf 9150404810258172526636) (lf 1269787) (lf 1269787)) (node (lf 34638576148527) (lf 9127526408) (lf 34638576148527) (lf 34638576148527)) (lf 9445818463007429755056) (lf 963869282075574283)) (node (node (lf 123705863938193) (lf 1080962874132201524) (lf 123705863938193) (lf 123705863938193)) (node (lf 129756332376204) (lf 999881586957287446) (lf 129756332376204) (lf 129756332376204)) (lf 3383707) (lf 117657073123414))) (node (node (node (lf 319495) (lf 1080947480969297944) (lf 319495) (lf 319495)) (node (lf 1351106279510458380) (lf 136347495497786) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 15101321375) (lf 15570698288) (lf 15101321375) (lf 15101321375)) (lf 3342663)) (node (node (lf 14026940553) (lf 1035913683047759900) (lf 14026940553) (lf 14026940553)) (node (lf 12282405043) (lf 1117019159478976584) (lf 12282405043) (lf 12282405043)) (lf 1630363545429098538) (lf 702645113813434392)) (node (node (lf 10805813389) (lf 1080958476085690412) (lf 10805813389) (lf 10805813389)) (node (lf 175926223028272) (lf 7010501415318493364236) (lf 175926223028272) (lf 175926223028272)) (lf 974951) (lf 100059450884107)) (node (node (lf 11476967587) (lf 1116991671688265780) (lf 11476967587) (lf 11476967587)) (node (lf 14966972619) (lf 108862389141536) (lf 14966972619) (lf 14966972619)) (lf 3293455) (lf 126452897726564))) (node (node (node (lf 221195) (lf 8265105198911463276568) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 1117019159478976570) (lf 3288719403) (lf 3288719403)) (node (lf 141302345490641) (lf 114362765934666) (lf 141302345490641) (lf 141302345490641)) (lf 3277145)) (node (node (lf 1286297) (lf 1080949679992668188) (lf 1286297) (lf 1286297)) (node (lf 34638307581975) (lf 9150666042126304673878) (lf 34638307581975) (lf 34638307581975)) (lf 7449960527) (lf 1080947482513244184)) (node (node (lf 10805829787) (lf 8855473077860397006892) (lf 10805829787) (lf 10805829787)) (node (lf 1630279) (lf 792710506137124876) (lf 1630279) (lf 1630279)) (lf 25233924184) (lf 6711361547)) (node (node (lf 12148056227) (lf 7896071254737473241142) (lf 12148056227) (lf 12148056227)) (node (lf 15101206673) (lf 7010528450110397169700) (lf 15101206673) (lf 15101206673)) (lf 3244321) (lf 702645108646051864))) (node (node (node (lf 1187979) (lf 8855473066865280729112) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 9150548936441364922432) (lf 16040452263) (lf 16040452263)) (node (lf 195719848542244) (lf 1044946176975650878) (lf 195719848542244) (lf 195719848542244)) (lf 3391851)) (node (node (lf 7895918115861830975622) (lf 1080949679992946716) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1414164371814629402) (lf 1117024657037197412) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 202317723713584) (lf 819749693805658123)) (node (node (lf 35736342732817) (lf 1035926877187293236) (lf 35736342732817) (lf 35736342732817)) (node (lf 1477229061658452038) (lf 91269531746326) (lf 1477229061658452038) (lf 1477229061658452038)) (lf 17249018081) (lf 1116998270033264704)) (node (node (lf 11879637157) (lf 8486466144289054965814) (lf 11879637157) (lf 11879637157)) (node (lf 103367511432038389123694614) (lf 93469628776486) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3178801) (lf 8486276976612030644248)))) (node (node (node (node (lf 1204359) (lf 819738701776470040) (lf 1204359) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 963875879145439290) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1818826) (lf 104465013653546) (lf 1818826) (lf 1818826)) (lf 3350935)) (node (node (lf 2214731785) (lf 819740898920677404) (lf 2214731785) (lf 2214731785)) (node (lf 106114751766673) (lf 1117010363385823304) (lf 106114751766673) (lf 106114751766673)) (node (lf 135805189808295) (lf 127558247759960) (lf 135805189808295) (lf 135805189808295)) (lf 3506553)) (node (node (lf 10537361555) (lf 1008900880973905964) (lf 10537361555) (lf 10537361555)) (node (lf 4228309039) (lf 8781505937789120135176) (lf 4228309039) (lf 4228309039)) (lf 811059) (lf 1008905281906409524)) (node (node (lf 123708011454609) (lf 8486466143189543338036) (lf 123708011454609) (lf 123708011454609)) (node (lf 6376005711) (lf 96767358402586) (lf 6376005711) (lf 6376005711)) (lf 3260681) (lf 117654858416139))) (node (node (node (lf 1368199) (lf 864774698050256920) (lf 1368199) (lf 1368199)) (node (lf 103915460059301) (lf 1117010363385823290) (lf 103915460059301) (lf 103915460059301)) (node (lf 1008928926440472734) (lf 108864402407486) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3195211)) (node (node (lf 1204243) (lf 864776895194464284) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 1008923970986836054) (lf 12282388627) (lf 12282388627)) (lf 1974509) (lf 810731505138958360)) (node (node (lf 846764701413228684) (lf 8486466138791496826924) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115691323553) (lf 91268860657676) (lf 106115691323553) (lf 106115691323553)) (lf 7986798647) (lf 1008906381149601846)) (node (node (lf 12013854883) (lf 1080962874132480052) (lf 12013854883) (lf 12013854883)) (node (lf 16040845519) (lf 130852622024736) (lf 16040845519) (lf 16040845519)) (lf 3227927) (lf 131950455947364))) (node (node (node (lf 1269899) (lf 8855401009271242670104) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 963875879145504832) (lf 3154468903) (lf 3154468903)) (node (lf 123709957996704) (lf 122059750096976) (lf 123709957996704) (lf 123709957996704)) (lf 3490145)) (node (node (lf 1237015) (lf 963856089278496796) (lf 1237015) (lf 1237015)) (node (lf 11437512780695877238806) (lf 1117015860944076896) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 110620845065368920025317422) (lf 85770967138332)) (node (node (lf 10671579287) (lf 819754093060210740) (lf 10671579287) (lf 10671579287)) (node (lf 98530627489893313900199942) (lf 111060070252556) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16712122600) (lf 136347495383051)) (node (node (lf 56628540203047) (lf 864791191127326774) (lf 56628540203047) (lf 56628540203047)) (node (lf 5839151171) (lf 96768029491236) (lf 5839151171) (lf 5839151171)) (lf 3309861) (lf 8486204919017992585240))) (node (node (node (lf 1695889) (lf 774704902646890524) (lf 1695889) (lf 1695889)) (node (lf 62126769446959) (lf 8855446067257749012544) (lf 62126769446959) (lf 62126769446959)) (node (lf 61029808136231) (lf 999903577189843006) (lf 61029808136231) (lf 61029808136231)) (lf 3285391)) (node (node (lf 1253401) (lf 810742495758942252) (lf 1253401) (lf 1253401)) (node (lf 12953559213) (lf 76974940848136) (lf 12953559213) (lf 12953559213)) (lf 132507191877809) (lf 1008900880973791243)) (node (node (lf 53330676293649) (lf 7896071253637961613364) (lf 53330676293649) (lf 53330676293649)) (node (lf 1477229061658451976) (lf 114359276273686) (lf 1477229061658451976) (lf 1477229061658451976)) (lf 17248821441) (lf 123151745351687)) (node (node (lf 15637815463) (lf 1008906378800791606) (lf 15637815463) (lf 15637815463)) (node (lf 135254830145734) (lf 111061815083046) (lf 135254830145734) (lf 135254830145734)) (lf 3375413) (lf 6715425574329711493144)))) (node (node (node (node (lf 1335443) (lf 9150404799263056248856) (lf 1335443) (lf 1335443)) (node (lf 94569476931722) (lf 105560230330426) (lf 94569476931722) (lf 94569476931722)) (node (lf 794653) (lf 15570649130) (lf 794653) (lf 794653)) (lf 3473729)) (node (node (lf 5436088337) (lf 819740901202378780) (lf 5436088337) (lf 5436088337)) (node (lf 16174817457) (lf 1080987063388209224) (lf 16174817457) (lf 16174817457)) (lf 9076870068535266164902) (lf 3416479)) (node (node (lf 2214830107) (lf 864785691287486508) (lf 2214830107) (lf 2214830107)) (node (lf 864796144030826654) (lf 999873890375893000) (lf 864796144030826654) (lf 864796144030826654)) (lf 2023603) (lf 98963160465415)) (node (node (lf 8265006124671624773776) (lf 1008905279289163828) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 6375989319) (lf 114359544709146) (lf 6375989319) (lf 6375989319)) (lf 3195149) (lf 123152013983755))) (node (node (node (lf 9739988966106397196292) (lf 9150449835259330035736) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 103915460010125) (lf 1080987063388209210) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510338081) (lf 15570812990) (lf 6510338081) (lf 6510338081)) (lf 3211601)) (node (node (lf 1466515) (lf 864776897476165660) (lf 1466515) (lf 1466515)) (node (lf 20669964338) (lf 9150593984532266614870) (lf 20669964338) (lf 20669964338)) (lf 62129856929895) (lf 83572212432920)) (node (node (lf 4228128799) (lf 1008900881645305900) (lf 4228128799) (lf 4228128799)) (node (lf 141300197630113) (lf 93467883945996) (lf 141300197630113) (lf 141300197630113)) (lf 16712130743) (lf 105557411708939)) (node (node (lf 8338730055520019054755) (lf 963870381587251254) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 62127843385361) (lf 1044939577892519968) (lf 62127843385361) (lf 62127843385361)) (lf 3408153) (lf 126450951569419))) (node (node (node (lf 80999653353768227677749252) (lf 1008889886529028120) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 105560230395968) (lf 7449468967) (lf 7449468967)) (node (lf 1859683) (lf 1900632) (lf 1859683) (lf 1859683)) (lf 3424613)) (node (node (lf 84023517438318590189256710) (lf 1008892085552283676) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802505322647) (lf 1080987063388291168) (lf 135802505322647) (lf 135802505322647)) (lf 131957436235950) (lf 85768618082315)) (node (node (lf 14966579351) (lf 8486322028001467220020) (lf 14966579351) (lf 14966579351)) (node (lf 117661570228358) (lf 7305766414088694906892) (lf 117661570228358) (lf 117661570228358)) (lf 1941693) (lf 105557948629003)) (node (node (lf 11745419427) (lf 1008906378532159542) (lf 11745419427) (lf 11745419427)) (node (lf 52232775721031) (lf 1044931881579446308) (lf 52232775721031) (lf 52232775721031)) (lf 3260711) (lf 6641602569237720039448))) (node (node (node (lf 1302663) (lf 9150359765465805717532) (lf 1302663) (lf 1302663)) (node (lf 11215908654132681342992) (lf 1080969471202197568) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 13208400238163494748198) (lf 8191291226307494019142) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3441009)) (node (node (lf 48930482233353) (lf 9150395803058917769260) (lf 48930482233353) (lf 48930482233353)) (node (lf 12684992669) (lf 8191029983444245594120) (lf 12684992669) (lf 12684992669)) (lf 141303419314353) (lf 1080958476085461003)) (node (node (lf 106113677910173) (lf 864790091615698996) (lf 106113677910173) (lf 106113677910173)) (node (lf 1486246156383641610) (lf 7305766419586253045782) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 3219847) (lf 9060515912)) (node (node (lf 15637717129) (lf 9150593966940080570422) (lf 15637717129) (lf 15637717129)) (node (lf 53332287348809) (lf 15570616358) (lf 53332287348809) (lf 53332287348809)) (lf 3506485) (lf 7896017195049270280216))))))
set_option maxRecDepth 524288 in
private def p24628 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd407a404980660122078c03501e103be01a80ee8233015c08c436380720d8a1afc03906bd340e29d8d02994300dc6504ddd81fe05e26a6c151006a04146a6404588960db40224ddb846217f42f5c6830bd5376617b824299db15dc6764dd785f6375625d82429ba715bc29e85509acb0bdc1a145e59aca17926cdc5771aaf0bdc6594365828a00bc1678d9a869300e41b24341869215741a0463b8c2e18ea2e1c69b0b8534fe69f82111aad374602680930456009c02f4dcf80ae056c6e64cb980b232e22d6c22b012634f20edc02f03b501b62d6806c9b9b02d46e5c3a9011517662ec80629b93224c18588a49b8f0a2c0454dc5851a022a6e1c6250b21161601580530b0a36b26e0c6850c4618841994cef805633ba6dfc47b0a36199a6dec05500b60e3a6afcd5f00d936ee12b8d3e8c4f189c31bc69d0c6d0a6e14d808a9b7310e41e04d6180da358406f4db785ba0ca26dac63d078101160228d7d9afa05ea6d9c2cf0b7536c6011806299df0a0c6778d3e9b5b0e4c015834d1b5936be0158dad86d20d622d8c5b100d9169e03685a70d3616440214dab805603e406f4da1888a36826d4c5950c81350e2d3806c8d13350c0ed451b8d3e1a2428d4d6b805635aa6d3c0971b4b00ac0224d6b804a00fa6a5c0f9012e09442dd4d39805634e22f0c445078916ee01585bb0caa17840ec800f000a352a2ddc02b0b3216ec6b54d5f9abe077230ac6770c29172e03685cb02f508ce0d782329b4706bc123462f8c2e18ba2ecc5d900d9333e0368ccf0781368603683c5199f333c2d3426780b2099a6cfcd11066508ce02c8233043d36762ca85a09b3702e406e4d9984c60c9210ac0510429365e183832e9b2b1a94306c69f0c19364e0ca845c9a231a4430e45838b06190a133c1b504ce0882305cd110c151a4634986908b5f16bc0364d9185560afa68bcd170c15363e69382bc9b1b0f342854d8b89862baa6c4c531084a15a26c3c2ab057936160ac83289b070ab418882ee9ab302946ac46a18d461a846974d818c161a8c346854a9aff028c0344d7b855635ea2d4c21700da16a42f245dd8d1617726bec5cf0b2b1a2c2ca4d7b857a342c1774d798d46182a6bbc04d0456018a6bac087065135ce15e8d719a4e152a6b7c5e51aca0a02694cd290a95167e34e859e9a7734ec140458f8b1e1a842b44d6d995a196a343c51b0d0e196a0d5c051005e06ac6b682170bb61a742f24d5f9abe17726adc191069517662d3869b0b3901a602a80688b0b18bc2c1c06d0b0a16c22bdc5d90bc215ec2c185910c5a356a2d5c5ab00d9356e6ad80428c531a2c3144d6d8356076a526c211149935ae01f800301b935a602f827f1acf167c6b2c69d0be1358e02d83a5011535766ae806c8b6f1a2c2db4d618b6e357e34585aa9abb16b467380dc8beb160c2fa4d5b800e0d626acc055025e01a22d9c69b0b6515fe016857e9a7300fc0368d390b21355e677827e9aab050c06e4d538d3617622e2c69d0b89189634d86249aa301b42e285a98d3a16a26a7c263066e0c922e5cd390b9515fe05c806d0b5215fc2e281129a9b02ec07645b98b7219dc2ef4d4b81ba00fc6a4c5b30d361642343c6a30d0d350602c8d409a8f160c2f04d458d4a19be34f866e9a87178403685830b5d3506134821c9a7f06ac0ec4d3d84fe34ee03685ef1a731a6c2d34d2583fa0d2a340c07300ea0ca22c4c5890d0132c62938d250acd18262938cb08647149c2a5432186460214190458d8b1a1822685cd0b0c1534de0db81b90a4534d668a8d259a4a1a82699c0e705cd34c629485489a5f149c2b44d059a0a182a696c2ab1a571534694c2bf1a4f1a3c2fcc69f0bf1161e34885870c3a0cba692c58f0d1a1532691c53506aa0f9a687c1611a1e0c92690c53f0b81347e2b68d1d894e154a681c56d1a05346e293854c9a3306cc0104d178b1e186268ac5330ad1344e0ba83309a23163c30c83308c071a8c3014d0f811210da2fdc5fb0662161c30e4d0d8d42342e35185f69a130aa415f4c8389860d546414d0781b60b522e0c5710aa9162e2c585c09a0b1a8c3464d0389421542680c3d308b933fe2c3860705a9191635186448b931724151c6930bf50a3e151828f01150866134821899fb099c10d4cfb8ade154267cc56509da1a84351867a99ef14cc18582d2846f06bc11b8218858f0b1c05f80d499eb0bd41654cf3820a02ec06a4cf18ade1562677c5d90d3617ba676c2f70ac133ae03b808703352c6e1b38b1a86c300e41b0854106bd33a601980ab02160122673c6770b71339601c83ad09170d84242c4850916148a671c07d010600820d9c1b10366148a670c54107f2337e01c83ad06c1337601c83ad06bd336e1db808a99b315c42ac4cd78a76155a0d1c07100fe067a0cec1a300e6067266ac45119a70ea41ea4cd1867a02c41524ccf8d3618f2666c4530ac1332e227856099930fec1fc8541198f0e9c662c03906c1330e1d383d4998300cc0578048997f0e9c1af4cbd85fe158265dc2f90ac132e6135821c996f152c2378cb58d1e197634f865c996712ec2b04cb18a96159c657c68d195b1a8c3504cab8a5610242a64ca98ade1552653c52d0a99329628982bc99470ab418282ec994306d413381ec993f327c200840514b1327e52b840b14c932765378a7907fe298a1b7c35506dd) (q (ReplayFast.packedGroup 6 0x144428b8d729dd317f434a82c10a26152a773c4511dcb383420c4ee3895a35142b24ee18a8a0fda76fce4b057d3b762608edb88c6394c2564ed9898239dc231865b0ca612b276bc2ff0976019c1234ed586160cc2769c34304e613ba768c6590cfd3b3e29d8ecd8ae2154a765c46308de393e72786629d93307c5ae8227185d3b1e1158b3e8837108c02d805708353b1627a83d49d8706541a54ec1995a159a75fc4bd0acd3af63478ebb8bf23642756c4b71d593ae62378eb78caa17f275ac68f0a953ace17b805500b20a647544eb18546361a757c3110c112d2e114822516952f6634785f91b0d2cbe597822717b13ab602d8055079a0e3a755c211095d341e29c8d068907120c2914cff85f633fa754c4b9048d3a6e332861099ff07441244b999d362e6216ac52d05a9163667f86a685ab0b542a6858d0d313a9e1ea838e9d4b016c02b841c9ac3008c6b080409d4714b415682bf1d43327416a4e9f80aa015c09b4e5b85ee396a74ec53d0b813a6e5a9811d17593a661858b989d2f144428a83e69d2b039c749c3fb07fa3a461d98cc49d1f039c1fd83fd0766122a0dec1bb037a148a746c0b90bc93a2e07e80e09d13056408c4e878a5e159a742c15301153a0e1c285609d0302c40aa808a9cff0ed41a44e7d975e30a461b815304c60cdc18f4e7b8d421a3273cccb50a950b6601a82d89cef118c2384e219c4212ba73ac4ef1ce7162434a4e719c52329a70cce1906ad0b6601c83f885a30b4428982d89cdf12ac6af4111828602e40884281804e0a02736c263063d0dfe1ce84ab012a01842ce862306fd39ae01180609acf0164134808a8afb15f42c94d618b26167c33545e5805a358210ac24f04fe179410a42818456018c6b382809cd313ac1414e6782ae030407a4e658a7e1552731c2a30c39308e10884c1184534d61888d349cc332b42b24345832a0d1272fc47d1cbb190c32d4e5b85220d2a72cc1d10595395e2b885609bf313042b347bf8ada37da1a2c45d08b20d2c6fc83448f631ec43df8e5588c6388c729c46d0cb219c2728c56d0ac1393e30082bc9c9b058c22c4e4b8a2e11b2724c30705e1391e2ba829f0a0d39162bb84549c8715cc2b04e418846159271fc2a906160b5271ec2f50ac138ee05e81189c73183c1518d909c6f108c20c44b1898212c271ac191068938ce2a280e707f538c62af855d0a0938be2ba829f069538b613483249c5715d42b0429b857e144c2a6428985120a6a714cd11066108be13c822e9c4f0aac1794e25835e086a711c05300a23612710c6910ce1387e14883429c3b1a442a64d8588c612ca316c2691b09002e017862d0c52351c2d5800b03b5386e02a80a501150d661ac8dc30085372e0aa80b31b9538666e180409c2f10cc20b4e1582ae030408c40c5818a0462709ccd919e2067a708c149059e0372707c42b082d383605e814f024e0462705c3f31bd5357e11281a91abd38260b084369c0f019c09b461588d6148a1b2c2cf06ca16e40ec433d867e0cf42b043198c2a0c62702c2af0595380e1cb86349c0311440d046a38d4601026ffc15f01d9140e2ce806089f7140c27d85609bfb11842384dfb811e008c01f4df984c605846e64df7896e158266dc16119b537d622583c09be702ec07a4df180c2167c2e64def876e35a266dc27119b537b66d483c09bd70ecc1af4de985560bb26f3c2bd0bf2186c1974de5889605e227cc4fd09f215826f1c07500e60c926f0c0b9022536c600f81d29b5f06cc0e94dab8b2a010a6b7c3b5198935a613884e4848b02ec0764241848a157c1204d5f849e35bc10b4d4b84e20c9211fc0a5047e04cc0344d438b2a369269fc595007d33be3108330828f051c31a4ce1807e35246aa4c9f85a6327630185f6963715b42ac469b8126009c115869a8d47164c2cf80608d3f03bc174c54505c50b86170851f05d11a760178d3e8aff051c2bf40458056011234dc04d1ad116b602685ac8bb301342ec4689805e1a22349c02f1abd122e01c848a8b0b0e6c2c2468b84a233ba2bdc0310af51a0e67083fa8bc30e5c2f04679993e327233bc13d1b5519ce09e8d4a8cdb0e546d7466b809a36c20d5c257035519a61b68b1a808700ac021403f805600fa020c02b00810446027811083b300bc0ec4063809a018a10bc051042d044e027811286b300c41ac405f809a017a1bec05306f90d5e018835686bb00c41ae435b80620d6a0eec02f03b9037e01680de81c300b407040dd805a03721bdc05306f50dfe029837e80c30134030465f8d2619a2324c6930c91181e34986068cb31a4c32f45e98d3e17a200ac68b00291936345864c8bab1a2c2ea46358d36350a311c69b0c69188631186208c27188c30946018c4618022f6c6230bd9195e32c86568c67196431946658d0619ca330c6830cd518c634186308cab1a0c33046538d4619b2321c6a30cc9185e30b86428ca3195433c45d78caa175a327c6770ca5174e33b864e8ba319dc2e8457d8d3a15f22c0c69d0ba510863288420802b160400a457d8afa005218cc2eb028a096418c4dbb805e36ea6aac0b9005a35526efc53d0aa933f602c8cfc8433016410c423780b208da65fc039197d330e0578cc299ab02cc66a41ed806e07b2110c0590441086e02c821a843b016410e421f80b2087a076c03501d903ce01a80f281eb) (ReplayFast.packedGroup 6 0xc2c743400b889e0d94005842305b2020c0388039006a3cec01483d51d8a08d41b58b7507c208f211ac42305b200e401b8035188e2de45fd8c6107ca11dc251879280530d9401c82350016108c16c8037006a00cc01485bb188e2de45fd8c2d073e1ae40a583e504a202642ae86ad08b218d4101859d047e3c0c5ad82230cd516ee01c800b08460b64040807f006e00d4019836b18522dd45fa8099029603f41f082510b7636cc36082cd186e04340ca831e86cb08d4005842305b200e401b803500662c1c5858b0315f62c3c1cf83df04a2052c5898389047a0f343cd838b15ee18ac03f8071002e114c666813106ca066471e80d486cb1ab401480f7032a1d8413c827d0bb2000c2f2423d810601c41ea878d09d2102c78e879c846b002c361844f0aba157c13984230106020403f8071007200dc01a87ab1e7614041ea845902c604c419e8cd1033208d411d823d01ee38343898b7517ea2f8c60c8b55173600940d38257011e33841b282cd1cf91c4e01b8035073e0dac5bc8bfb16b630745d0814b07ca013404787128f571574211808300e200cc589850107aa3b9c22c46c38016108c16c808300e200e401a8033089e1b0c5858afb161e13ec1ea8389199a18ae086862b16011b0e227842305b2020c0388039006a00cc79d850107aa1ae46238b7507c203f43608389199a043235cc44f08460b6401a803306d62de41f28389199a043479b86c0889f00e458c8c09180e311a031c36b06d23242005c00b0d721b0c1b4836b00c631541b5844f010201c401c80350066005c1c485610f563cec08685011cc20a9417c82f501a9398600b82fb05fe0352031c6b90d860dac1b48c5500161ae43618e610d721b0c1b58c2d00161ae4361836b00c61eae2288c5c80c71ae436187ab0716088c03147ab8d721b0c1b587ab00c63c0c5ad822b17cd3c0e00c82c903a53a560e282c31d1b3adc239406386d62d6c04c836b006a008c03185a10b2a3cdc01f4e61889e127c604c36b180b0da462a46c38d7200e43618c05180f0db46224c058072311a361c039188e002c35c8f0b08a2113c0418081007200d40198f3b021a3c0c1e686cf0d861b0420286d30aaa14ec27286c9098631325c6c5451d29113e01c8b8d06d20dac62e844f18a92e366238c4906da113c62246b98d722c6258fce7b06452c6601c803316162c3c1b38b0c8d73002c35c8039006e00d4019844f08a22c2c5818afb161e2c040868f0d0c56377c369852706461a346568c8d0aca11dc36445818b0217c2588c22b1a752c1625c85608f5701c479a47a58a5a1e8e6b88d088e27095c74646c3991a3c6425446b980662c4224fc3890ac111e669686b886bb2ec41b48bae80171c4c005808300fe127c1b4836b08f21e8c1ae8c8d086e128c5c64479806e11e46038c051d8a302426587a4893f1c4c005808300fe00dc01986c3163e2c1423c849f0f4511e664787ab08f211dc39bc5491cc21a32389c039188e1b0e0058c8f0f56104420286c30f1a034458c87130a8a0c8c39b8f3f8d1e3ca62fc8d08990332041b68c848c5703ec1f186c0801318ac3148ce70b56002406f400b8872323c794803300162c3a796c37b0c6e176a794c40b081a1b4c067841f0dcd32362a08b1886bb0dac6488c9707060d74646449f886e1504788449b8bf20b0a1aec34d0736020c03f8475086e0f6c794835c86fb127c28e849a8017002c7968083010201c401c803700323cec79f8bfb188e31541ea8ec509d231841c183a104be11dc628834d06fa12ac1108c1c9e7f00e4796836b188a3cf61c18e0d08393cee62f8f3986d6312a005c0350016103479bcb7901f22eca005cf2d191e020c0388039006e00d4019810d0da6102c6238b7917f631545d9813d07aa025c2a78c5f09ea14041c1868d18c230b46288cad0742097c23b834d1b66002c6c4835c9e6b04d40344f3389f213ec1054f2d807200cc7968b0b06da311a1f3c5190a260f9a798cef10a9d3cbe29385649e5b0da41b38033161d3cae0d3857a9e53189c1bd4f27860e34ba792c1431d193c8e230846c9e433af42a74647838a11ca1acc65d0c8d004e2fd8d90800b004c00283589e3f0bdc14c834a9e3b129c3cd4f1b8a7e3c026f3c2a91bcd3c6629e8b189e2b3adc2364f139c9e37f2788c08300fe00e401a83fd086d2c6601c803507f92bfe01c803500662c7c57f83e31631323e0198f1116223c4478a4c7f8a5e3c5a5c6c03500720fe4041807107aa323c5c68f1318fd3c5e2618cf89e2b00d401c83f918ba31245bd8f1386d60f8c3b94f11810601fc01c8035086e14f41fe4f0d9e1a00d40198f0f961e03ec57d4f0d80662c0264dc1a105f2066a644c08300e212dc1ea4c0b9816322423b8c9a9e1700e46244f0986163454783c32f1e0b18843554f03807200d40198b75161603e45d74f01806e00d415782e69d8b020c0388ec49dff165c315836906ae001c020400b84a2002a2bdc2510d11076e2bd81da9dfb069c6dbc25f03b536ae1e08dab0c81194605180488c7309b46db44d780ee01d4273437d86fa135c32886389df701c403780208a1b041407745098a12156c2864e178702385a77cce290a9d3bde0968e3a9deb0de42564ef38ae60f3422e4ef18d1e3bbe32e846c9ddb15142914eeb88c611b2774c54507f535ce774865508de))) (q (ReplayFast.packedGroup 6 0x26d2823c1e105cd411623184aca0870124105504181b62de281fc423190140f676082caa0770c2c1974e75898239d468d4f3b897e3cea81cc955038a26ea7a9c65d1ea540de13c8f06a06b14c429989f4a0673c142b35031861633bc7b443c7878e11727cec4231f3940be1e783c701153e2e0678f8aa05b108c2c7502b853a022a814c575051e0d2a813c541160d1276234849ca04b3f7c0104e7b8a4e39ea7d9c5751f6538766c48e1d0d4d376e1548dda9d83073c0104cb58a8a34ca58ecb1d203919ee05084eb04aa34ea327c549196a39da214cec10cf501b6036864f0851404e0e290129d9b129c76650239ada39da810c3bd1b81407e6408d0d1ee5376e0e28dda9dff3bfc80ec463095d406e0e28ecaa03309e46e0cdc109e1405e807832e9a27344c80ace63057d16fe2fc85bea0270aa4789501180ee10da807c5890c3d40362608ff4a01713047b450098a5e2a42803c27909dd4016321867aa0073fcc7398d30893b078c24e500182ea0cca710ce210a95376e6ed82bc8f2714cc3c94fff855214b41694ffd9a9a33221d7c3af086d3a9e02a805b00de01f47534c9780161af2222cc91178e111464b437d86be0df27fdc467097e12ba639c7f5080624e25dec40f0802102c4204a8d80de01e40d08e9e909f213c20484111519213e4218405109d2ee65dc8c7308962ef25dcc44308822ee25ddcbbb18e2111463b4ff984c2086a7fbc4c11e5d3c1e78385669feb39d41914ff3898613b2767c4a51d9d335e2528cd69fe30d5411a4fef877a14bc261842519f1379e13c81c51bcd349e69382c29ae707146b94fed9a12242a7f5c88d1fd3107c4d14fe78802102c5494fe5883e23c27f1c28d04053f861858d889fbf150c7eec4690a453f6e05380688583101455b42a385460b027ecc65f08f53f5e65a85489fab29e47e9c41f11853f462a085229f9f3adc73b4eb99d720b0a7e6c9a71f97107c4484fc786163f1c223843b1f930cc47828d149f8f0c2c6538f790d1a10fc6568d149a8b132c7cf8d451d0d161e2c3854a9f8b12f4139850a9cf339e47754fc39f3e35147df4fc18d4a3efe265852f0ac932961518ca49f7b02940344fbb884a15927dcc355080a153434a866108f53ede2308529196d3db61e68f6c9f6b119c2658f3a9edf12f47b7850a9f670a7c1a14eb79d6e0b0a7d8c54305cd3ebe04281989b1f07146c78ca69a3b15b468e4fad853e1eaa22dc3cd08b53eae1e685049b8b0a846e24fa982e205ac4004d1d8a7e34727d3c5290a953e9625e850a9f47065422c4fa1838a3dca7cfc467099612b27cec1631e893e6e00587329f330e8c69d4f97899625f27aac30b1ea933be67786aa8ef3002c3bc4d8f8552363a7cac2710a153e4e6c882bf0552270a7c8c17102d6216a79ac2f71e693e3e0b88bc49f1b153c34785f91b220afc15489c69e933d242a64d279a4e153a32cc6591ced395672a88ba9f133e247c5ca990822216a7c4c40b081e21127c3c087064d3e160b887d89f0705ac7bc4e1d8a4e387272bc2f71cad3e0605e80d49eff383422c4abb8816101455d4f7d860a39c23c4c00b0f111d76005875c9ef705c47bcc30b1ce13dde1348f7582b20c927b9c2a905813dc62b785609edf09cc1994d9f9b3e15327b6c57308a93dae329867a9ed314cc18585669e970f342b98f4a9ecf11541dc84ec9ecb342c6f44f63860e0c8c6828de89ec3364469383229ebf3d44778cef10d4d3d7668685669eb7130c6584f59861625827abc0b307a93d562fd8d089ea719f42764f518a5e130c2b24e7d838239f27a7c2a305853d3626084cb15592b6e26084cb15b536ce2608db29e970a542854f4989361a3a7a3ce6306653d162b9845a87630f241d887aa9e8737cc0864f41810a068273dce7b0a993cee1aa847a896b119c26584b49e6f0c1c5244f358522092a78fc5b915613c762608cb09e1b180415f4f0b9e7e329a781c6011a113bfe33286a90acd3bc634883229d8b130c7434eaf829e022a73ec273049539a634783229af70c1c6bd4e6180161c2a72fc527196d39560b688368b9317241614e5382ea1f326eec07500e6088400f811885270a4c1254db790da0d5442a4db3899626ca6d5c4c31d5d35de04d8daa9a6b14cc69a40458136011211ac52f04692d2e04d8efe965f2d2c5974d3f814239a267ec0971bb9161604d85848d1702643454ce1804e35da2f0c09f0bc133462ba8f1e8a1b0544286463982ba18e2640c30b1a2919ae047866a846f09a411b4c538ade377a60ccb9b0e9d302623b80049737013c0288e26846307141184b218e3239543914b1d88c6394a270c4f11ce6153a0edc26b09c1001600281da9557314c63284ab183d19a62a2854306c516e626184c11555018e0318b1d0cd22c82031c063190103862dc80e09677069c12e81d89633056c71d4b078a462bde23480208e6f149c39b47ab8aea142a244c4891add06d60da8cfc8f370bfc26fc573160906b60d681ec89bb137404484de8f27130c2b386a70c0e197c169851708f91e362308dfd0986397a3b0c19b19da0662389c52908c23bc42a546c388ee36da35cc083010212dc27045d58b4217540e546ad809a014c59d462b84f20cca099c1330ac117660b2827e8b7734fc2e7444f8b060f0a1b2c1a703b108f61088ca2846b130c23d40298986) (q (ReplayFast.packedGroup 6 0x1020bed0fb068a05f4787cf0f01fe03e45bc417da09a058c04890fb02460d14195843902fa17342cf911321fe445288bc01f01a944562bb8e3d021a1f3c3e687d51d1b0aac746504d82c615dc826405f8046017a889c163222315dc22e82f9093d443e05c80de9def41cc06a43458aee058c22e83830aee11640af80bb006a383c752841d01de3bdc1a2510d8706105a2ddc5bb02f5442e0118040a2130de420b42ef855a0bba883c15b023144160af80f2a2070b741a042158352089410a4d3d80a2093c1128d3c9c9f393c3234283849e0a0a880d0f908b943fe0138060a1fb041c5b750fb82c615dc879845d019e116458c90f98706107287bc34d07360dea87acbf5059e30da879ccc108b91f5e46e87d702ea22f26f2c56f08b92eee04f8de497732ee45dd41578182055a1d6c3ad069137d61b38df485af00b401782d6a1e319441014dd989723762078c0bb01e143be0c582f91c5d43b629e85569c3b100470e4e71881e39c2875c52909961592874c51f07f53b462768ed108d93d1e7a38df89da7130c6fe8d6d0cba0c0c33e8ed29e8f0c0c7a350e7841e37a2872c30303aa0b8a871c6610d51438617a8e04862f053418b90c89acb0a7c2ba8d64a1bf18046c350dd894e33626b6cec51ada37f27eccfd90d4d433e0c58340a19302841cb8d3ca18b118c32a8665218a11ba7c7cd7905dd32762998c9c9b9711dc625458d8a66163468a4b7b9b960e9c1fb4aff867a06623cec14f02311d1e094814f0232005c70d45a78056169a394c39b069a0d5a383c443028233f219dc33b066a158236ed0df0c351b565fd82cf18751b4e111805e8d6738e417744798a6216346c441a38ef2020c03f8437002e10648678c8f0dba2bfc23c872908021acc06a86d52192068c7c787068d6700d45c780cf024e1d1c359447995fe323c20c8779006a11e438686e716f6033c0938b8f0da61d1e07c8bc48e1b107c3bc447995fe14c4200841900fe005c23c80cf023111e601a8b8f002e03540938bc501f211e236ecc8f0ef21c343ce841f0dba1d1c86e8f20a19f433c3bc50dd8ef2103c20080cf0d81435e6408d0d9a1a3642865cf0521252dee3bc8403019e1b4a0ebc1d708f91d0e3bc8b7b21961d0c200840b0ee51d0e5bd90d70a4a1534347860d0016437408787431f35435e86b8b7b006e00d417083031cf5437e30690d8a19301fc01a8033002e432408c50dd8106432c03f84370831436e0058772a1b30aac17750d78ef2432c867c00b219d435621e84eca1a7043c6c150d1884a1b025bdd0cb0ef2002c5bd8c8f219f10943b94b7ba1961e743bc808300fe00e401a8437219e31245bd83e318b9433e212879ca19b109439a50cba19614f43c450cb8a82002c3c0800b0e261dfa864c18b0219431e2ba8df68e87360c3a14e7389de39cc2a550c5a03a07041078242a18712e42ba82990a0d3c062a18f009e8f09cc1a14e19837a08823c6c52f0f192d2e1ca8b4a9a7f095469f4d5d85ea38ba670c09319c1143605d850c8d3b00b46ae43458aee0d12109c2130d3915fe027857e801300b4004467781f22d2c1b48ce70cee00440018e189e4b013c79242979e8e3642143c297050e022a72cc2fb1cb143061aa8c46a17f0bec65950bd85f61582814c28f2052157c28550bb85fe32ca714ce290a9542e61328e80a02b405484950b7810a021c27150b5860e3c1a859c0e91d2542c62ae850ea15f03a41734eeda1163bb2071c0e305cd42b615583070bf51df65a7841c8d8b0c1c4b346bf8d8a102c20786be8d8b1b14208877ca157124c29150a9884611627a0c30710193b1e0b083249c5b38b40a98159026d3aae0678a8c98e701d47a04c1389ae142a607c4cb08ce3aaa116c21104593036215841897bb31cc4a14bd3841e043c1784bcf87720dba5e6c225065d2d066068ec717992cbe5978c0f168208ac5e74b4f80b600825a2c55d0a0d2cce5998c13169e08a45ee4b33966608941158b4496672ccc1138bd292030c2c1838900a14f0c1c17750a5875210da82bc11708310df682b837ca147084417650a197ce2d6c1158c2c82af055c077509f835e087a84ec157018203b284dc2690441426615988fea12f0b9c171815d01dd17ee2fd82bc9e233c4416c43af875e107284ac27109cd38fe2998e3ea1270c1c198469f8d3e0b821aec35d160132767b98c9d1c7d045608a84188ce72de45878c2d17f619cc5d95091842241aa843c5432116148a83bd077210d423e18389bc977b29042128a36909f2ef442742b392e608444dc42b185620acc010508b856a422a831c0370102418a846c15f0219422e15b8020a113139c284508794420c444ed5085860e15a46ca82f09f2f3e5c4bf508394a6132c52750818192008283fc067071d41f6183830b137d41ee61d8c2d065a2eca83cc30705d941de1858307139541d630386a6a0e702fc29150358a4e40d2838c077010e0682837c2b705c541b60aa8436a0d7361c1838f64a0d30aac15489c0a0cf2f641915065860e3b12831c03500fe0c9417050619de23cba82fc4c119f141761dc816308b93ae60e28eb8a0b71a9482cc65d1dd5415e2a084989d1b3a3415e4dff87fa37fc1fb505594ae273406d8832a0a7275c41d80db14d5414600586f4a09f15bc732504d87121172825c07500e60c9a824c951038a) (ReplayFast.packedGroup 6 0x131c6998961190201b40a08ed485a31df48ef856f13722634293857712fe26dc39184050a92400c34a868d136218c42c48cad0c0613c4276827704fa131c16891eb059a2fec349830d084e39ea8f5d1df0ade26e429384050a921a64310857712fe3d6419881631ad7443422b42d1880a149c38f872303aa07a44b08f5919020b4c16884270a2e0f942d58cb706ea16546b551e98efa26dc8ef856f137215dc4bf83230d3218848f484eb1b2e25c28f4c56f137215dc4bf91dd0c11479e0f482e0a3cb1a64310909312e1478e4db91e1898614bc21451dfa21a11528eec30712e1476e29d8554982b0eac60a5041881241026cfc2731b3d1df63be8f6c9e5f3444849445b8ae6116a3bec3cd0ae612dc22e877d13720c8c4dc816308461a3434c8cad0c423cbc25e850b04e60cf4199897ea3b3118423d477d896e15cc3908725079a1174253912682330ad408c877ca3af07147894af3a3ae2bcc2658af4a3af13042618af0a29b453458444f7875613da8eac54107f91a7e0ae82dd048903b634f80eca3a7119c265847ca3a3050409f8e7aa39f10d408a51cd88c23d4487182349ea713047a98eeaa39715dc71e4429885213b2768c4c31da1449e893850e8b5301442d451c98856303470786839c2a1a0a7fec4551ffa11628e3cec5238b118477786a49bff0ff405d8dfea387348448f51c19d6e37f28dfcba916de03e458151bd84da07b28dcc2f5237146ee06d8b72a3730b2c28f8554a36f0c4448e518b8606462a899c4610d4a1a9c32e865f226544c632f823488df071432e85f9226211ba8d7c3071a3639ec34c843f235d46d62239014a367103c68d51b1860e149c36e85691cf61aac22391af8c42424a36ec423087e106408786dc9d633ac433851ad933225fc4b891ab860e3622147c28f0aea0d1a33bc3950ced453e2b6914e95ff02c457f447f8a6a3a5c23f51a980720ac28d3c05d044e2d027d7c0751f5d46962528552a347130480e512f873e110c1ef8357225e104a8d0ca2502ea28528cfc1e1196946761088ffaa2ef45dc170519b895e3a6c1765025855e40928ccc56d1bbd465e17b8b048b7f04042df8d08a32b06745d94d338a8207a46998521210d273e83e89cea32710bc08a519182b610728c7c4b71c8544ae182816b225546362ba84b90532143a8c5c20f05d93be60b58ef8a02f0a5425c8bd5879a143a5a8d01709dd2d1e17d81d11c092cd65ea8b51166a08945a351898ab6157c1a1518799d610da240c355090138d62bb82f91c69461617c81189da311847684f0f816a334a580cf0f16010bae08782eb083a0de46a2507f897e13b269dc09d1a753c4618882ad01b6102416a4e8584224462701c4bb20fd1d0e3a18f10829b0e5c0a68634982b09c47424bdf85f238aa407c80f06160c44410434785f20d1a5eacbd5182a08a45ef4bd58456089c5ea4d49813e380a06ec0dd1a9235aa008c641078100361b4804280130e5409e80fb06ce0f8c004800d0021002607d8367027a0f8c00450298aea40a20bdc13f065a05ea8bed17d01bd076616781d8a307124424b8522a157123c8554da1828236826fac3951be9460604b80ff008100260048356a2ff0b3c07081dc89ef13dc1ea517d9a9236928bdc3e506b545e60ae80f4a2ef07d41a051758186148a6d0c3971b4145ce09f82530c6945c602882590b5545be0af80ee801f003c0ec40438136010a8b6c2250355121e71c90d8878702841cc84eb0785120e2438482a2d7033c71d51398542143c057820c9e6f12e414a913893ab3cdc54049119222274c1888a1a92230c2c18389c292072754185830713892406480890306222442580cbb3160203f45b6516993a20c4450c5167860215828b2c0eb1dd1458e0a880ee8d3b014434e4d61811e35827a0d1550491179604d836d078a36a402040118bca00240088356830b061422c480f9e82203a8b0c30706162702819c52f2065423e185908ea2bf261c6c88a24a01314c4804515d82ea40528adc1e90415456600e81d322aa4562682cca71a0a328a67fc05500b233fa8aac01d22a9456617f8ea8a2af028410a50fba1f632028aac29503a5454e2ae8a8ca2a3015402c855b0aba092234ec2590d39453e14a85069d53015402c8ea8a29b2eb407c8b72a02b0aac80a514b8a7e155a8a4c5751c79451e03d80790649451608e81789c3f0bdc70f514399be331c1c7514183d20a5425182049ca312e47284f0d9dd639e433185131e19441e20e9107082d44fe7eb8eeaa27b0e3c1bc8edca2770e042168416a2730bec0e88242a0670c1c81990928dbb0c1c36e9092a26f3674335513581560122899cdfd08fa07040ea82029ae314b46b88f72a263145c15e512f8c4a192a6e1cdc30e511a1e343846ca25b0e541e0512b8a5a38a2894c80b038a21aa893d0b90a094496155821105e5408e8118df89c43119c25f8e20a18b09cc8625123a0e60082890c41d1632105a85cc3b72171154e29f855295fb00ac016803115f9447e2af8136a23b151407383fca237149c73c511986220ab417645db8bb6167c6704a1d817a10620eec25d03b9275650e831113a930261d08c08a22b09ac1105113874e0d2287fc1e90409146628c83eaa1f73c1476a45d78f7a1c040e2872c8bab009c11585d519c116962eb85a4a09b0bd41a54345804a)))) (q (q (ReplayFast.packedGroup 6 0xfea709c41f11593846520841f1169380618282ee9bbb107c44091af110537660a4917e851315742af82889b3f30e461384eb1881354e20f888a9aa322c47e188ae9a7f15746ef4cf782d64052144c2890a0d33967978d1a992714cc641c3111cf61534211868f083218348694c5182c64052341c2ff021e0c446c186130d5634542118683082d305618585330aba157c2fb85f9195a180c30d8c810ace38fc1978423097a035c13984170a0e43a467283f8978b129466f48df91be44748908bc18d12337a5d2c1f704ce09025c7cddd0481237e75289b90e86268a0b3c16714ea237c0b5885e90c3218441e81710fb51a0e3418418971734347934b1b838235ea588c96b1e4e25e24dccc0d08563dfa4dbc30721b126c606191788f3b2c643ce845693570c4468a49a3818e0082317c13b0c5d26660598c14931b14bc8e9415b82ea056a4bfc4a7229d076612e81d892e30e7c8bd4009813e00224b0c5311f7523f60aa8e0089ef02d427b488d8aee3e8a403c575232d1df62538b1a8e4b023c885429985323762391c0331a3119ee1cc867a8e4314ac7dc428181260a02022c0ff00891a2615a8fde876312dc1d8466d99ba32fc1c7462f812245122f9c143221d060e0c18340801f16dc2ee800f1c21017e113805e8b5f00b40a485ae878717cc1e18b5a8be7069c3618d530b22009c0068b0f18be176c1008c2c87871c840d386c30bc618bc23b87230bba17cc30b825f07420d346d6866d161e30b40508d3f078633a4344816917651c8e026805316b61c861c38c508cdb11dc77e85e30c5e19b4587820118bd1c7e0498b1084d709ac71246578ade1152270c0c915ed11962b891b8889b384c7a1416782ce05b40ba88be82cf3e1441d415ba12634448d940d98efa059c06c815b1372268c4bf8175081e47942a742d1877213c213ec3211875036606c856d136e263413e8cd7136109f60b389a3077a056c4bf84c30a5e47742144173864230fa08cc4b9197903660b9827d136e37dc06c8131025a10741c181671346056c4bf80cf100e05d408c8bc081b337dc0b389a302b625fc067880702ea046421e8d03026226c45e2852f01b109f60b98167134642ec47e815b12fe033c4038175131a0ef480c4277860a109a0b9c1671fd504660b989990a7a059c4d18721131a103440380cf018e46644db83bd0aae09dc7198e8f086a046213bc15b12fe3d648f184a5136105ce0b382771345056e0b389a302b626640b9827788061df20b9c15b1332059c4d1842502e626e473d82d109c226dc0b989b902ce268c0ad8999084a1cdc26189b10a6203643908725083e223482b8af7210d05ce232880702e634844b0417382b6266429881671346109406c82cd01b610647338b8e82b7056c13b898c82b7056c74e89b919ee2234390872502e6346c347860d12e2415c20c810f1b0625848459026831b0be414e818d0695056e4d88e9d137233dc44684e1136e1c8439281731eb60c0c70b811502b609f41a0415b9d3a056c4dc43e9835e445213bc1671346102c74e89b882e7108c29380d882b7059c4d1841f111a05cc211815a82e7059c4d1841f111a149c06c815b824e106206cc27708ca03644db84e102ce268c40383db12fe05d44bf8167134625c486591ac81b3263413b8167134611944038403077a03644dc8cab0d1e1a5434686970cba18c43228657089a26ac1bb846d01f214541f440d9931a059c4d183bd09d2201c20183db0e3e1c8c641843700e604e40aa815f02b642dc6698bc117162e94649817302da036408984c709923542641c98d02ce268c1de880708060edc1d983a9190626c42528c909a6705548c34d3185fe394267bc1671fd109de13b877d88ca201a349c17121f511960b389a3083e033c446427784ee1194270c57502ce268c20f8df705f22232232c46504ee059c4d1897f02ea138434989b889c305d42078d9f09c11a4e68e89611eb23f22270c175081e346c39b8697097a195c28483b90899119613b84a308ca129c4dc4465931a059c4d1840b136234c4347865d1e4626aa13bc9b704ee26c44cc89b702ce268c4c683bd0e421c9420f888d019e201c2068465094a26e473d8d1b06061a5434b85890cae13c4226827302c605d41a0897e85a30b444b84465819e150464890811e1e33040d98d37040d09de0b389a318fe0ef44c6416782ce09dc65489b882cf09dc4dc853d1332263413b89b902ce108c3be89b70a7626c41aa91cd1355109e1568d06861b14c41838d971e0a15a2168c31112c109de19186950b121df44db81670846418458f827709e2130c4d884c9098e1c8c215898d13320efc2028971062a0c444b0869303d22fea13ec28b205509de3be89b70986132426384eb136247744bf82730606059c3be89b70e46366c47e827b12e20c5418889610d2607a41a0845117f1059e8ef856f1372149c2bb897f0efa26dc39191e9131a26ac16884110646400c270868f0d2a1a3434c827704fa19742c486030c4213b42638167061a392c67b86891e56119465b430d8ade26e419186990c42059c4d8896103d226342b789b908221c8c3498bfa82cf15dc4bf8167061a0cc2168d1e913560b444cc88070efa477c2b789b90aee25fc4db84390e3e1c8c390872506461a5434686990b1232b43108ff309e213b44d8827704fa) (q (ReplayFast.packedGroup 6 0xa6e0e88202819b15cc59340818eba03343c4800b007200dc01a808105c20c0c39d829b223a1dcc29581631c510a6e3ae80cd01021cec0b1878900fe01c464b8199006a00dc1708303001600e40698e61053610243b9854507f91cee01a8033021a00d40198b01192d020600587830e66020403f831f00161dcc3ae830b0e752ca639d8039006e43d416783e317f51cee01a873b16e60f8c61d478380161ccc06687890eba0c2c16c877988462c7a066d063019a129c7cd80cd0eba00cc299800b0f0e1dfc3bc8f690d5216242778273094a44cc3c0477989821e0a39dc039006e00d4596473988c20d542368e5d0469113639c8eeb0e7503363ae808100fe01c401b803500660c9c67890ed0ef2323c86680cd21a206840ba91bf229a0b3c5b640cda1da2ca403f8071006603342264b2da1ea2dfa594ccf121da068a593c4b921792aae4f58b808e6b14ac2968734913331f463784ab18411bf656982111471146e02b8eae8127024c5ac80a11691024e04980951855125e5e4844b19291256083804886c307e444c83611d2233146b78089010e0ca46318c3f0ac63192248c22516590d861b081f503f207c40198497092a031c69b8021169e016402a8241166a2aac37e4361809201bc03b8361198a12440f1851a91332c9c02481e911320d8a593c03300de01dc662835f09223bb2588c04d00a62c9a1adc3a106b527ae4f583e507c2319a4f5cc6907c631da46fcb6d11bb2dcc1968b7091570e6427583c48d3b052434e445588ba055422a48a58a961a3c3378e73044a12ba375c5291c411ba6208840510ad1b9e43a8a55151633dc4dd43d387a6142a0ecc0fd22f903860a482cf01c207620a3c04f028d189e1f085f28bcf023c60445c793be27e41aa89ea8b5301cc04383d48afb329c6578f6889e313c45e184410889146e019912289e3110c22244c985ba46f2263c4a918bd100e05a83d487b30f6c4278aa1080621321e1cc6117ce315462383c317f50dd687b86270e51085e2b983cd0a1e0e3c053803e838f33bc76241c3909e216454b840d157d044e1ef83e116fd01ae28f8521093100fe034838e802b0bfc474803f05f6224445a82ab0dca1ba417b88c3051223642ae855f0446131c14a83cd0a1e142c46884a3097a23b429a846106aa4764333865d0bf2183428d82bd07ae0f640e181c7002a0dd42e385e71dd643646f4811300d6085a263c2ff11d21b9445a82f711860bec448828911b2088c47984f1038614c46c883070bee17e46568d790c36159c2b48df91bd2424c6cb84c9098e05042d444f185fe0bdc46182fb112222d414488d91b0e17dc6568531060e35ec2b48447821e38da01fc2ff0512236417b88c3116a238c01f86ab235500fe17f803f05ee230c310833106eb0c1c45a403f85fe238c01f837505fe0bec44888b51b220bec17f889111d222d417b88c311e6111c0e085fd0bee16246bc844909e209cc19690d91bd2043c107841d070e0902223c2ab1d9623c21bac2ff11d2238c37386eb051223642ae855f09460a54283850f097a136426d83d10a621094478808b08c63b8c1bc9191082d00fe17f88ed05f60bfc44888b51b22234417f88e3089210fc22385f70c8a17f417b88c302ee05d437286e905f6224414488d906aa348c1eb83d911d218c432a8dfd06ea070c0e3857d007d0bc610782f08c170c143058e0091333a447194895860e1aca2d4c09d0b51220e2ae845508ba108c44148939eaa34240b185f708b232b481f488382c643ea440c43122c91b7602a82408daf0c941318f948d670cc468883228d43006c06a46919b920c1c18888948d07058c854429b8662186c30e85f90d220a6a144c55d13720bdc17f8d3f05f60a242a286b30d061a8436b841f23623f1c44946d79bba102c20f88848d431a0c17b82fb05fe34fc14485450d662294350841f11291a864418c928d070bdc17d82ff1a7e0a242a286b30a82157436e86d71432274464986830d411b7617b82fb05fe34fc14485450d6615044d08713133d1b5e83486d71156237444c8dab11c2305415f46d7a0d2458436b8a3b0e2628e236bcd91202a17dc08f8f8e8d6741dc36b89a7148229e44ff906921ae108c20c810f0d651b5e7e58fd3083e2c4436e88b48513389420c8d3f05ee0bfc17d82891faa1b5c46f8880962322d444890d71145237e20f88b5236a2242440c423134e290447190d713fe220467b88629103157446f46d7883a0bec17f8d3f0832108c70883070aba0e1c36b841f11220aac86b8d131146237c3ee46d7934e238c80a811f02462ca2144c6d705120bdc17f8881114b107c45248818dae0a2417b82ff1102220e205841f116d220636b828905ee0bfc17d8f21083e220a36bc2890a4e0bdc17d8a1912f234b417b82fb05120bfc712855d0d43286420c84230d42296446f841110691a864bc82ab13a20afc18886a10bed0a26712841908460bdc17d82890dae3bc458846d785120bfc17d86d7083e221420591ae8daf107c44042899c4a106421a8433084610741bc82ff1d4a38fc20f91b10dae354445888a708161cdc25e84c11166128c1444e3f9c4a10642118b8b1c4a10642118e3f22c22c7a71fce250832108c17f841d06f228f47e18a3b144a149c2ae88df104e104439b8f49098207048a08a3e9c4b0bfc58c82ff1c2a) (ReplayFast.packedGroup 6 0x15f467282d50d1e1a641d1860d0c4244648538d97049e15fa6e4c4231ed9336e69a8cdb19c9371e7bc8e7b19b7058c66d4bd985fe381a4efc0f313c226f44e68bd913be056c067881097b326f44e68573019e034c4ab879b17b237167fe84231715336e211845a81e7336c4f48a2f01e6234420f8aa11b5615dc6a889b9109a2a5c6b7c0db055a0c446b78d069b5727a453182ef0bee0ab46bd816b109a0afc068899081e7336c55489e901a603cc4c88a2f05de17dc6c381c103462ca2177c311195a35e41778d1488f3036c23c4d6f8c0a35bc2c642ef88460bba079c0cf19b627a45178a631af60c84188884d187e05d42548aa1232636ac07991bb152d36ae2a08cdb01a62644554878b01921b5474a82b9036219644984d7ba1f6111c3054d518aee22340ca8b192201336e66d8dab1af635446d5c9bd0f4a259a6c7cf61131115fe04e857e9aa33d844ab4cdb99b635446bdc31106462c7c3478d6f88461834177c2ef1a6f043c20c4cdb81a635444f08d3701a220446bd8cdb081e35bc4ef4d7b93ce346c3478c8f239619bc25d890513ca359e10891a29a6f225c69289cd01a220440b58d369aa328b40698d511ace0344411840f081228945118d6f8aee26e26b3cd250c12358e2608a2a9aa326f42968a27145a346c644868f0cde35446928577217e244c515864f1cea08948d143478aee06441a34d5b8aee3b0a041c4c10105354678e8a2a9a7f06448884d3793d21acc4e64d25a11e273484783111429087e0de821e9a470bd46fb4d1985ea463a688c3011bed33be20f8842995710245114bd992ae24144de8cab038a2f6266dc9e908122772329c65b0ca64072655c9e9102232ac4ee4ccd9b22255a657c8d10fa6103c4634ca3943a035264bc41f153d325620f8aa0992722dc20f8a58991f225c646c41f13bd3226453841f144931de1088d8498df01d41378049040d31a60a880f2984301dc0438198982b0aac80d4c0993221ff42048984979b2aa44228409151d2f260e28e8c9787084425f8ffb1ed6401a5c4c9bd1226363c4b34659837a0372307c6590c1d2dee69b820296532ca44c840dd85fe03725b8c4a916db08241028b4f815a0122594c1c512611e0614e87808a37107c4684005800a146a593c0051a31268e00289a289c300142704999800a2662583c005224d2bde0028dc492ff001457b47b7800a409a3d7c00520490a3e002828e8f1300146b14787800a421a3c0c0051b8d0a1e00282868eff00145bd4773800a40a23a1c00521711cd60028b4e8e67001484042b1800a0ac2386c005205d1c2e002908a8deb001476046d5800a2c1a367c0051d011b260028d668d8f001470d46c1800a336a35cc0051b9d1abe0028dcc811700140454021800a00822f3c66f0ccd119686f8662802705ac009444d9d9e2a8a19fc21123350ce619782d9841e09cc76b42cb83823cd214dc2f90f7d070e25d8e5683470a4439d40dd8976019c12440838b1243142774081897225fa03fc67d200d01c6002903c807318ac8079006806f0f640e14035829e049c0cc40338132037200bc0bb01dd002e8ba80ee800b0204002800b002e1192005c005002e020401b803304063b3c148800b1cc241443bf8781003307148e04017802e001478c90da802f020400b80050ae201c4041807f006a00640198b0101a6066c71e8cd90aaa14ec2928f1b05ea07041c484b70cae1ae40fe842306860c0c01c81a304bf163c32d41a3889a11cc06d87af0f6d00e604080050ae20ce43bf4019810200142b885550a76005c17a80830382437401c401787b6020c040801703462db400c410188ce3cea01cc081000a15c412f4019810200142b88cf1003200e40fe834b05ee074a01cc081000a15c417a8d24800b002c002808100721e2414886f501a61c2c6b9877e8073020c01c86af0e1a040421582d8807300d40198b010202020c14d808105ea001414f807f00e200e401a8033067e066c1fe851f0a82472c1c482cb0952018c3bf81c106731e1c76987808537005c04180d48203020c080801701a904060808081006e00d4170800521c2070419c83371e02020c17a829f00662c0412fc6cf0d8e3b4c364412384be179a080c78901060a6c39a800b0a9a1a5c2c58733010602040388005052201a408086af0d82020401a8b7916b62ca419b812317650406002803500662c04040803702c60cdc36a81008107034404140058e8600140408b83164d1d0e002801701aa0014041cb71164d0016002808301020bd42bb834b0d7b0e24666408381020bd40028081010601c41ea8c891c55024e0e0873a800b1e243a180810aee00dc0198017000a11740ca819101aa38f4105809305370a6c20884050d810a6e35e84090ee5024e64684b7095100163a18b89038202042bb8039006e00cc00b800b17862dc406a904d053635643bf8c2d188e2c3c62a8bfb01263edc128839500092f0e5c18080971300dc01982028e871d0c00581a300fe01c401a803301a603440cd8b010d792e0e2bb82f91ab52e062128c5c96ff12dc8a447b584222c7214dc081006e00cc148829a8f5f00e401a87af0f6a0d5425f8b8896e3020401a8033032a04325b6c19101a92cd60118d76965b0c145e68ca2964f1d0c0d149eb8a5212fc739478393d62e0a3aec2730e770bfc03384bb0495))) (q (q (ReplayFast.packedGroup 6 0x38c25d8cff05623962071c2150946056c071829f1aba33a48ad40e382b6085407182af0a8607a417182e702ba128c1928d991af5116e1e684b71d5a2c1a0adc0d102b50bd620f869082b708540ad82f51aba3ecc0a98fb3053e128c6d5415b8dd208542a388a102b627242b984a317123ab44ef84bd09b22bdc39b842308b6053c20c49c98a4e1044202885510261fa44128d811d0922862b989b88e3f013438f46e981a61ba410a85270946213c2a4868f0c1a0c840ce8c79178e203c348816d02d6047c50c8d8313a11ba62a080cb1bfe3a94747421581a2287c72682150a8e33d407986e91c52034c293854b0d1e18344508a5113b220744e483071df12946293913f0a4e320c5284cf5842a149c2a5868f0c1a3a8467a841f01a6228267ac94115be27f47428a3e842b034410a40e38a8607a415782e3228e038a10ac215143f0abc2a181e905c60b9c0ae801701763a943db491b8092080a10ac0d119ea151c0798e751c9a149c2a486990c42085474085270a921a643108c83143e372448d4e75880a104441288130fd2214442a82ad0622084426084632335393617a827b9d4a032c72642159a361a3c33785271e3a130473a89111202407413d864f04f2084410a4cf59d4233d2740c9c71d02242a750c0d323913a3e8d487b699eb03440698ea51d1e3a841588cf5039f073c4534ea19d46153c347865d1d420ac47e84ea392223c744734ea188be11b2747c5410d7e032c6ff897f2352148a740c9d71c0309e46cb4dc984f240ea213c311084d21e6260867d0d4a3d1c277451981b6146468343059b9238041828f7d023e21e421387ca9cf713044b04e7390b6107c3ea4e71915a107c51c4e63824e115a730c867201620da72ec4c10af9394606c900b12f9228645088ef10fa230411e88b29c9b0ac40384d938aee364a71fc889083e267a6adc2f70522356a71ecb7301fa2c222a6ce3d0c021a642a6852d0a52280271ecd871ee6270a658ccb11351245651989151f4226fa64ec5291c7909b64a28a431d0a2b920d6c29f041a082c0d6826f04da327219fc2ad067d38f6295852d13dd38de2158ffc9c67151c0ad4e2995d628144a48a471b9229fa218c4311ff9389632882069c43194410649238c1a248c53e8e851435386e20f8a709bbb226c20f89f691cf2b4c20f88e69b8f0c2c2be8dc71cf5373e25e8b889b9b0c844888c3a9b9308446824dc789a2329c34c86210afa0e8c7bc903b1b8b050469d4dab865235ee03a81e7208534de05d916e9a6b15dc65d4cb1899632c2691c3031c692e0e1488b829a3329647cf4ccd92d60c1c4bc485d8a8a42ca3ebc7d702d605c442e4999a18646344cc8d6487930f441e4808a833f01dc043819e842f2e2425b8ccd042d336e2b99016999b12f477a4caf883e2222655cac3126a28cc8928994993b15d48c48506953b3f9c54e4c9580e64042646c55f21612d162af8b4498130a241244bd588d2268a583cf6d160e3bca5c5ce4d06612e262b984b71f552ca62b989de94b3108c88448c594e2107c45d48a78196008244bc197053a0d023d7c6890e6a441a071c54303d21ebc15b80e2910b361c7318d9690ef02ec173477983c2073c104475d9ed23f1481d434784e60c0c1a34619838203722bfc6031ffd0b560e0875c81e703cc0ad89e904fa0b544688c950aea28bc15683110a662aa46a88807137221344988a9701b634644c88ea11f410b56079858f04fb056c13e8aa10a36056c13e8aa114c628bc4f48aa901a626446bd843f1e12407c13981c10e762ca213ec15b04fa23446d58a2e84fb0b540ad899101e615cc5318a2f13d20ab4554831104fa033c4268119165215fa13ec15b13d228bc188827c85ab056c51780d31b5623420adc15b01e60b542ba86190ef221dc64482ef0bee107c691915e90ef03cc0ad82d50c3223142ba887705de35444dc85f71a12346460448778aea35444dc8cab10451de6079815b05aa186446288c9114e1de465780d1110a201c43b8fa105de17da3bcc3110aea1de444b49df896e2f52462cd1b0d1a0bbc5138c89100e34645c44897911a1f4c7888ffd118921060ca8ef28c3303cc16a8e690bf226f42ba8d2319990b560ad80f31a4a186444b82d51912324c29688410d6605ac0b8884313be108c2b486a50bf203448af49df9a6e360c3068e689083231c3598443163d0b5668d82d51081225e30c852d1a4a15cc44b82ad13be3db421185690b1a1a944dc85f920aa0344684897493bf15cc35981630ef2116244bca1513be372487d4619937a225c4e68c8d0c32277c84946198c3232b46e48f2693bf058c7794841942a229c7bd8a2482b7056c079858f85f2431a0adcd2513be34d42c7815b14b2033c41991b305ab0bbc346415b85aa033c069815b10861ff45c584432029056e0ad89871d4603ec80a42d582360b522c7c9df1a6a0ab40798d250a5a15cc067884110663c4452b80d312ea163c7fe48418ae60ab46e28cdb01a604644208ffd0846163487d8b8b01f61ff2420cc091b8e1f9c42081c5193a0f8480f4dc7855a3c4449381c50afd37164228f11151e034c6e289889a6b03cc69289df142a34d451280cf104646847384d35942a14b42b980cf1046371c2048a2301a6259c7fe82a90b1f0afc211858f0bed15fe64e80fb0bf50b561568ca71a6a) (ReplayFast.packedGroup 6 0x278211ec27f047a14b4136854b0d1e1a3434c865d195a1884775864f11410b5e2968e7884ff08f413f852d1cf239ca13fc0d3047a14b42a5868f0bf2342473c880284db08f42968e79106d08f604984111c6507460b588c08393153c071c68f0bf2197476f4093812613640e480e31412153c347865d1e46280a0e4c09309b203642a7868f0bf2197476f8a0282070844265901c81270744071826d047a040c049852d0a921a64310827f0d1a32b438981c884ff23ac10a886c83932bac0148ae4812708f429685490d1a32b404981c90ae640fc7fe41c9820608f40e4826d81a6074211ec1d10206038c34b41d18a5a040c67f41c982ce3de20d4c3bd20fd040e0d480e302060724653868f0cba3bac653868f0c1a15f4265826c8393024c06982b11176472470d41038a5a024c2a486990c42040c15880d30392472407185470952074417d8887066609cc25d8dd70496328471241c9819a221c7bc41038a5a152434a85890cc2074407182bb227e29ec0e480cd09ba29fc261810317d5072606988c4835306a413f852d0a921a3c30685f90562342447d823d12d906a629685490d32188434785f904fe06a41588d091112085440141a984fe024c29685490d1e17e415881a903920a4e68482928393024c144829503923aa40e6873283530ac41448547098e06a40e08d71061632c2158c52d227d09fe29685490d1e17e432e8eeb04ef34244bd41c9852a12e4251854c83530a5425c889c8207119c08186eb097e27ac83f81a9114a028413f85810391075e45c841f14c9040e23384cd03ad024e7198093056209dc0818c9d0a921a3c32e83631dd643044f6410381260b5c08182b105b203621f5c4c3200d0b6664e85490d2a198434785f911b60b6414a873b03820b0a16cc9f1140509de04982b1193a1524347865d14023bac50440939c66040c158809305b2034c28c827705b2119c64e8fb91e163e5a13bc6e914cd024e16b889b01260ac464e85490d1a180c34785f907d644fc684880304ee25b21f5c68f0c1a17e43748935132a08f448a42d781a6040a049ce3302060ac464e85490d1e197416b82d901a60fac14a851908ce1f540498a668a333c2c4be43eb856232742a486950cc2040c16b82d901a63c2c3ae42d9993a152434686450c0620ec8298a6b15060d5428c83eb07da14542b18fb885af040c1588c9d0a921a3c32e889b01a60b5c14a82d908ce3cfc43d89950127024c73b42d9844632743d884e90a923cfc38e8dc685af0ac464e85490d1e1a54330868d0c06040c44d80d3044617e445482d90e420aa47b982d70382320c3688dc685b322a415881031136151c16c88b701b612a445748b78dd22b1216cc6eb05b227aa457c0f116f922a61588c9d0a921a3408180d3195a3cfc72889b2913b090c1258ca121e1226e08182b1193a152434785f90fe3034c5e3475d92ee25f408089808e43202408087fe8c9f15cc2c5c3cd096e1d72081c1030b1606741588c9d0a921a3c32e8eeb110e2eca2c5c19d02ce2eca182c41f13f5040e1588c9d0a921a3c32e8103060a193c2c58eeb13a5162e64e8549060a162c34c86210d1e19743f88e3308ce15cc775881713da0f3425b816b1ede1c823f8c81912063be2327cc9d0a921a54330868f0cba38cc7758a0e860b227c40d89d702d633944e3410382060ac43278305193a152434787f112450c1664e85490d1e0c1430687f11f061fb411e88288fe3327489f4305993a0c1445b88bb117a22e423187d4860b32742a4868f0fe238cc2a4868d0c061a3c233860d060a22a443dc4cb0e411fc6306887b047a22ba3eac4cb1f71193e08182b10c9e1a5e541871314f9193e64e85490c9e1a64310868f0c1a1a5c43687f110ce3edc596882c8d2f44ac52587131489193e3468603117e1f6446b827711611536710824a82070ac464e85490d1e1974081819d1766059c775888682072384528829509720ac464e854701e6040c2a686970ae632746968d2b138a26fc28b864e8d2f15cc4ae895f12b2118c327ccf50e41162e44e87131135153606c8d2d138d040e52888e1056232742a4868d0c0633fc3ea81030382193c2a6896d132a25ec13b880282073c2c2a4868f052a12e434b858b0d2a198432e88d308ce25bc0ea820300761944120820f1a92341408187f89a933bac4bd410382d63be4167810292df15cc67a847c91a725f4402912b12dd1f5637487d511a622ec13b88ac99ff152434785f9178d33d61e68fa491c329440e882fb05623cdc14a8ca1097243c412548c1918205d44704c8388ce1bac25f89eb041e11f4139824103aa43c25e3cd0901b12c461aa8c4a941f28145008a03020227b24f8ca09141e27c4583c4611fe1221e4438f911caa29c2528c2b1143f151c263477f81121dfa1e9c57307a522ae05088aa80bf023c02f4881813e37d233bc0970ced10c6440843093bf15c470f48fd816623f24d8c04f16210b6e16d89b08eff01f43bf49c984e6469a485c09d22e514d60a08d48820314d408048db940635cc48548a19cc221a2443c8bb0faa05d446d47379f52394c44346e98a9e416434742b181c60ac426cc54f0d1e19747758dcc85633e3406c429392ba26b472e897a850b1044202885480cb12ec0328292842b05ac76a415b84960924142822081070c8c041869481c7)) (q (ReplayFast.packedGroup 6 0x1ec15781bf0a3a14f468f8c531bbe032c2ad855d1d4e01c228ec07b037e14fc3bc42e790fe107c4a141bf81a606fa0e7c355109906fe3ea81bf0196034403d8545096e0abc30a801d05cd06fe0e7807b168e1f541578e050ef21474343875d03c206fa343c0d10d0e253a3eac1cf019603443ea807a8ef30abc06880cb212e078430a46d780de0122173c07b0dae0b9a295c52b15d90b6616c88f28deb009400646d79982008437a81e1116e1de2173c545055e3934010807103c2157417186d705cd06fe7f181be916f140410142a185420f4a36bc0eb0dad142e2ae850b03ee38c2457cf751d8e106244cc54709b22f323ead1070faa1cd23c6cd6d21ca1e323eac1e116e11f2e3f5841f0f951b360ba816b11c51a4604990768a0b45848b4448391760cfc0ba88e287a7135c1e9433f907e22ec46142fda2ae13ba16cc41f15c50b1643984c110e909f645b87dc84f739fc889850480f7034403d877d04f60b1403d855d0abe09f466080490542304a13ece4d04f60bf417d82c50abe09f4164c383224109f613e82c905b2337c3ea8cc485b30c8445042c9920641dc40789111e46149c2088fd6858b393413d807b012615748ed84a3058a0b240658b6d0906078c44c802084bf11540cc845c80f73934190807b04be3494348425f867e1b3403d8e4d04f60bec62983630642157406886870aaa03c429288a5117a0b6445388af1dce097c32b48af88b2097e211825e85b30b6443348a79dd63c8c43648a592062314407889d86aa217e2038c4690af42347a146cd80f6393419088a480f7073c13d855f067e245417e855d1c9a1b3403d86878aba034467490f280f7024c83b82fb06420bf42ae855f00f603440788069117a0e3c1dc86868d9b016c1c186cd19d21172366c0d1114e115422e81e315fe080a343c68710e5120e855848316d91a4626e88ae8a572924108894a867f2384348827b1c9a0c8417d82fd01a2067407884dd129e217c8a686cd06c644841c188db113a14ac56d83ff067e215a4a7c04900e6325471d841890bf217c40748e18d22393413d83210aba377c452469184f615748ed88e11c9a09ec19082fd01a200dc0788c3b033a0c843489077118a203c8208b0118be080420f907b13a12386726827b0aba476c03dc093058a0bec7e880cb08d225fc671807b11c124d662f8bb501f62df2491c4dd188124562b791da91c3138c47048e981123e1a44cc05b00b20c843e390771131238602c83210f8e1c043ac87c920ee308a46dcc6d18ea0da458b48d7a1c63b12469c07500ee1392466c265054923164e7831120fa285a45fc87510e235b443548bd9c7a30ea45dc16d02d629e245bc86302e220fa457c721188122a62b790be85b3214416c8868914b1374049907715e63102450c5e7113b31c458a836918cd226e3ee841f10c521ee04280730549217e0ce80f11601215657084251599214e07f8bb4875f0ebc20c46878d0e21d241dcad71037107c47440f996262ed407c8b7c90272bcc63247f196ee30e41678bf88f571b043d547d98a6610a20dfc21d037d1f5603b803e8d2f1a5c62f47a382a60ca2375c5e70dd5172e2e58cd08dd31ba4581475d9d4a229a327c4c7006f193c01b47219e9a3c7a327c84f0c9d1c765fd80fd16dd1bae6238c05161d1ba65fa836917f1172e7598998812302442e546d197962cdc1148bee8d9b33bc3e946cb80ea02140cd46979e722c4a343d03508531304214464f8c9e10341ff88588c9f218c2038abe8957316c62784ab1835179e2f38b0d06ce2c2a2f3c36b180d162e64c8c3309d632422c0c425189112fe526894e867f214c3f48813104a119c25f833e85b30b643f688651052179c8ce457f8a623ed22bec859157e05b446c454f811235d22a6c1611c120224194452b90aa21241ff885e8a333f9457041cf9d4a073a26cc411080a2142266ce0f181a10ac8e483831cc50cce29384c111490b66434810110c90b5e210862306f5098639d80dd04c23862158cf9f14b23efa11ec117004106be8d58a4282cb1cec76b8e03035e415c39a4093812603440b2823d1406149c06c83230d1e19747258d28847b024c068823d01260ac406791c88563446c0b289ed0a56152c34785f91f262572034cd5900d209fe1e7845c847b024c0688165012608f4067827f1bba3c344ad427f8816033c647423d8a9e1a3c32e80cf1dd637720b7c3111d89059611e81650f4a03620b2c09302de059406891c904fd0a4e02c8055049109fe296854b0d1e17e46848e791c7d09de2bf868c84db12e402c80551e82091a0b7c23d02de0b5c3d28995080a38ca0b7c16f0a5a152c34785f905620a4a0b7c16f04da15cc296854b0d3218843468cad0b1509b60b2816f04da1e9471f426d8dd214b42a5868d195a39e41368ab708162a3a136c4051fc22a620b7c16f047b0344049421588c61a1a0b7c52d0a961a3c2fc8e7904ed05960678093812608f40b2881b082227920b2c26d07b614b411e82151076152c34c86210d1a32b434785f90d961b3404987f10fb209fc21c8ed51ed2320481d816502de0e8c12a806c84ff217c205884884db08f410a8093050a212210ac26d0126104411e852d04fe152c34c8621042a233213fc23d14bd09b611e852d01a61e8c06c423d847a09b488d881684db024c11e84112236) (ReplayFast.packedGroup 6 0x30fa141caaf09962aca12bc477074215ea11bc03100a60e6c2d5423384a20d92102c0bb164d074654c817514b505b6460816d03a107be2608c7c83a3074453b41e5938a07762a181cf819e27140e7845f09c23ab435f8f30839f128c0f48499019e1e1c03884b700de3ab46de9159009213dc103412397e62c2461b8b53024631020cbc58f1426243c0cb89ca835747147a84197942213041088a07081e04a60e28128830f07146fe415785563b2a094c07112c9044e3fa8211106103e6781866281330fc40d94097902a0c2c41a405f82261e0a019c033001a017c2a189cf1496025a02fc033001a017c01b864f059a194c17088af1bc602141468049034219ca02fc0330a7e273c29f873300bd025e32987351a1e0b8202fc0d50e1621da019c05f109e317c0fc81f703e607840068733109e2f9c6168b0f059a06745d991d10ca6035424d8b79016e00ca02fc05f1a3a00340f481e1006e0d8c6238733006e06745d9833f0afa1b340e787d680bf07a4327914b03c207a4254853f08d61c2c291403fa2521fd2006c00d007e07a418e80170e163ec201fc00d00be348401f809701320a740244099812e02642bb8e5b063a0c6c4f2834b01f21944254904317fe0814617807711a602bc11b834918ca316460f8ec91b9613ac25f81aa812f026418e831b059a04a414f878109520e445ff820916262ed40178233012e307c0288dbb04ae17742d5813d02762df40ab8ba28253279410584a901f30f4c3d540998aee396c18e831b065618e40da80990ca207d40fc81f113ca03e489c87aa81f32d745da8c1f025230bc5be8be9049e00b409e85ac813315dc72d863903c20c7418d8439013227940ee8d010f55026619581f703de2ed45898b7d01f22fa404b8025027a16ea01fc05f001a065c6908337007e410c19a84a90aee37da01fcce903c2003402f8335066e15dc6908099007e274c2e5403f801a0c7418d805f0aee0cdc0cb8d2103220cd40f0803f013332cc0ee400d80be15dc69082cd1c3e00341a0829f0516117422c86af0d72057c8f382e122ee2c0425481b5176a2c4c5d18129187e2df460f809701721a72006c05f030e00342a181e923ce41bc077400d99d2017c0c385771c3e38d469081e5053e12a461f80990f020e44145870d1c8a003458c8145174507962bb8e1f112e46240f282e1040636c407741e583c2079404585a503ba0f2c7d641dd8952074c106412987220d242728c4b0742319204cc01705c10036589802b18b2026c0da81ef183e2fa48b880250b2a00341b18c4a80bf348401b831905f2077402f8a4d098d017e18e831b05f215d414f8e2f031a022c02f9135161d017e1c88c2d0aea13a4195805f183a42ec6a0405f813200ac08d82cd00a21a2c127828317f617c42f786390b3e18d45bc805f02862d6c0948ba083bb07747d984c68633348401b8319098e15d414f85df06360c744eb8e5b0761275e6998ca28bbf30ec1a086cb19d634cc62e856309ce318218cca4b01a907760f48bfb0a86273c23a832b059a30ec8f389d703ba055c1488ff90bbe2e8418c8c1c953b151454e4b2d884a2c5258bc3b90846417a3d5c08b07961eac7a24b158a623efc8718fb495ff2aec5c64ae384523042507c543141d2b6e3558d8895771a244d148d791ae263254ec2b7215d29fe63f882a93cb156c2af834a8d37128c594449b8ca6328c64a8d3300922c0218ac58f062a151424d869b04c23b5c0e6870b13c91a6e24d85450b1e046c1958071043e36bc52c84dd15e612a461a820d17da309412786510d362da252cc6890e650c5601b87330d12137457984a919310c4e18983152191194e0ab8653075d294682d8566949b150c4e7802114970adc05d8a4a919b1a9475f44d7a0b2199a1e4c8d311990ec625b83c9007e135c7d6403f896e0f2404583b1007d292e0f48fb0941f3ec405d909694130ad48cf4a03a26219fa4f8cdb301b127ae02c8055048d07ae0f5909693cb426c13382e293af07a42a1834123ce41bc8b149d383e6099c14c46dd80b21b724e7c01f056a078484b42438486099c10149c79b5236924e2c2cb012526fe30a8b5a93332c4c30a8b5c859701c41654941a0b637e224dd1cf1c2e1e02165c30512820c8c347865d1dd612ec03380d90596126a4b7c3891a6922c663584771805227e05f82b8860b024c2938e7906461a3444f88b1060a107c1778a3c9163366c4b7489f86461a3445882ef113d25be038894186461a3c2fc905901b235cc7f6487d9282107c43e494f9b6203523d2c7a513ed238e144830091c30a7c25190fe8a17157c285400f859e003a132c26518dd236e0388dae9177027c6d047d786561f5a45bc1f317491e7605e879c89e3108c278400f84ba003a3f5c62d223d1e6675287868e6b1cd420b47858f3210143c247d595762a723bccb8d0eb9062e17c818b06951d7642e80d48d0f0d0408482e08cd745ac1d7465382be10622d2c3ab076e39120e5c027161e072c2d2866a8c2b44dc6fd460b918a34941aa89028bab1754616451d834e176c361407b80f62f72207c6531ced06fe0d98614819705c4305407b80f6103c20087e880f71fac204893280e301ec157807103d2032c2a082e31c9a451c03882af02bb07a47d880e90f6d032e03d82af00e207a47d8854305c60574068801680e3))))) (q (q (q (ReplayFast.packedGroup 6 0x2fc40568b0301522fe41cb8329011a1314008835b865201cc314859506b625c439283db16de03dc00b414b975201340548bf9072e0ca404681478a6a36d2060c04d006202a45fc83970652023412a84eb115622ec31f863d1752167c31a814d028e02ac0a58bf317262c0c5b78023018108e60208bf500622ff419480a917f2029c0528bf117520e1c5fb80530472300412a84eb117508e65fe8bf700a602945d48141014e2fc40518b03006202a45fc832904722fbc12785850be222ea11ccbf701462c0c0548bf9078a180c11c909e8c072c0c37a8bca878b02a45fc8397065202342c8859b0c4a185c6d683c50be311d427488d280832ff402080a917f20e5c19485df0c8216542f88bf1014e02c40568b3717522c0c01185f5a3022fea2f8c2550b332ffc2448c00808302a45fc8bfd072e166459b80a3014a177c5818ba901522fe4194808d074201022efc32901522fe404683c0808300ac320863d0b2a14d400080408b3302a45fc8bfd072e0ca42cc8ba901562cd458145d99606008c0548bf9072e0ca46bb459997fa050402680a917f20e5c194808d199e058c19480a908ae1dda194c0a917f201dc5fd836717ea2ffc2cc8329091516660548bf917f60db458180ad17e20d9c5fa8bff0912300412a839901562ea422580a3166e0134275808d1c162dbc016813d089d0e762cc8bf6865302a45fc8bfb06da2c0c037870b01562ea422580ad08ae02cc1a0850517e502ce039807500de1c2c19440a9815202bc59b8b03016637ec1ce8c01015e2c0c2ec85df17f517be7448b928bbf0dac5ff848917e917662c9859f01660e7460080af160602a459b80b504d62fc22ccc11d082a2e4a135cd6119c2088c1138bcb04d62fba059c0af160602cc5d483a181fe2fea060c0c100c2046c744439d816a2fc412a80af160600ac0548b37004601340598ba9011a0e745fa83a117f60dac8c085910b26166448586350b3e17d45f98141027604f45fe8b9316de177c5e58dd1045617622efc0c100de177c1fa8b268bbf0304039806f1be60b7e16f8b26873b32fc05a8bf104aa02bc58180a9166e008c02680b317522fec07f85df1c162dbc2f7839d07062fda2f7c13d011a34e22efc0af160602cc5d48bfb07b602d45f88255005602a459b804d011a2ff422183a3028201b22ddc067227a0ee47a94511860e0aac28845ad8422144626082ed2336184c28886ab1bf1169626090d51fed0bce29b84631dde21e2178c2ff06462254183868f0d32058c30686211c0e0cbc139810f05e23b5a14bcd910bee35e415582ff01ba1cec107827305e60a5c08781631c0d0bae15583070996119c743919b0d4a183417589b68b1b14fc171458782be42922bec4c10e763b5c0e0820f23463bfc65286708af7118c77f851323350ce618382d4862b3464875416d82da2182174c70b05d1047e08f8a4e85ab36442fb85f91af2186c19c8de884ff064c13f411f8afa0c5454382bb0af609cc16a906b041e047c76b895104222bc216ac2bb0b0e0b548248ae885ab0b542bd45878576047a2bdc315150e0c1c2bd832e823f0c545438307136a23b46c890150bee35e408f90d8885310a42bdcebb0c3510a68498d9702c609cc703873b021e2c6a08cc57502310c5618a8a4e85fb37e435485891dfe408c17e8428862b2ba42bd8af1062a283457985330622159c352860d0cde41141bc90d3083915ee4038071136a254418a8a0d15e2293c68485f71af23a1218ac587019e15ec2c387c1062915ee2c380d3136a15dc0c88af10af6396c4a8457b8b0e293c6c88d0b0af5161e03889b511da161c4388d51083e2b722c3c8ed05761f0407b841f15ba15dc4dc800c8afb01c44da457b8556084469182ec80bf017c55544f780e2036224dc0210e16411a0b0c1610d910fc61f88aa688f33d946c843f187e22ad42938e7915610fc61f8849b153e13dc425847914c245745164479945a13dc4258e4d08f2263a27bc4f7019e233a27bcc9709372a9c27b8a611c9a413c4c789e70552126c7678aad1ab6475c497449b89ee2984726898f209e279c154849b109634242fb86031a0e3a741e544f78ade13dc73289e689ef28b42b784f70846477a27bcc810d560cd41f844bf81b6341c2c68607084618745c5449b8936279c1888a2c893728b41838d2114c10b4e29982d320ea345224cc2a90616344a23cc2ab08f2413c62989e707960c446838f290c0911e654f915d14c215c415584991bbe279c1e5831108f1126624c892f05562a9c80d8ab08933413c54f81c322ba2982235d0cb23550fc6038898e8797096c1e543b18622466a12dca8f14460fc412d81c521222a4a12dc3b11522288c1f8846b152a096c493446b860e471a12dc7710eea0ec4548900914460fc412d8a971a3a02044ee84bd1a1a3da212dc307112a3d8c6b98609163e161c04e814104b6130c7cc43f194460aac1d8900915221dd43b88a5707e22a5c2a590671ae61a3c34a81c1124e18342c482f706262a547d9918b05310c4e7af84c309da18241898ff487e3288c15583b115223c4c0e281c3124d0f4e25385ca80ff11bc03f43cb80e226121d8ccd7152e2a4c88d8a8e86cb0f7c1f28b908693255c0e28904867f04c418043358c02364218eca63060e28ba18cc6c512e90a76212830c851b46dc487428b901e) (q (ReplayFast.packedGroup 6 0x210c20981050ba6001c5d44009804e0f6c5fd800b17f20e541a7800300023a940488b6f07f210d4219808b049a00245d48ce91606026c7928b93014b049c58c40919d4a009c5fd800b17f20004048844b08822ea45fe8155020a353421981a101160c6c1744091804e0f6c5fd800b17f20d9c00188430826041c2e98b4b1605009e5fd800b17f20d9c1e583df07c6009c5fe8b6f02be19aa046c3e321fa009e1ef83e317fa34dc5b7400b8002002c5fa83a7198e0f542518bfe8017002c5d48bfb00060e2c1c18b3717ee0d34013804516060dac020912f07b6161c5fe4045820e3302020c36b0081009e1c18bf707360e2c3568b37001600c45fd800116de0f8c0138bff00860dac0248b0280872ea45b78003018e033c08681ff04022f2c5f88ce10b4216742db890b0be617bc5f9402787c60dd2005cbfb0016000c1c5838907062cdc2b08bf7004e33a40828b0316de0dac1f180419b861c92013c0011936053c0aa841880172fec005855d07160e0c5fb80270216041c5d48041198613e45ff404196de2cdc5fd855d0ab600045fa83e317fe07fc10084fd1796092c5f88cd304562ff466484431265009e59b800300022c0c0138bf506d61c942c8862321ed009e2ae804080171574000800b17522fec660838b07062c0c59b8bf70046009c5fa8041874e3ccc1ea4027800600041b5834d07364604897859117fa189466983570ada0f62005c383082e23f42ba8cd48007000407b800b1752009c5fc800316061c740a8850d1a9a151402181a119361dfc020404380162ea40138bf900062c0c38e800101ee054405d804302621af2021c1991c9a0352020d0c71ead009e01380f70ca22c0c013800b1752000407b812f1ab20e343b081510e39009e01380030e3a2c0a001c0f70005009e013800b0a1a2ea2013c00b1752054407b8245153a0f6c0058ba902a2009c59b80f700022ffc024804100b2016c5f78bf70086046c0cc80d5066e0abc07640439606008c04a83b91cd60dfc2d08c010c5212245fa86e90e5101060a88d4f05d1009e07b80010092009c0388b37012a002c5d48b030406008c02185930b3e1c742868d4d19e6151408d86d311b5009e07b800100922c0c012c36d17f500461cc839718021d0c5fe400b81ee0e845818003809200060088bfb00822c0c0518b37000200945d480730006046c08e80c51725000e0208b03004e02a45fc800b004a2ea40008003008a2eec2e6859f00822c0c0518b37011a0182022c13f027a2fcc16d8b6e804f028c59b80010a3e01bc0138bcb017e1c8a005c0251752000c00085210a3e01cc07b80fb00162dba020c0251752000c0548bf900ee01045b78bfb008a0d7c5fa404587c619da020c001000601cc06180f5056a3bea012c0030002148428f807301562c0c012806f00ee01d43678bf100e61b1c59b80ab16060ca439285930b3e000403a8d6119c2088c1138bcb17de06c410d402581ee002c38e400381522fe4001839517ea0e642cc4003800602cc00040078b2e369a001c07700ea01bc5f98007166e000c5d480ab0d9e2fc41298025028a38345c940259606008c0268329011a169a001cbf302c6000c58180ad06822fec0018b03015a2fc41968253027e001c59b8001065202a45fc807300de112c01280f701f62dbc3858244804b01343ad8090800704fc0038b37009a0f6c19480a917f20234015802317f6112c07f8003230216442cb85b30c6a1744184862f19fa3a2c5c9811b1c2a2dba003c0a917f2028c05380a516062fc45d4832d027e01145fd4003889603fc6be9180800302a45fc80c1166e00041c980408003030459b8bfb000e2c0c0528ba901522fe42258329011a00046f69180800300041ed80c1166e02945d48007160600440548bf900de000c0128bcb028e2fd433b8b6f07ea08120a3c00107b6030459b80a51752001c5818bfb00220ca404683f316de04f40ec400197f6001c58180c1166e02945d480ff01522fe422580a717e200ac194807300de051c5fa839502f6300412a84eb115600242f2863d16de0004012890b1be62f2c5f980bb05bd05ee0608b3717f6001c58180a5175203fc1948da701522fe40608b3717f6001c58180a5175203fc22580a717e2004404685970ba208e40bd8bf2847301dc0398e0908ba15dc6a5414780ee0d7a060c06f00ee004403a80c117521b3c5f8800716060ca40a38d61044608ac1138bcb213e2fba0a5c39317ed051e0378077002201d40608ba90d9e001c58180a917f201cc07b871d002e02ec1fa83f3164e051c5fa40c1800e2c0c0118bfb00220ca40548bf9089646042c9859b0b3e185c19480a917f2023403083c107260e72003c00717ea01dc2458bfe800f02a45fc839501562ea45fd8011065201cc44086410c7e18a431b859f0182001c1ab83db07c62dbc08380168183028c59b80ab01822ea20a3cbf11796180c6ce8ce08183023403090f7073901061c38bf6802302a45fc8bfd002211045fd401197fa01045fa8239166e00445d480ab0bb10046026803101522fe41cb8329011a051c06080a917f20e5c0088b03015a2fc41278bef0bbe18fc2cf8ce107d22f2a008c0a917f20e5c194808d0022008c19485950be9030660080c117e202b458180b1175200c419480a917f2052c1e285e10c8213541ad43c58182) (ReplayFast.packedGroup 6 0xa6791865d0cfa196c65684c31d8a3b447a88029062e13ba097c1bd049104a62b88504824b03c45b9411d870a1072088c99104b636442988f5c820b0c1c54540b7946e20c406d89ca80b702dc48740418d1a32b434a85890b4900463fe80111012010440083bd00b6200a020c0410ffa00444048803122a2014082853d0e721ffa082c041002215bc48a8e650fee201440485c10ff60c2c0e3905d23c1040e2618b07200a13b2008c04101b2200c00887be8083202c020880280b73d4c06c404389821ed2020c5470086151c4e28041100a0364231805b1012397c0e088e080b7016c3ef82f701b2037e25d808280b7151c111805a8087010c405404181b2202c06f87fb0996010206fc80b1f4e1a542c4868f0cde03642318529196e070419586b50d62016c2658223095e083c14c880906261fe202dc80b0fbe016c3fd82cb06461a3c32e866f01b2118c73b81c10666202447087f90206201202dc05b1015031603889908187132c06c40c18506298c8198a2e817f30ec61b836b161102e648e8307124902de0948a06816712ec2dd40a99d8a438c08040a780e2258a052c3bd20bd026e0788b2281330a7c59440959cf20362047c3230d1e197406c8eeb1359004600884cb100a340c88d880a811b443432b4011811a1f3420f8801011e00443fd805b209e202a047c0110ff613343ff87f70a720c2c528408d8aba0232008c80301b2023c40084630d6e0bdc3ef87f90022133400687f6812308442bd408f8aba107c3e6808d85f242ec3fd87df0ff20844030c3070af5016e195804381260b3406c852706461a3c34a868d0cba19bc3308cad100639dc2318043100a132c4c68e871f7e11ec7cf8b3b073e0d34796404381b2010c3ef83230d1e19744018e7708c60ccc40480930a860c8c34780d90cde010c40184630946073c06c87cd083e085c400404384460c8c34c86210d1a32b429380d90ff61ad435887f9060e22540138f271b2e37e40a084cf09a234ea020c0270ff100b646c835511a100ae13984bd1e0d009e1838608804b119c265801080470c2c783401184220ab41d8400b89e2125c2224009a0ee2eb2003c10b000701c406a400197f6002c0038439000600045fa800917f20e2c59b801117ee008c0128b030e4a01042cb83df07c617445fe8b6f08a2057c5d4862f1c762e4a012c02300022fd4008800917f22fec003804516de0f8c70783ca804700045fa801117ee0e6c0048bf907162cdc026803117f60dac5818bff008a33046748b6f07c6010a008c00907062fe2004c00117ea2fec1b3801100462c0c04d800901362fec1b383951b72001a011cbf517f60d9c04683ca80232fd45fd8367072a001c21c800307b6104c325864d0c4a19043948bf7070e2cdc04a83c080032fec003800100222c0c0248ce9020e2dbc04c802317f2115c013842b0795008e0088b0300020124083800b000e009459b8ce9175205f40688cbf19920e244718cca8023009459b8023000600ec0088bf9197e331c2a086150446236c10486d1090a01640dd80208023009459b800317f60db4392859b0c2e165c2e885930b3e023c003843907820e5c1cc839317fa30045fb841500b609ac5c98bf10c5e00445d4402597f6000c1c58bf900562c0c04d836d138e0092015c38b17f2008c02a800117f6001c0248ce9020e115c6f28b6f1d22009c4bf878701e5008e5fd80030002007c00d80b7017602f45b78b930286008c59b809901be16f430b80251606268c024402587162fe45fd80070872026c1b68024804702ec5b780bd1726050c05f80b717f6001c21c80030132037c2db8ce70b9e165c3178ba919d22c0c392836d17f22ffc1d3848a80130024320400b80162cdc1c58001004600b4581402380162cdc0978ba902562e4c09d80070872000c08d8bf9013e05e42e785950046369a012c38702960f02011c02517f1002e08d8091160600ac5d4802317f200940054023814a2e4c096802b17520244581800717f6046c011808f0712018466585a317fa174438340a580562ea40488b030046023c003811b0872000c6f8862e8057024408d8007024e06040c88b9300562dbc606850c8057000c0a1802b08a22ff45fd86270b6a17146f0402b8172050c581808f005601340018bf9014e16cc05280df072a0e4c1ed8bf519ba2fda053cb030046023c28140a58286000c2d985c30c6a3554088824d061e0b3418f8bf281230004016c0cf0091002e04f800300461a8a004cb030006350a003c00300162fe45fd800917ea001c5b78027005a2c0c04d809110860344067810d130e231c0b180990826192c2e985b30b2e17cc39283450b92049204cc3db07c20d7c1d98bfc812300245fa800b17f200b4581809b17f6001c5b7802700060004225844117522ff41d9815506be0f6c0528b930be6339c2cb8725068a2cdc5e58055025e02644d1819a805b002c5fc8bfb00122fd40038b6f004e00b46748ba9013e112c09e877b17fe08042448bf1180222ac1cc82550b05009e016836d17fe2c0c0ff8201091233a45e58bf118022ea4050839904aa13ac225813d0e3e2cdc1c3844f00a62fda003cbfb00162fe4000800706da1254581400797f6002c5fc800917ea382c5fe84410006210c0838417160633745fd800b17f20db40048bf500060f6c1f98bfd0882))) (q (q (ReplayFast.packedGroup 6 0x364068824f0f0e1024453421ba2363a9410d809306461a3c346866f195a0c5412d86890056268c26c425b80561014560421b843615dc44c80c71b2622341c1842f083a461424f42539b262c5c446424f860a39e43cc87131591086e10d8547006e1f5406880951e1a0936160802a84733644097421b881610041e542179b0e04ba109c9070596243a102c01f0036268a0f2c2a9193e34220e8c52f077a3c5a011c0710022077401188211a42203415481c30fc620a480d882c804707740f288250a7a155c0ee81e5104a14f4011842307ee2f1420b4023804a07444178023025e07741de84a514fd079603880230d760f6c0f2803310190796011812f084a01c400881d1105e407c3498f0903821f3c13982790e761f8a0e8c023025e07742b681d10aa214f429f882503ca203c1908c7907fe00920f2d0dd03b9074625381dc804701c400888291d2a077401181d1105d077641488310a4e39e441641d99cd219747758e6903b21fb40ee84b9087220a473982f117be20da0eec3230d2a1a342c48cad0b4a39a432e8eeb10d10106020832283b318340ee8e8503b2271440b41d983ba10e420f822306461a543468589195a16940f281d90fb63c9c3e88b7f1ce611bc00841e586461a34656866f1d4a0ac40f28a5910c9079623780d30021077620f866f03ca0c8c34a868d0b1232b43e785a5105e0ac441581dd105107964e2882883b3149c75a84230cde107c3e587cf082e08441bc8d851ce5074605084bb03a2395c827832083a3008c05089df18a615bc0e884a506c6413c4078025186e36dc260892283a3154c14540a18ade02846ef87e88143009401187f3122a1ce43f74023896e129c01280810ade374c3f480230fde09ec58840238102374c3f4853b0a622ca45c48273097a3b3468e87e500461f82040c4a719b5009642481d100560094040832b0ae23b3c1e982f713be0a4442384dd0e420fc41818c310a5e235c8f08eff01420bf4179821281030744040852f19ae211a040c1d100e20044419808107e2050c40881d90fa6107c827884283b320cc0ec8307104507660388011005620cc04083f10982009478382730af9050e0a2900a810320cc0388011004a074468e8081102212f40a28f68804b00ac03880110fce071401288332122208a012c071002200ac01283f10286208a012c1d11d9e211c68e8811004a208a0e8c84d06461a3c82c802a839f364400841c988ca37f2094c56f0251068604789ba83031b9c479417b8eba00320b9caa1145e2344531817108d500ae51381a100563d84554402b82f6296c18382bb02e6072468e89e10a66073c0c084a70ada12dc3df83cd005506060b98d1d13c2060454c402b9c6200ac28741cf82e615b468841c982e615b40bd8a5b09720724464841f153215841e6904f110627820e4c17b0672296a0bdc17303920f4c0e481730aea2aa4293854b20ce05ec34781c10c1a439c14c41c982e624a40e48aa901e6149c2a590670d1e070433788e11546303c55241c9925207244f08aa5004a11320e4cd1d02e705cc52d8e4d131207245548f61144d07260cd89e102e6348452d419b82e6296c0cd84231c9a262420c8a27021e0c44243419b859a05cc52d8e4d1312289c4d586a5033317e47c9418180e226240678499108905ce1f88a27060e066c0b98aa90c12130c0c08aa282e7066c51381990ade05cc2a9419b944e03cc0cd81c90656034c0678989108a074480a41c9944e03cc0cd89e1055a0c1c0b9856f1ba60f2c06784bf1089066e464819b154614ec20f8a9902e633ea0d0c071131106065528181033301c40cc418187e21304013818083370fc483286ab00e20cd44c44199953226241f88a2705560c1c20f88c905aa24a42d68aa483032aa42b791a482f70c0c70f417382e62aa40388d8e82e72a9403884a513120bac5514095810602544d340838106037c4d283d302a1037e06c808302a2037c0e189a681bf267c0a8808305ee037a0a3c3111281020e06c817d134a13040a884bb12f205ec4d0899f028e0a24041817282fb05f44d3809302f626844bc8717030204bc344889513461cda0c0c1e5133d05f60bd8d03134105ee0a8817b02fa269c19186990c421a34656897904461c4438a8ccd0c1234bc26984d5025e424c6e28d9682f705f44d383230d1a32b40bd897882fb267c3be89a512f247140bdd065025d05e629b84c3061640da0a8c095134e05440bc89a501b2268447c817b1d3a25e45e1812e82f7261c4cf8739132505e604a817399ae269a0a8c1511342025468189a682a304bc06c8095134e23e468e802512b5025604a899e829f0c442d6414b9ace036204ac5270129051e4c98531028e052c2568379082e108c2b286a520b2267a0a5c531065619943548ccd0acd051e231899e8287359c0e28eb0825f28943a68a39025e29044e28143104e051c20289a3141228c20a3c071147225ac09781c91481050e0388a39025e2904512896b0822072209dc53f0f1904be09785c10a7e14ec09d8cd8825f335c51c807112d6286451281431a3a28fc51d84c300fe245c25d853f0e9a051c5188b8d05121d7442e873300ce2c9c0974147960e199c82c8a3c8287335c09d8142828b3ca4352414399b214140b9413b9472129c51f8a3b00e225ac4e087490e963c8c33186011f42) (ReplayFast.packedGroup 6 0x18c78784bb1995020e06e81270256033c001828909ba4274254893501060d04049881281070c0c3168083048e07044f28093117d037614a84b902560a2402a80c900ae008202acda30495002619080088007000c06e80550a8a06fa00dc00300e21de2001c0550006006c0ae4003851232cc25d805501ce1edc6de89eb09f63a9c2298e9f0005039e02a8b8d223a460c65a40dd81ba039c25d80e881bb12ec06e80e985120a4c02a854507fa3ba40ae8e9081bb0a24149854501d200840de80dd021b01c40504103837a3022050c0a101a9015615a82b7020601540104103899a0ad415782b7051212ec010815b1d4e45544f540f994c60c744c88aa101bf05d42fd40db80422a3406a40c1890609f205ec28919650286102807114961d7203dcc29186e0cb45d7403783ea15d40fc807b19823234284834302a609bc05581f1006e438416e86d70d82022c1da83f9001901ee0fc857503e200dc881834b191a2d141d588e1212a45da01bc1f500e202846748341006e15d41a582f9222e33048de90ab0a1500de0fa8ce906821a7c050807103e201a405e855d05f20bdc88b8651043233041b091bd215611748ea81f900f600dc59940bd83ea33a44f281f1017a194412540bd99d207d403881f1069615dc0ea8341060602f406082cb0ca23e2485040c183aa07c40fa807119d20d04181834b017a15dc34f80690182445c3288361237a475401b90a0818307540fa807119d20d04181834b0aee01a406d8095018227fa06dcce903ea01c41a083030d3e036c034819681b70754034853303ca037c21280db1339037e16982ad12e5036e211836107f102f603480bd121e23fc060c53303c902f603482cb0aee084c49d87ed11f609dc8d9407b80d201ec2c5895505962522050c071036e227a04dcc69220a1162041c24b0fd60902034c5710ab2129c038809b1a4202844ae80830136348405080690ae2377c4ac80bd01be255c1aa81030182473205ec09b1a4201a42b88ddf12b23fbc4ab40a1813615c46ef80a112d215c46ef80a10136020c0348311238e2652050c08300d2026c050819b12ce47140b740a1810601a404d80a100223fbc06f812308462c5406c40a19a4215c46ef8ecf00d2026c04180a101b602f46b7896681b701a404d85711bbe471c1888968814303dc04d80690ae23b3c6ef8d21132a028401540bd81ee028606d80a0810701c404180bd013601a476785711bbe34844b1801101b60fc4050c355080e0d8c0788b848107026c06880cf0142223c20f8082817b026c2b88ddf00e2266a054c2510501026e2b88559094e02a404d80690ae23b3c6ef836300562b141aa885f10d2028456a8b2d15d502a604d8d21015243740e18e95121902a6154806908c23c5415f409b80d202a404d80f91e45026e054809b09d20aec05e8423033615c46ef8ecf06c6105c1c186eb0092063465140bd817a01a47a886a50bf215c46ef8d91146502f60348f510d4e197c32480a9098613a42b885550a4a3b3c6ef8363033612041aa81d5046a14541f790f5189a37bc62440a980d202a405e81ab01823b4205ec5711bbe3b3c1b1809b00d234840158817113a27b2054c0690ae23b3c6ef8d210151026e04d80690ae23b3c6ef8d21014202a605484611e4606ac768865b0c8608d421e85c6815300ac4f68fef13ed026e2b88ddf0ab2081404d8201015234840c580a10a9a3a2420c40a999d20d0204dc09b0ae2377c767836300d2130c05e827309d20cf41c484ef0cfa1bac32e8f230335026e2b88ddf013601a426185550a4a043418185670d4a19748f08f2300560ef455b80a915a504362b88ddf0136060c33540bd8ae2377c6908857021a399c20c409b8ae2377c6908123032a215a034c5710ab2129c0e1809b00d215c42aa85251d9e377c69080bd02be2b04573802b084a0ef482f8ae482bf057c3238eeb1299057e33186011d6e07146848908817b27e4568893d014b0aa40e28e4e813715c40508d570135028669f8d50813715c40348ecf1bbe34841b1809b02c633a405280a11582280443280bd0055028674a89371212028449580bd81b6179c2df40a59a7e01a415d809b01aa114450e409b8ae2437404d8ecf08ba0ee46608b0110de21947a9886c80d301c40528ecf013601a44c5409b8ae2377c69080f11be6057c09140699d9e08ec0528d2112be43744d985710aaa34fc44585251bbe08fc00880d501b6101c05e8d9b16d601a4090809a847f094c06c40a580e2020c11d8ecf084a15c42aa85251316354c14d80d9014a26ca11dc5711d9e377c110c071132d048e0ca857108b1030621183b91c8902fe091823b047e07042ae855f197a0bdc7d78c21033a42f414481631dce22bc89a825f0a1a0b1c05f85470126086c17285430542139c254858b1a4e023a05fc2f7115e15742af82890cda0bdc0608559209e24540f984e7017d03062af82890cda0bdc12d86eb05c207a4060811e824715742af8cbd05ee3ebc610819d217a093c7528419085e1b3c3638241222e088205fc0bf114a349205fc0bf0245096e0798691017d093e002874701622e3a126c02b0816093210dc21b04b6093c88d84d884b7086c142824e8437033c10d424f804a10241e5421b8436093c01584051585093e182821b0f0a149c191868f0cba11b422f85171a52)) (q (ReplayFast.packedGroup 6 0x1c44cb8937038a34744f7815b14d23e842fc861b0bee32b480f8ed5087e01b20aecac1126e047c0388d73132d056e034811f04423d8451a406d8f2232041858ed51ed20e8c197809d028209540364157959609e44428a34829b14bc26184610caa19846fe823308f904d618889668097012c12b412d809616ba095c04b029901b6025806c8247012c33d4121809616c208bc04b0b55044e215888c819b05fc6f44051844e08ac5e8404f968227241148bd6809b01c4028403f91e613044784023809a20fc011858f009d008e011889b10d60b1443a887300e202cc01f8113081d013e44d802380e20044026883f009e03340d187f510e600fc1618023022617f42fb82ab0bd635e4116834705d903360ee87dd10e601c400880cd0fea044c08b85fd0bee17ac6bc9125024208c4435411780e2073a066c04d1b3620fa027c1dd00e200440e0887302ae21aa014c04b005101360ee8071002201343fa803f212221ca026c07100220ce4026829500e200443ee8873083e218c175869b023d01361838875009a21ac44d80db10b214c44a08872809b0c1c03882d50021012e025804d0a96149c025404d8d1e01c4337860d009a388c027405180060032027c0d917361d4a026cc190e31012e0ae804d02461df43b68cd70f62012c20f87650ebe13343b387390ec50136026804f0096014420f86f680a30134027812300a21df437f4051809a013c091904f0dde335c3d8830b238e1be2026c123009a01440958123019a045c3be87a8822f107c02540cd8246033408b804d00a204ae11785ed0d0a335c1f587b0822f045c09a804d00a2376a08bd04f0efa1cf2066c43900e2013c09180cd00e2048c381807119ae1df43d881790e4d033682781508107345c6cb405380e205f2027c1230106013c3be87c2809f020c025815d00a6045c027841f0199013e02780510eaa39243b640cd809e01440958e490eca0334384412b8e0a0334097411780a6020c025812317361d5420f8081025d014e041804b00a6014430886651c4612d43d881230a761ee420f84a119f61e7a025c04b0dc604ac30886651c461b7a041c04b00a60144041841f0dc6056c0954083822e020a095c04b02ba013c02886d91c921b6a08bc05300a212c433a8613022e048c0ae873f0eca2e6c4548708822f014c02884b10cca1aa433a86130246013c724900b025e413c397408382ba048c02780510ea61dac3d38e49060e314c30987970d5614c42b484230119012e0258757009601c40af872a80970574096804b009e014c0268b5702562e72025c04f0106108c02581170e7e1cc46c18d951355045e041842300960c8420a804f022e3a64397404b809601c40bd81750de2057c376417b8e7e057c3844175809605d40da8083082a108c027817b0c36347408b875504f20cbc181858d172e06ec7fc417b809e013402885e90c1a08bc7248d1d0ea905d6041841502e9045e028804f210a14bc66b87b08107045c20c812b0105045e20c804b009a06d465c8f77043a021408b821f0a7a14fc29d80f5075a1ec4095817b0306158c59c847716bd060e5b08b65164a0f94462417580a2013c5ca4083809a014459f404b9a62019c17f804b0976020c0aa80cf022e008402a827301a6060c097873f0eaa008c3a281752041060e0af80950e120a743874155826e10640aa83ae82ff184c56d412d8ade42ec096417b967a2d9c23b8b62825b05740388b21025a3dc425b812d00a205ec37986f10dfe144437d417b9ee2057c39f817b0bda17ac342861f02fe12dc3aa417f8ade09e4315816305a211720bdc04d00a208c43a7413582f633c2096c56f067e04d4096845d070626c20bdc4a70f71057e71c8b9a82bb01a4091415b9d3612c2091c0710e561f143ab8b9b0c22199471187ba823b01c44bb4119811e169406c40e9a35e10ec7934037806e03dc074811902460474251829f0aea3ecc6b282f9222e074c10181ed04de039c365412389460a7c2ba811d231232ec350817a823b12dc19d411981d200dc251829f0aea03dc7178e5b06820be488b81d30406132458040e9806e03dc074410381ee44d2074c4a3053e1b5c660804900e601dc0558341212a1dca01bcea501d2172c01b88e10a86074c3858fdc806f03a414f857501ee00dc2838d7b020500de074829f023215d407b84db0206143c0579043023203dc01b411981d20a7c105915b03c6079c75281031c8e124c24790730041040e4f287a3231103a62e5829f01d208340d6820b03c2074a074c29f01ee012403a8077015e4222073c4b71b19037611c8094817b2c0405e40db80ae472205ec6eb0049015e06d8289019e015c05e808300060374049832120ee2c2461d80e7004a21cc43a881f06da1f62073c32120ee30ec58488bd01fe353400440dd80ae03740bf8bd881bb0a2402b80c91d4a008470b811d00ce0a1c02a40db8512033c02b80bd01a6020c001811909be024c06d832120ee30ec584836d187e13e461c40db804a298c55089e90932264205ecce90092028c09b4083819e14f4064806901a60a2405e856f22a6036c593865880af015c064812b010614f405e8021164e156c081408381a6032402b8003010615044bf8fd1057206c4130408381ba049c0678003213a020c2548935004a2d3c0738cdf198e380a073c28907f2) (ReplayFast.packedGroup 6 0x5ba0b9c3230d1e17e409780711b2202520b7c6b31f3a2c7a0a7c113029b3a9457f404f809e053c0b9814d057605bc5248d910bee053c540804f0aee1ef44dc82ef001a281a0b7c04f029e3544540404f809e20ea0a7c32b149227540a78ac70a6201c40bd89ae829f0cac4ea8a49029e2b5c606810f090e05320a7c81b009f01c44d7804f150229244ea82d5009e2a0403889af060e14ac23c404f80e2053c067804e829f39345c1814f149226bc1558ad715de0afc2fb8057195a2b1c73d8aec829f046c2ba816e809f29244a589af0f7a0aac2c78aef029e2bb42d68303001a151470b88db043e013c8e78780809f013c6ac8340829f163c5038aef135e0aac4a5814f15d905ce5408b8315020be40b9918f15dd05ce038894b135e2bb452482ab02e505ee2438d91021e17dc816841882df00545824083810626da0a6c071135d050e34b8024823b415c39a4081823a052c5368a67028605340e289211a6202040eb414d829a299a0a5ca6700e225dc0a58921038a053650b82ab1d9629aa0a5c14b14ce299420f88b9016629aa0a5c14d028615bc5338e65028612940a5806c829b050c2b78553029a2454036414d94ce052e46291c6828701c44bb8a6f1ec2285a049c12f135627da004c09301820674004411381260b2c0a1811302963e2468d868f0bf2364478589c282970b2c08985771c6e052c0cc868e82970b2c012814309b2346a0a1c0cf1aa2050c06781131e160b2c6ee41438596033c08980250816086c8e487a482273934165895d0a5a009408985490d1a0bbc4b641138822102c2028011012a044c4ca4137826e2f4c123413b8982036209ac40d0049014e20f805315a9044612a828081f329542608a5281bf132c6c540c595ca13045734029898623ba012c071018a01a406f802914ba03e406280250ade00a408885250a7e278c1858d090bee17e4656861b0ad21a0c1984111818a32a4012c071004a03e6062802919ae262a012c02901be0314012806914b900ae038800c804b00a401280df145100960628cd7004a00ac0e280f9005224ac183841f05aa232a012cd870bf2186c06f85f7195a00941f880f9060e424c21f85b90ad503e601480df15350096088802501bf335c06240258052278c54d802b01f22974012841f1196015c1e58fe10d4a17e46848134804b0c2c014892b083e232c038898b019e0aa40e280df004904d6038898a8223347406240298052050c09a8111018a01c447b89571a3a0fc40158e5712ea0c6409d4029828600a4038896680530314015877d062204d41f88793005e00a20a1c0c50efa050c0a583f11a1a05ba0a5c143026a052c1f88741005200aa0a1c14302960fc20a1c135018a050c48291c3026a050c4898307027600aa0a1c111028632f4088814d030626f40bd8ced1399060e73280c4829b322406281c30299050e062856f0ae2050c644814d82f6324a0a1c0c50ae2157401580b314be10a4515413b88c2130c74381c716a2478435386a9013a0534224865f0bc608d430b912c826b060c0a183f1026a031401591d7038a0a9c155813b1379060e038814307e2130c09a852f018a255c4b3817f1a4225d20bfc2792169050e09a80c500e234744ab8143055626f20a1c0c51a3a01c4111802b0692255c0a182bc826b00ac038814b07e2130c8098135238a3a1a0a5c77d0189050e2fe8655030d044625d802b01f20444038897512ce23dc183814307e209e4197861b0cde052a088c1110055050e2af87bf0189044625d80f90222247c52f901b05562852088c0c50abe04443df83f0822312ec088892d02fe050c482417f897604442ad80c5234a24ac08884bb122605ee6869064822301fc0e28279110a358a07cc069018b00ac06280f386461a3c2fc865d00e2416476f80d8818b031451782ab01e6234407c811114c60fc418382d5126216b455940f381f20fc4517811114c60cd43559065023e0c7400980230f162f543cc80f2822339344c88a2f01f20fc4088817f1261044651780f907e22acc726817b154215dc26080f30006387c181811082f7146c5178e4d132205ec49880f907e205fe01581c51b0e17f43328d67156505ee726878b00ae033c00680f282e7348c2d640f9818a05cc498802b038a05ec15d878b145e03cc1558d870bee32b40bf8aa10b1e298c07c91ab00462bfc1e5417f82e624c401581c5145e361c2fb8d79055605ec0bf8a6321222aca0bfc17312621e2c0c8919322762acc1478303214505ee46882bb02e605ec20f8aa102fb15cc688417b91a203cc15d878b0aea107c55089b9108200320b9c29502f60f2c0be81730ae628bc038899115662ca407384a3023e44ec84a8e1f05d6298a0bec071132228bc25c82ff085238ac5314173900e05ca0bdc00301e505e604a8de9025d05d648c8a4704f2286a0afca49038a25ca027cb41009e12445a4415d883e02520adc05f00da22c463e415780f201f421b4145842e0252071cbe70002069c0e5406d958201c44cb806d023e038c191406d828a01b48278ab9083e033c46a414580da01c43ca904f006501b64f7815b14d201c44cb806d1572271408f856f146a0cd43558c810846314422c406d93de271408f815b14d201c44cb806d028a2b248058acb083e34c446a406d84422b0449b81c502b629a40ab8ac102ba)))) (q (q (ReplayFast.packedGroup 6 0x16425b80f303d207845c6805c80cb023c00d80271afe0194029811300b203cc77980d713460694504824d18be2f9c08a8b5a81af023c03280d7004e010407986e10ed205c43d0406599d2009c029808f029e016425b801b1f7a19b401280df00ca080c28086ea80cb016406f84a30226023c0a784b706461a54318802501e6078402ec05d00ca268a06fc027011e053c02c84b700363ef4336814281af044c02c8bb509462e341b18053174e009c5da802500b213a400d80df06ba35fc0fc820101ad037e0298ba7176a016427484f50a020e2c5db8bab02222caa047c027008203cc0478f8901bd035e5958bab015302a4000408f80a6044c02c80d7011e07a42518b6c81af009c02c83cd0ae612dc00d804100e235fc1c783011d05023e0138113021a0d8c02c80e90049014e029807100360164013804102f9014e0e083230d1e17e402080f300b213a401380710586014c4444059808203cc19186990c42006c03880591d7a25ec47d8e01011d016602080f30036291c0ba900d0231006e01381130036016406b80e3004a03cc26c854718be07fc0f982c7141e0d8c26380e9879a1baa071c02501e61364013804101bf221c8ca40d780b2073475289a280bb009407984050f1e268a02cc0d70976037c6de8113004e006c07980e300ba19b407480591346317c5f381a5022b08042ea40e98dd6009202cc4bb01be36f402c8113004e006c03880490156117401940e396b6009c1c3912081bf00940138113003603cc06f84d919820e2c1118c5f16b622dc07140df87160ee419186950c62009411180f701ae26fc1bb40d7804e044c00d821a80cb1e3c6de8bcf0f650166089805903d2454438580270036283c089805922a22aea031c2050f5d0166013855d00ca4544089801b0a8e0d8c02c80491346078410d8c5f098e13e427983c280b3009c089801b06c60094111854700c601640c186ea80c7009c089801b06c6009402080f30a8e136462f84a909f2137c443819d06b9016601280f700c60e2c4cc402781ae015c17f84bb00ce19b40138ed7049207ec0fe8142804f035c17f8067004e044c02080590e16099c71682e281af03a406b83230d1e17e406f8d91079a010403880f302de25ea06fc0e906461a3c2fc8071022a037c0cb411581d20c8c34785f900e203cc6c888fa81bf045407483230d1e19bc02080f3023a29f48ce80df14f5047619186990c42380208ac0e906461a3c2fc807101e6364438d40e981e61d440798a4501ae0c8c34a8661004a037c521857f099a28ca06fc1130e16009c270852281af009c08983230d1a32b407980d70846037c752870b0a4603a487584e1148503a601380df022a044c191811d1d4a1c2c291845f0d1e19bc306821109660de420e810f1c4e03a208ec04101e604540388a71012a1bf47b1812e822b03cc0388115012a3e2c790812e822b0c8c34785f9008201c40798115023a36444bd411d822a035c21183230d1a32b47934115808203cc48c82ff1d56037c08983230d2a162401280f3022a291c0d48a591485045603384bb05fe015c14a8055047a055206fc0f3004a01c406c8ad308163c8452240d781ae009c191868f0c1a01c40798419023a043c0d982611956105c1bc811501be0c8c347866f01e605147cf8a44828b044c08a8b8d004e04740d982610832043c06f83230d1a32b4347866f0562010407983230d321884347860d0bf201c453e80d915a6251c4338d871c4e089480040d781ae045608a8469023904563cc811281af0c8c3468cad008203cc06b814481bf044c07987b30e162b9403889a9004e0c8c347860d083206fc521810f04c244944a240d782260c8c34a8631004a10141b783b90a8e0f6c1b18355190a12a425b8dbd0e160dcc01d802720ae148c20b8115037e00840dc838115ee080a013c1130a4a15142a1821b01be009c0b983230d1a32b402080f30846343c0a2811306461a3432286950cc200941aa847f07da075406b82e0804f01040798a6700da2b0c265802682e705cc0898545043631720b9c0df02261514038841b019e00ca06fc0df096e044c3348543004a033c1e682a100921baa013c0271465051653d81af15a1037e08985450436150c50f40c581be0312074c3230d1a32b4020807101e625ec074896c823301c407980d91ec22912020c04102f2046403880f3006e43bc0c6404180e205e4191868f0bf205140b980411b220362020c32300e21a3c2fc8041032f3644047414586461a3465686950b1203cc0978a450b4a291a08cc17906461a3c08c80710bf2107c06e411980e2044c191868f023205e43468cad0cde17e407988e7111222b46c3831503822384472411982f203cc08c8f611ce104660bc83230d1a32b434a8589028a01c408c815082f3044c69f81791b2604340388ea5001905e669f82c8828b044c17b829100e20c8c347860d032e356c0a281c1033612ec6ea8243041e099c34383031bd206640bc419b832e356c001829100e203cc4ca819b012905160cb8d5b06461a3c2fc8003052201c407981450332361c4ca819b9c3a0c0c8678cae8333065c001829101e628cc70e8303219e384a0cbc00300e203cc0c881c1009a1d44833871a83230a4403886dd0019063642d81d910cd062e2b980e6830f23ac20f8ad8830713e4254416f860e) (q (ReplayFast.packedGroup 6 0x47c22f81ab023104ae00d80f303a23a340e54029805223aa082c111020a01c40d282d5034104660a78eb9034104560db80d71d0a06ca087cafb16f2018c5ba410d80d234fc0034027804e023a080cd910225039e3078e8481c700dc011406ba09623a41ea402d99e2008c0168cc11626317c7738852805b31640168b1300b2317a016cc5919e2008c02480ab005a317c22b893501320fcc625402d98b200b4625809918bd00b61b1835f1bd6318c03b8475076a316462f845700b22c4c0248361021203dc0ca800100d63ec45be88e907c2376461f4027804e00b2012c3710049037e1a8802481a30d4c01240c18776009204cc367004901961b4802480c70dac012403d807a009202ec3bd004901661b6802480a3101c012404d86aa0092021c3ff004900de0388036801b010c0d08223001a001a021c013003602cc003403f804e088c016c18d0342004c0f4803f005a054201fc1a1007e065c00d80911a46001a01fc17f060e144c2d6402d804a0ef4276867d0cde468c00d400d811e1e6c0204007801a001c0d184b7008600b4038803f1c85001e00d800d01be014402e8007002601c403282ab1d96406c0e0819b0a62043c4a08059060e0644071400d803601c4016800d096e390c021803f8946026459482950601003675280070046014401f8111037235bc0748071001a060201fc013007e14c4026403f807e01c47528007004601440d981af19ee00340a5404d8982030201fc0130982014481a80c0800f00940288043005a3a9489d912113461a241af80c7070e0e0c6c9879d009a0c843488007173200b40638ea51346010c34491210706364c028913b06be009402680071de6006c0098439038e01740d1803f00c50306231846d1dba196c1bc8cad1c82105a031c53108c611b47a98b1d1282196c1df8259195a1594095842080a34724016404f809e01445a18225169901460288ae2808700b48e4811f005a14bc00d804322763ab42b98f6d084610bc03184bd15ee039a031c5650d4a4164009404381a2009408f801b00c60d8c00980c106aa035c02181b281a3009408f81b906aa0d8c060c1d309ba0342031c025023e00b48e4852f00c606cc1aa80c10222040400d40d18952322a060c0130976047c7a5801b097a135c8ec4063802600b408f806300363db421190591f81018e009802d097633b48e48025023e44841bc8f9f1a8a19c408283070cbe15fc0a5404d86421a44450402d83ba006c03881e5022a0344016804d03b207147a781c90ce2047c2a18daf00c623840fa8d670025018e0eb80c12159013608a80d100e20794752804d03ae030480a402d8036077408a80d100e20794031811f171a07241b181c503b20464403810d095200b4625411983ba075c1758012822b01c40f28533062205ea087c533028d03460688118821b047c0fa8025083e06c4080c01309ae0402068c41f00b103361b28b8707c23212065c0a50231014e15582a90219013e5e88b31044e2f6a00ac01509bd010603382ff04da163c02b8013003612e4020804f00a61a4409781b301960632027c06700ae0bfc0098053025e06cc82c86a512c2013c0ea40cb9b121a9c3558621065e39f47a7405380ce015c17f8339012a06bc183829d08d646ac13981630d4a183409b40418b1e015c0cb81a9035a020421280410d223aec3528fbf023e019c02b82ff009f0554344823c80830aac6c480cd0d4e083c30c82a28027010400982ff00a6060c03880d908520452009c04f02fa006c029818302e6066408a8307238e047c065817900e21a2406c89a30026008a065c053033204540208183060e107c0ba80db02e214c46b7802301a205ec06c404f80a6060c08a804f033201c406c83350d56032c1e6857318a21172065c04100a6060c0ba80cb235605e40018170809f014c0c18115060e013c02040cb82ea014c0c186930846106408a810f0195013e16a84f68037006c02740f9803603e20afc01b02bd07ee00d8bbc807f006c01f40238036008a082c01b0209016e00d805a816f006c05b40c1803603020fac01b05b102e600d80b8805b006c01641f380360a3208fc01b023d07a600d909883cf006c81c41e580363f320eec01b1c21076600d82e683af006c7ea41d58036420a0c0c01b0301005600d801483a7006c57941d18036175a0e7c01b0565072e00d872c838f006c37241c380361eb20dfc01b0f9106ee00d876e8373006c56741b7803627d20d9c01b146d06c600d8abe835f006c4ce41ad803628820d4c01b14f1069600d8a8a8347006c479419b803621fa0ccc01b11e1065e00d8982831b006c4b9418380362a220bec01b15e905e600d8a1082eb006c570417380361f1a0b8c01b159905be00d89da829f006c4aa41458036250a0a1c01b1249047600d87008233006c4ff41158036294a089c01b1239044600d8a54821b006c4e540f380361d62074c01b1425038e00d88c281bf006c45a40d7803624e2047c01b11fd019600d889080bb006c46c40598036228a029c01b14a6014c00d80411706015c42a8acd15c2201c57a87c7019e008c01287331ade07445088689023d014e00d85191b36010600d895314a601c406c8bc9009d009e09d81a08037009c0298059096e006c020807100ca0174101820909fe459a02ec113011e0c8c34a8631004a) (ReplayFast.packedGroup 6 0x15bc732802d00223e040b590f9083a00e4818845d1d0602fc47a402d9d4a14c401b8423005900de0468006805b001c4d1856f04fe159467c86a50d520ee432e858908ba195c22a900709de042c216808b04e6077c10181c1039a11cc47d402b8a5e14c4036402980d2001a013c09513fa029456a40238f12105a010c153064d006e5848c3b00c60d8c61b4015824e0672009c4a5000d003625380068013001c00480bf1bca0bec7c090f88013001c2b78cb2800f001c006801500110036009800d002a00b400d8029000601c40d7806103d2009c298811f006e3bfa006c015001a01c401080290006065c0d7818d012a07a48d5842500861a94353860d0c920f9c83c400d81a6003200ac029002a0aec00d80130046010405981048047006c23182bb0042000c01581b30226057c09781fb00863b2c238835907cd0056011803f002a006c001830700a6035c298803d04e6004c02a8941029d01560c590591199014e00d81c500a9008e01f81130046005400d811101f201fa011c4b700463bcc2b98132804712dc0678023000606cc02880210cda311a01fc01b007e1e6c033403f802a006c1558297038200fa00ac11b003600a40298057002a01740824057803600a40d68bc90285014e01481ad0556000c0408021003606a433c842500a6050c0e282bd0bfa17dc32a86451d2e11c2029c2bb005242ec02085788043016c0038053004200a40018ebb019e0ce4302802303760204213804d02de015c08f405b8106016c00181b3009a047a041c00700521a4419080cf000602dc092406782220176059801280b7001c0798a5880af1ccc2a18003003e0ad40f540538036014c01081c51f9e004a02ad0910025014e0148021000602e408980d70a6205ea01ec30d088e020a010c02100e20034047402180e2006c1118021000606bc0c68029032e0c1c013804d023e004c04880378946373a010c18d0052065c1838003035e006c018809508d60a746c4809d02d209d435280d101be0484337863b06f60082016c02900e2065c183818c80573bac19a8662805304340038071005a00ac014801b0026009c01b8111029e03a40f380e6806f014c001801b08c6046c81a846d042a196c6bc811507ae3d4c02d805d0182071416b8ed8805b00a400382f709763a9c033873305220152015c029005606fc016402b8052000c015800300de01f420d81c302ae0f5402e8c56805b000c015c007019e00aa014c4b717be001a010cc770025006631985fe801301c400640038042031400480210006024c086802d11b6150425480711de60cfc8c740038042006403880210052008c01b801b00061a4419080c7026a30ea014c071001200840e0801b08e6198c30082c3004d002601080c5004200a401e800300e20024086801b00b6015c06380a500ba03a202dc14f00ba051202bc09500ba0682004c02100320084001805b00ae036c004405b8006008401e802300520ee400d805b025600b4348832109522f8461d854103ce01646ff8b09040212246cf405b80ba04d40f38be6807b008400c802101c6000c010802309d200a41dc8691064230fc5f084a3007a15cc218845d048a33a445e403d987e008c02d803d0ca208040fc8b530152309a01ecb0901860194043803c80b741c46748b0900ca00f66628c36805301c40108007005200840018057019e00f402d896f070633042d480c919aa105a064c023048a2c0202dc003019e00840148057007a016a061c2452299016e00d869106422f8402d80c903cd00f601184e9096e0f440248bdf0d220c8461f8be11612140427a803d184e080c62084a3036a047c60b8e6f1a8a357a01fcecb002500a606180710042006c0018be50052015c17c805b218e079c0658c39007e07ca065c30301931f64009403f838a00fa061c0030042030a063c09501960512062c057000d030e1908691187102ee5bb8c5501fa03ec5868ce91761024e0678029800e0086001853d004237fc0388d1f00d200a41fd80bb048a035403c808500e6021c02b8733054a012466288db03c612941034029800614f40108dff1a3e0ecc7488ea5094a00a402b873309c2236c0f1837d04ca138a014c53d18a6000c0108dff1d22108c0388d1f00d23bdc22f848d064200a417a819d177e05b40f78166805303742fe85f70caa32b423680928043314c29e8d1f19ae00a414480c7019e14f425d8e931d4e039401081cd037a09241c38e3b0839028602c8b0a805300a429e8ddf11b6156c66b8c531a3e031c7538e930042041c5bd40299bbe14f42ad8cd718a6347c067807100d2000c139887b1fb639b41e4914307ee3c3c1c78379014200a443e80c3083e02540978c1515bd030e44788b3182a23ba014c0c309820364014841f025224fc4fd8de714e9030e2778edb0cfa19747918186814324440628c6d18ea026463d4019819e001a001c07100320534050800318a601a48a98dde800700640a680a100060324034854511b60084385849b03c203ac0768de3064a098c48d40198a8a000c00d800701920464009846301861c2c77586630c021b5408f806100320402061c11d1d72072a030c013011e06340cb81cf01860182095c1451d2a025208cc007000604ac08c8ee10e662f0420b41198006001c17c812b0192006c2a284230042431c38586890a46))) (q (q (ReplayFast.packedGroup 6 0x1c0458009002a005a000c009002e02d4003800101160052000c2730012005c00381f70022100c1c880050012005c00385a91e8637cc580803722262bf4005801b021e000404b8149001e097408b81771b8100460048017006e444c0058005010a1164211885701362c0400d810f00020b3c63f88188017002400b8007002216a4014800b006e000c0168df30026282c4f9801913f9004e0048017000e16a4852830b00250066021804d188d004e002800718762eb402f8c3d08862af2008c00b006e001c0388085002226cc4498a0a802302140048017006e1334889808b001600140038459078e004450280a713e63a54026890d188e014440e88570716011c0ff82010482058403d4011810a1334005800700e200440268893133500460048017006e13348898005175e311c00880f701fe33045854011800e01c40098011019e00ac4474013810a224c005c009002e001401b800700e2012c020805500160214266911300d20134623805100ae116442b803b1a120064012400b800e00dc0258009002e16a401e8003005a01a4852804d0b01002600180090772001401b800700e202941b180130016026402c844b18962c2c10081f918520004017801f00f6153462481410046153c6b48c4c804713ac0138122803f00e4034400b800a00dc1b18013013e00241dc8007188e00c41ca802318be08040ff81f9185a2f9c1e18001034e234c02480f7040a002c6b481db187641ec60e813f1a79002e04383b70a9e03d462e8c3b16f20f940704009815200dc001800b03f2000400481ff0402001c1dc800506c6004c00f809909ba0f0a00fc09f005e0b346148be304a208cc2ee85db16aa0e1c6218393022e04f40838b748017008c1b180a1188d0026001809d006e01c4019807d0dae0022002c0050016027400f402381320194587400b8016000c00280370a9e33a4065801a803f024c06780ba8017002c00f8059006e00b46748b0a803f001400ec023002d002e01b802d188d001679e8005006e005c085800980122c3c0328cc5188d002602c8099198a2c2a002c003003a00dc0038071000a017405c8085013a030400580b1015600240f6894f040500160028085031e00d40988e83083900160038005001601bc3994005a0da03240028418803b001c0388f57003a0e240638090803b001c7ab84bb017e024200ac5a9214a0f541d28416801b01d403b806b015e02b4005808d001a4222009cbb301322eba005c06b00e20204067801d000601ac0578015014a01c4019807706be004c039801f01de028c0568075086e13943408165043a002c0ff80950196013c059409580be2cbc5dc893280170254005805f177224cc0f88b2e8017002c062409582b602dc06180cd18150206023911680d701ac00e870b0106078404a82e280d7005403583cf014901ae039801500063d0c00f80f500ee01ac6628081070602f2040c07300ee000c21b841680d7000c03b835f00250056038801500d6064c88b406b800601dc8368ee4802b01dc001818f031241b400a841880270204009849c805300a403540cb8052182a064c02918e5031e014833e812f00a404b40c580521412061c02911890306014825e800f1df400340bb8052067a01ac029006902e60148fae816f00a448140b380522402054d14b000d02966f28006813b413c00340958052378a049c02920e102467b88006811f3994003408d9a06001a045ccf1000d02162b78006810714fc00340818a76001a03fc02914e501e60148a8280d300a4040406780520c92030c02906410176014819c80b700a441b4057805220f202ac0291301014e0148838809700a454240418052276201fc555000d00f60148a76802b00a400a40398052010c04a8a7714e2274453991cd0a66130c154846107ba36fa010cc7f00d9005e0038cd7005a315401c8c4500c62c3462c8201185600f40fc81ff070e00045f28c4f002e0084119803f187209c41348c5b183612ac23b916c8043311462a8063161a00e462c81f903fe2f941c38c4f002e021400081a7040a080461582cd02162ec4010800301e9008604e800116ee1fc409e82710096316a00bc02918aa018c586803900820b3400b810900421fc200bc02900820b341cd8c5518b2018c5868201185600041288039002e2ec404e810716ee1fc41f18f25064e05645cf40418052315462c8063161a0804615800104a200e411985dd007e30e40858bb1013a08dc09c8324807f094401f809d02162ec201fcd470bba0e6c11b812d027e2ddc0848bb0807b001c62a8c5900c62c342538c5904022d6461581ff17ca07e400081a70bb61b0c26e8c5a8073001c62a8037007231140318b0d18b21944024820116b21df40fc81ff11a630ac0008be50a3a316a01cc02d006f335c00340178176000c00b850d1761005e00b80371619005e003807102062ec407b8c5501f62ddc001801701e2379403c8032806f03fc62a4023810e01dc04483a9004500b600183628057001c0ae856f0056129c22d402b800e00a40ae856f00062454732802b0102266c036899512b20c2c8e3402b800e00a4001815d122a00ac2b7802d130225f44bd84c3009a118423d91cd0cbe108c33f8f66805b001c0ae856f122a3994001802b005a029c4d989ad009a11844f88fd91ed100b609d800702ba) (ReplayFast.packedGroup 3 0x16a40008069006e444c0058071009a130c008800f015e0f541d5801f190d00460038009002e0044002c0150012021401f85250002002c00280370026417c03c40158012002c0028c7f0027108c6b5400f800201a40058009000a00dc7a18b0100a6016c02684610986280c276400180c2000c0048017001e00dc8898005000201ec83d800b0026108c02288df07c60082009c009002e003c0578005000e35ac00e83d4802316a46f9400f8012005c0028007001e215c7a185a9010a0612007c001001603c4002907b0012005c01b911300f6018c580800f07c6237457c400f80da3b4442840018012005c05a80010402)) (q (ReplayFast.packedGroup 1 0x1c401985a90106268c00681e1056a0f54171808900cd000600180010012005c01b800700d200142d490a5001601fc0218b808017002400b8007000a) (ReplayFast.packedGroup 0 0x6000404e8007011e002400b855b1d4e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24628 : (runProg 6 (evenMask 217) (s24628,get4 s24628 0) p24628).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h63 h64 h84 h92 h93 h102 h106 h108 h109 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u98 := (R (R (R (R u106 (R Z2183 u105 105) 106) u108 108) u110 110) u122 122)
  have u74 := (R (R (R (R u106 (R Z2185 u105 105) 106) u108 108) u110 110) u122 122)
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z440 74)
  have u34 := (R u98 Z1712 98)
  have u97 := (R u106 (R u102 (R u98 Z1743 98) 102) 106)
  have u100 := (R u106 (R u102 (R u98 Z1749 98) 102) 106)
  have u114 := (R u106 (R u102 (R u98 Z1755 98) 102) 106)
  have good : Claims4 f s24628 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4792,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1015 84),(R Z5494 u114 114),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z2248,(R (R Z7596 u28 28) u92 92),Z2248,Z2248⟩,Z3570⟩,⟨⟨(R u71 Z328 71),(R Z4938 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1205 u20 20),(R Z5641 u114 114),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2638 u52 52),(R Z7825 u52 52),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3829⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R Z5208 u93 93),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨(R Z1547 u93 93),(R (R Z6783 u28 28) u92 92),(R Z1547 u93 93),(R Z1547 u93 93)⟩,Z2923,Z4248⟩,⟨⟨Z788,Z5349,Z788,Z788⟩,⟨(R u109 (R u102 Z1899 102) 109),(R Z7261 u108 108),(R u109 (R u102 Z1899 102) 109),(R u109 (R u102 Z1899 102) 109)⟩,Z3321,(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4813 u93 93),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5519 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u46 (R (R (R Z2370 u38 38) u42 42) u45 45) 46),(R Z7658 u52 52),(R u46 (R (R (R Z2370 u38 38) u42 42) u45 45) 46),(R u46 (R (R (R Z2370 u38 38) u42 42) u45 45) 46)⟩,Z3619⟩,⟨⟨(R u7 Z344 7),Z4963,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1227 84),(R Z5691 u100 100),(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2697,Z3880⟩,⟨⟨(R u46 Z661 46),Z5238,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z6879 u52 52) u108 108),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R u121 Z2962 121),(R Z4298 u117 117)⟩,⟨⟨Z809,Z5398,Z809,Z809⟩,⟨(R u7 Z1996 7),(R (R (R Z7358 u28 28) u92 92) u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3375,(R Z4652 u114 114)⟩⟩,⟨⟨⟨Z163,(R Z4840 u100 100),Z163,Z163⟩,⟨Z1123,(R Z5570 u93 93),Z1123,Z1123⟩,⟨Z2459,(R (R Z7740 u28 28) u92 92),Z2459,Z2459⟩,Z3691⟩,⟨⟨(R u65 Z424 65),Z4988,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R Z5802 u114 114),(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,(R u63 Z2827 63),Z4014⟩,⟨⟨(R u7 Z714 7),Z5295,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1653 u92 92),Z6973,(R Z1653 u92 92),(R Z1653 u92 92)⟩,(R u121 Z3058 121),(R (R Z4373 u93 93) u100 100)⟩,⟨⟨Z864,(R Z5424 u93 93),Z864,Z864⟩,⟨(R Z2052 u38 38),(R Z7479 u108 108),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3437,Z4704⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4886,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u71 Z1158 71),(R Z5595 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2509 57),(R (R (R Z7765 u28 28) u92 92) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3780⟩,⟨⟨Z518,Z5039,Z518,Z518⟩,⟨(R Z1388 u92 92),(R Z5848 u117 117),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R Z2874 u117 117),(R Z4100 u114 114)⟩,⟨⟨(R u71 Z751 71),(R Z5323 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1814 u97 97) u100 100),Z7008,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z4434⟩,⟨⟨(R u84 Z945 84),(R (R Z5448 u100 100) u114 114),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2196,(R (R Z7522 u28 28) u92 92),Z2196,Z2196⟩,Z3505,Z4769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4796,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z5499 u117 117),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z2252,(R Z7629 u108 108),Z2252,Z2252⟩,Z3579⟩,⟨⟨(R u71 Z332 71),(R Z4946 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1212,(R Z5648 u117 117),Z1212,Z1212⟩,⟨Z2645,(R Z7830 u52 52),Z2645,Z2645⟩,Z3835⟩,⟨⟨Z577,Z5217,Z577,Z577⟩,⟨Z1558,(R (R Z6839 u28 28) u92 92),Z1558,Z1558⟩,Z2927,Z4263⟩,⟨⟨Z795,(R (R Z5357 u100 100) u114 114),Z795,Z795⟩,⟨(R u102 (R u98 Z1962 98) 102),Z7277,(R u102 (R u98 Z1962 98) 102),(R u102 (R u98 Z1962 98) 102)⟩,Z3335,(R Z4506 u100 100)⟩⟩,⟨⟨⟨Z88,(R (R Z4820 u93 93) u114 114),Z88,Z88⟩,⟨Z1082,(R (R Z5527 u93 93) u100 100),Z1082,Z1082⟩,⟨(R Z2423 u45 45),(R (R Z7690 u28 28) u92 92),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3645⟩,⟨⟨(R u71 Z364 71),(R Z4970 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1239 57),(R (R Z5696 u100 100) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2713 u100 100) u114 114),Z3884⟩,⟨⟨Z680,(R (R Z5252 u100 100) u114 114),Z680,Z680⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6928 u108 108),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R u57 Z3020 57),Z4306⟩,⟨⟨(R u1 Z817 1),(R Z5403 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2012 71),(R (R Z7413 u28 28) u92 92),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3384,Z4663⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R (R Z4845 u100 100) u117 117),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z1127,(R (R Z5575 u93 93) u114 114),Z1127,Z1127⟩,⟨(R u46 Z2469 46),(R (R Z7751 u28 28) u92 92),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3719⟩,⟨⟨(R u106 (R u74 Z473 74) 106),(R (R Z4996 u100 100) u114 114),(R u106 (R u74 Z473 74) 106),(R u106 (R u74 Z473 74) 106)⟩,⟨(R u74 Z1331 74),(R Z5807 u117 117),(R u74 Z1331 74),(R u74 Z1331 74)⟩,(R u63 Z2834 63),Z4030⟩,⟨⟨(R u7 Z722 7),(R Z5300 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1657 u92 92),(R (R Z6982 u28 28) u92 92),(R Z1657 u92 92),(R Z1657 u92 92)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4393 u93 93)⟩,⟨⟨(R Z886 u20 20),(R Z5428 u93 93),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u102 Z2059 102),(R Z7486 u52 52),(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3454,Z4724⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4891 u114 114),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u71 Z1169 71),Z5620,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2548 121),Z7779,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3787⟩,⟨⟨Z535,(R Z5045 u114 114),Z535,Z535⟩,⟨(R Z1392 u92 92),(R Z5855 u114 114),(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2878,Z4115⟩,⟨⟨Z768,(R Z5331 u93 93),Z768,Z768⟩,⟨Z1825,(R Z7036 u52 52),Z1825,Z1825⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4448 u114 114)⟩,⟨⟨(R u84 Z952 84),(R Z5452 u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2212,(R (R (R Z7529 u28 28) u52 52) u92 92),Z2212,Z2212⟩,Z3528,Z4775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4801 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1032,(R Z5504 u117 117),Z1032,Z1032⟩,⟨Z2262,Z7636,Z2262,Z2262⟩,Z3594⟩,⟨⟨(R u7 Z336 7),Z4950,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1219 84),(R Z5675 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2655,(R (R Z7844 u52 52) u108 108),Z2655,Z2655⟩,Z3860⟩,⟨⟨Z620,(R Z5222 u93 93),Z620,Z620⟩,⟨(R u63 Z1566 63),(R (R Z6845 u28 28) u92 92),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u57 Z2939 57),Z4285⟩,⟨⟨Z800,(R Z5361 u100 100),Z800,Z800⟩,⟨Z1977,(R (R Z7288 u52 52) u108 108),Z1977,Z1977⟩,Z3351,Z4601⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4824 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5552 u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2434,(R (R Z7696 u28 28) u92 92),Z2434,Z2434⟩,Z3656⟩,⟨⟨(R u71 Z368 71),(R (R Z4975 u93 93) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1270 121),(R (R Z5702 u100 100) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2743 u54 54) u61 61),Z3985⟩,⟨⟨(R u74 Z690 74),(R Z5256 u100 100),(R u74 Z690 74),(R u74 Z690 74)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6952,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u63 (R u57 Z3030 57) 63),Z4319⟩,⟨⟨(R u65 Z845 65),(R Z5408 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2019 71),(R (R Z7448 u28 28) u92 92),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3390,(R Z4675 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4870 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5581 u93 93) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2489,(R (R (R Z7755 u28 28) u92 92) u108 108),Z2489,Z2489⟩,Z3742⟩,⟨⟨(R u106 (R u74 Z482 74) 106),(R Z5000 u100 100),(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨(R Z1362 u28 28),(R Z5838 u114 114),(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R u63 Z2840 63),Z4039⟩,⟨⟨(R u71 Z736 71),Z5305,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1767,(R Z6990 u52 52),Z1767,Z1767⟩,(R (R Z3118 u108 108) u122 122),(R (R Z4400 u93 93) u114 114)⟩,⟨⟨(R u84 Z901 84),Z5436,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u102 Z2072 102),Z7505,(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3472,Z4738⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4896,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R Z5632 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R Z7787 u108 108),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,Z3805⟩,⟨⟨Z543,(R Z5052 u117 117),Z543,Z543⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5864 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4199 u93 93)⟩,⟨⟨Z774,(R (R Z5336 u93 93) u117 117),Z774,Z774⟩,⟨(R (R Z1841 u34 34) u52 52),(R (R Z7238 u28 28) u92 92),(R (R Z1841 u34 34) u52 52),(R (R Z1841 u34 34) u52 52)⟩,(R u126 Z3303 126),(R Z4477 u100 100)⟩,⟨⟨(R u84 Z999 84),(R Z5477 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2232,(R (R Z7578 u28 28) u92 92),Z2232,Z2232⟩,Z3546,(R Z4780 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4808,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1070 u93 93),(R Z5514 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R Z7645 u28 28) u92 92),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,Z3614⟩,⟨⟨(R u7 Z340 7),Z4959,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1223,(R (R Z5687 u100 100) u114 114),Z1223,Z1223⟩,⟨Z2661,(R (R Z7851 u52 52) u108 108),Z2661,Z2661⟩,Z3864⟩,⟨⟨(R Z646 u93 93),(R (R Z5229 u93 93) u114 114),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1574,Z6866,Z1574,Z1574⟩,(R u57 Z2947 57),(R Z4291 u114 114)⟩,⟨⟨Z805,(R Z5386 u117 117),Z805,Z805⟩,⟨(R u7 Z1987 7),(R (R Z7353 u28 28) u92 92),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3357,(R Z4608 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4833,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,(R (R Z5566 u93 93) u114 114),Z1108,Z1108⟩,⟨Z2454,(R (R Z7736 u28 28) u92 92),Z2454,Z2454⟩,Z3668⟩,⟨⟨(R u1 Z398 1),Z4982,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1282 u93 93),Z5797,(R Z1282 u93 93),(R Z1282 u93 93)⟩,(R u126 Z2813 126),(R Z3994 u93 93)⟩,⟨⟨Z705,Z5283,Z705,Z705⟩,⟨Z1641,Z6962,Z1641,Z1641⟩,(R u57 Z3034 57),(R Z4346 u114 114)⟩,⟨⟨(R u65 Z853 65),(R Z5413 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2030,Z7456,Z2030,Z2030⟩,Z3427,(R Z4683 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4874,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5591 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R (R Z7761 u28 28) u52 52) u92 92),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3763⟩,⟨⟨Z497,Z5027,Z497,Z497⟩,⟨(R Z1366 u28 28),(R Z5843 u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,Z2857,(R Z4067 u93 93)⟩,⟨⟨(R u71 Z745 71),Z5318,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1788,(R (R Z6996 u28 28) u92 92),Z1788,Z1788⟩,(R (R (R Z3123 u92 92) u108 108) u122 122),(R Z4416 u93 93)⟩,⟨⟨(R Z938 u20 20),Z5440,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u57 Z2099 57),Z7513,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3498,(R Z4747 u117 117)⟩⟩,⟨⟨⟨(R u71 Z324 71),Z4928,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1197,Z5636,Z1197,Z1197⟩,⟨Z2633,(R (R Z7792 u52 52) u108 108),Z2633,Z2633⟩,Z3824⟩,⟨⟨Z551,Z5201,Z551,Z551⟩,⟨(R u126 Z1542 126),Z6749,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2916,(R Z4231 u114 114)⟩,⟨⟨Z780,Z5345,Z780,Z780⟩,⟨Z1871,(R (R (R Z7253 u28 28) u92 92) u108 108),Z1871,Z1871⟩,(R Z3315 u127 127),(R Z4486 u100 100)⟩,⟨⟨(R u84 Z1006 84),Z5489,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R Z2237 u105 105) u108 108),(R (R Z7592 u28 28) u92 92),(R (R Z2237 u105 105) u108 108),(R (R Z2237 u105 105) u108 108)⟩,Z3564,(R Z4785 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4793 u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5495 u114 114) u117 117),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z2249,(R Z7603 u52 52),Z2249,Z2249⟩,Z3572⟩,⟨⟨(R u71 Z329 71),Z4939,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1207 u20 20),(R Z5643 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2640,Z7826,Z2640,Z2640⟩,Z3830⟩,⟨⟨(R Z571 u28 28),Z5209,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1553,(R (R Z6808 u28 28) u92 92),Z1553,Z1553⟩,Z2924,Z4255⟩,⟨⟨Z790,Z5350,Z790,Z790⟩,⟨(R u102 (R u98 Z1951 98) 102),Z7262,(R u102 (R u98 Z1951 98) 102),(R u102 (R u98 Z1951 98) 102)⟩,Z3326,(R (R Z4498 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4814 u93 93) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1076,(R (R Z5523 u93 93) u100 100),Z1076,Z1076⟩,⟨Z2401,Z7659,Z2401,Z2401⟩,Z3620⟩,⟨⟨(R u71 Z361 71),Z4964,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1228,(R (R Z5693 u100 100) u114 114),Z1228,Z1228⟩,(R u84 Z2699 84),Z3881⟩,⟨⟨(R u46 Z667 46),(R Z5241 u114 114),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z6913 u108 108),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z4299 u117 117)⟩,⟨⟨Z810,(R Z5399 u117 117),Z810,Z810⟩,⟨(R u7 Z1997 7),(R (R (R Z7360 u28 28) u52 52) u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3376,Z4654⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4842 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1124,(R (R Z5572 u93 93) u114 114),Z1124,Z1124⟩,⟨Z2461,(R (R Z7748 u28 28) u92 92),Z2461,Z2461⟩,Z3696⟩,⟨⟨(R u65 Z427 65),Z4989,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R Z5803 u114 114) u117 117),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,(R u63 Z2830 63),Z4022⟩,⟨⟨(R u7 Z716 7),Z5296,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1654 u92 92),Z6975,(R Z1654 u92 92),(R Z1654 u92 92)⟩,(R u121 Z3059 121),(R (R Z4374 u93 93) u100 100)⟩,⟨⟨Z873,(R (R Z5425 u93 93) u114 114),Z873,Z873⟩,⟨(R Z2054 u38 38),(R Z7481 u52 52),(R Z2054 u38 38),(R Z2054 u38 38)⟩,Z3441,(R Z4711 u117 117)⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4887,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1163 71),(R Z5596 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2512 57),(R (R (R Z7766 u28 28) u52 52) u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3783⟩,⟨⟨Z522,Z5040,Z522,Z522⟩,⟨(R Z1389 u92 92),Z5850,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R (R Z2875 u117 117) u127 127),(R Z4107 u117 117)⟩,⟨⟨Z758,Z5324,Z758,Z758⟩,⟨(R (R Z1815 u97 97) u100 100),Z7019,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R u63 Z3231 63),Z4435⟩,⟨⟨(R u84 Z947 84),(R Z5449 u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2198,(R (R Z7524 u28 28) u92 92),Z2198,Z2198⟩,Z3506,(R Z4770 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4797,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5500,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z2259,(R Z7630 u52 52),Z2259,Z2259⟩,Z3589⟩,⟨⟨(R u71 Z333 71),Z4947,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1213 84),Z5650,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2647,(R Z7832 u52 52),Z2647,Z2647⟩,Z3854⟩,⟨⟨(R u74 Z583 74),(R Z5218 u117 117),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R u63 Z1560 63),(R (R Z6841 u28 28) u92 92),(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2928,(R Z4266 u100 100)⟩,⟨⟨Z796,(R Z5358 u100 100),Z796,Z796⟩,⟨(R u102 (R u98 Z1963 98) 102),(R Z7283 u108 108),(R u102 (R u98 Z1963 98) 102),(R u102 (R u98 Z1963 98) 102)⟩,Z3337,(R Z4508 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4821 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R (R (R Z5528 u93 93) u100 100) u117 117),Z1088,Z1088⟩,⟨(R u109 Z2428 109),(R (R Z7692 u28 28) u92 92),(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3647⟩,⟨⟨(R u71 Z365 71),(R Z4972 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1242 57),(R (R Z5698 u100 100) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2735,Z3886⟩,⟨⟨(R u74 Z683 74),(R Z5253 u100 100),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1606,(R (R Z6936 u28 28) u92 92),Z1606,Z1606⟩,(R u57 Z3021 57),Z4307⟩,⟨⟨(R u1 Z823 1),(R (R Z5404 u114 114) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2013 71),(R (R Z7434 u28 28) u92 92),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3385,Z4666⟩⟩,⟨⟨⟨Z194,(R Z4846 u100 100),Z194,Z194⟩,⟨Z1128,(R (R Z5577 u93 93) u117 117),Z1128,Z1128⟩,⟨Z2472,(R (R (R Z7752 u28 28) u52 52) u92 92),Z2472,Z2472⟩,Z3725⟩,⟨⟨(R u106 (R u74 Z476 74) 106),(R Z4997 u100 100),(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨(R (R Z1336 u92 92) u122 122),Z5808,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,(R u63 Z2836 63),(R Z4033 u117 117)⟩,⟨⟨(R u7 Z723 7),(R Z5301 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1658 u92 92),Z6983,(R Z1658 u92 92),(R Z1658 u92 92)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4395 u93 93)⟩,⟨⟨(R Z887 u20 20),(R Z5429 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2064,(R (R Z7491 u28 28) u92 92),Z2064,Z2064⟩,Z3469,Z4734⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4892 u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1171 71),(R Z5621 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2556 u97 97) u114 114) u117 117),(R Z7780 u52 52),(R (R (R Z2556 u97 97) u114 114) u117 117),(R (R (R Z2556 u97 97) u114 114) u117 117)⟩,Z3789⟩,⟨⟨Z538,(R Z5047 u117 117),Z538,Z538⟩,⟨Z1461,(R (R Z5857 u114 114) u117 117),Z1461,Z1461⟩,Z2888,Z4116⟩,⟨⟨Z770,(R Z5333 u93 93),Z770,Z770⟩,⟨Z1827,(R Z7184 u108 108),Z1827,Z1827⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4455 u117 117)⟩,⟨⟨Z958,Z5474,Z958,Z958⟩,⟨Z2213,(R Z7563 u108 108),Z2213,Z2213⟩,Z3531,Z4777⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4804,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1038,Z5506,Z1038,Z1038⟩,⟨(R Z2264 u42 42),(R Z7639 u108 108),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3596⟩,⟨⟨(R u7 Z337 7),(R Z4952 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1220 84),(R (R Z5676 u100 100) u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2657,(R Z7845 u108 108),Z2657,Z2657⟩,Z3861⟩,⟨⟨(R Z621 u45 45),(R (R Z5223 u93 93) u100 100),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u63 Z1568 63),(R (R (R Z6846 u28 28) u52 52) u92 92),(R u63 Z1568 63),(R u63 Z1568 63)⟩,(R u57 Z2941 57),Z4286⟩,⟨⟨Z802,Z5383,Z802,Z802⟩,⟨(R u7 Z1981 7),(R (R Z7322 u28 28) u92 92),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3352,Z4602⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4826 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,(R (R Z5553 u93 93) u114 114),Z1103,Z1103⟩,⟨(R u109 Z2438 109),(R (R Z7728 u52 52) u108 108),(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3658⟩,⟨⟨(R u71 Z369 71),(R Z4976 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1271 121),(R (R Z5703 u100 100) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2744 u54 54) u61 61),Z3986⟩,⟨⟨Z692,Z5278,Z692,Z692⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6955 u108 108),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u63 (R u57 Z3031 57) 63),(R Z4322 u100 100)⟩,⟨⟨(R u65 Z847 65),Z5409,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2021 71),(R (R (R Z7449 u28 28) u92 92) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3422,(R Z4676 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4871,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5582 u93 93) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2500,(R (R (R Z7757 u28 28) u52 52) u92 92),Z2500,Z2500⟩,Z3754⟩,⟨⟨(R u106 (R u74 Z485 74) 106),(R Z5023 u114 114),(R u106 (R u74 Z485 74) 106),(R u106 (R u74 Z485 74) 106)⟩,⟨(R Z1363 u28 28),(R (R Z5839 u114 114) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u63 Z2842 63),Z4042⟩,⟨⟨(R u71 Z739 71),(R Z5308 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1770,(R (R Z6992 u28 28) u92 92),Z1770,Z1770⟩,(R (R Z3119 u92 92) u122 122),(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R (R Z915 u66 66) u114 114),(R Z5437 u114 114),(R (R Z915 u66 66) u114 114),(R (R Z915 u66 66) u114 114)⟩,⟨Z2076,(R Z7508 u108 108),Z2076,Z2076⟩,Z3489,(R Z4739 u100 100)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4899 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,Z5633,Z1182,Z1182⟩,⟨(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),Z7788,(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58)⟩,Z3806⟩,⟨⟨Z544,Z5054,Z544,Z544⟩,⟨(R (R Z1472 u30 30) u61 61),Z5866,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2909,Z4203⟩,⟨⟨Z776,(R Z5338 u93 93),Z776,Z776⟩,⟨(R (R Z1842 u34 34) u52 52),(R (R Z7248 u28 28) u92 92),(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩,(R u126 Z3304 126),(R Z4478 u100 100)⟩,⟨⟨(R u84 Z1000 84),Z5478,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2233,(R (R Z7588 u28 28) u92 92),Z2233,Z2233⟩,Z3547,Z4781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4809 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1072 u117 117),(R (R Z5515 u93 93) u114 114),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R Z7647 u28 28) u92 92),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3615⟩,⟨⟨(R u7 Z341 7),(R Z4960 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1224,(R Z5688 u100 100),Z1224,Z1224⟩,⟨Z2662,(R Z7852 u52 52),Z2662,Z2662⟩,Z3866⟩,⟨⟨Z652,(R (R Z5231 u93 93) u117 117),Z652,Z652⟩,⟨Z1584,(R Z6867 u52 52),Z1584,Z1584⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4292 u114 114)⟩,⟨⟨Z806,Z5387,Z806,Z806⟩,⟨(R u7 Z1990 7),(R (R Z7355 u28 28) u92 92),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3359,Z4610⟩⟩,⟨⟨⟨Z141,(R Z4834 u117 117),Z141,Z141⟩,⟨Z1113,(R Z5567 u93 93),Z1113,Z1113⟩,⟨(R u46 Z2455 46),(R (R (R Z7737 u28 28) u92 92) u108 108),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3670⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4985 u114 114),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1288,(R Z5798 u117 117),Z1288,Z1288⟩,(R u126 (R u102 Z2818 102) 126),(R Z3996 u93 93)⟩,⟨⟨(R u7 Z707 7),(R Z5292 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1642,Z6965,Z1642,Z1642⟩,(R u121 Z3046 121),(R Z4354 u117 117)⟩,⟨⟨(R u65 Z854 65),Z5415,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2036,(R Z7457 u108 108),Z2036,Z2036⟩,Z3428,(R Z4687 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4883 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5592 u100 100) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2504 u110 110),(R (R Z7762 u28 28) u92 92),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3775⟩,⟨⟨Z503,(R Z5036 u114 114),Z503,Z503⟩,⟨Z1379,Z5844,Z1379,Z1379⟩,Z2858,Z4071⟩,⟨⟨(R u71 Z746 71),Z5320,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1790,(R (R (R Z6997 u28 28) u92 92) u108 108),Z1790,Z1790⟩,(R u126 Z3201 126),(R Z4421 u100 100)⟩,⟨⟨(R Z940 u20 20),Z5441,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2189,Z7515,Z2189,Z2189⟩,Z3500,Z4748⟩⟩,⟨⟨⟨(R u71 Z325 71),Z4932,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1198,(R Z5638 u114 114),Z1198,Z1198⟩,⟨(R Z2634 u52 52),(R Z7793 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3826⟩,⟨⟨Z553,(R Z5202 u114 114),Z553,Z553⟩,⟨(R u126 Z1544 126),(R (R Z6754 u28 28) u92 92),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2920,(R Z4239 u117 117)⟩,⟨⟨Z783,(R Z5346 u114 114),Z783,Z783⟩,⟨(R (R Z1893 u38 38) u45 45),(R (R Z7254 u28 28) u92 92),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,Z3318,(R Z4487 u100 100)⟩,⟨⟨(R u84 Z1008 84),(R Z5490 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z2238 u105 105) u108 108),(R (R (R Z7593 u28 28) u92 92) u108 108),(R (R Z2238 u105 105) u108 108),(R (R Z2238 u105 105) u108 108)⟩,Z3566,Z4786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4794,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z5496 u114 114),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z2250,(R Z7623 u108 108),Z2250,Z2250⟩,Z3574⟩,⟨⟨(R u71 Z330 71),(R Z4940 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1209 84),Z5644,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2642,(R (R Z7828 u52 52) u108 108),Z2642,Z2642⟩,Z3832⟩,⟨⟨(R u74 Z573 74),(R Z5210 u100 100),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨Z1554,(R Z6814 u108 108),Z1554,Z1554⟩,Z2925,(R Z4259 u93 93)⟩,⟨⟨Z791,(R Z5354 u100 100),Z791,Z791⟩,⟨(R u102 (R u98 Z1956 98) 102),(R Z7274 u108 108),(R u102 (R u98 Z1956 98) 102),(R u102 (R u98 Z1956 98) 102)⟩,Z3328,(R (R Z4500 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4817 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,(R (R Z5525 u93 93) u100 100),Z1077,Z1077⟩,⟨(R u63 Z2407 63),(R Z7687 u52 52),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3642⟩,⟨⟨(R u71 Z362 71),(R Z4966 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1232,(R (R (R Z5694 u100 100) u114 114) u117 117),Z1232,Z1232⟩,(R u84 Z2701 84),Z3882⟩,⟨⟨(R (R Z673 u10 10) u30 30),Z5245,(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6916,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,Z3018,(R Z4300 u117 117)⟩,⟨⟨Z811,Z5400,Z811,Z811⟩,⟨(R u71 Z2007 71),(R Z7388 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3378,(R Z4658 u117 117)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4843 u100 100) u114 114),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1125,(R (R (R Z5573 u93 93) u114 114) u117 117),Z1125,Z1125⟩,⟨Z2463,(R (R Z7749 u28 28) u92 92),Z2463,Z2463⟩,Z3716⟩,⟨⟨(R u65 Z430 65),(R Z4993 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u74 Z1320 74),(R Z5804 u114 114),(R u74 Z1320 74),(R u74 Z1320 74)⟩,Z2832,Z4024⟩,⟨⟨(R u7 Z719 7),(R Z5298 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1655 u92 92),(R Z6978 u108 108),(R Z1655 u92 92),(R Z1655 u92 92)⟩,(R u121 Z3060 121),(R (R Z4375 u93 93) u100 100)⟩,⟨⟨Z882,(R Z5426 u93 93),Z882,Z882⟩,⟨Z2055,(R Z7483 u108 108),Z2055,Z2055⟩,Z3443,(R Z4715 u117 117)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R Z4889 u114 114),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1165 71),Z5618,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2516 57),(R (R (R Z7768 u28 28) u52 52) u92 92),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3784⟩,⟨⟨Z526,(R Z5042 u114 114),Z526,Z526⟩,⟨(R Z1390 u92 92),(R (R Z5853 u114 114) u117 117),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R Z2876 u127 127),Z4113⟩,⟨⟨Z761,Z5325,Z761,Z761⟩,⟨(R Z1817 u97 97),Z7021,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4443⟩,⟨⟨(R u84 Z948 84),(R (R Z5450 u100 100) u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2207,(R (R Z7526 u28 28) u92 92),Z2207,Z2207⟩,Z3519,Z4771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4799 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5501,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z2260,(R (R Z7633 u28 28) u92 92),Z2260,Z2260⟩,Z3591⟩,⟨⟨Z334,(R Z4948 u117 117),Z334,Z334⟩,⟨(R u84 Z1215 84),(R Z5673 u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2651,(R (R Z7838 u52 52) u108 108),Z2651,Z2651⟩,Z3858⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z5219,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R u63 Z1563 63),(R (R Z6843 u28 28) u92 92),(R u63 Z1563 63),(R u63 Z1563 63)⟩,Z2929,Z4278⟩,⟨⟨Z798,(R (R Z5359 u100 100) u117 117),Z798,Z798⟩,⟨(R u102 (R u98 Z1969 98) 102),Z7284,(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,Z3339,Z4594⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4822 u93 93) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5529 u93 93) u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u109 Z2429 109),(R (R (R Z7693 u28 28) u92 92) u108 108),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3649⟩,⟨⟨(R u71 Z366 71),(R (R Z4973 u93 93) u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),(R Z5699 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2740 u54 54) u61 61),Z3939⟩,⟨⟨(R u74 Z684 74),(R (R Z5254 u100 100) u117 117),(R u74 Z684 74),(R u74 Z684 74)⟩,⟨Z1614,(R (R Z6949 u28 28) u92 92),Z1614,Z1614⟩,(R u57 Z3022 57),Z4308⟩,⟨⟨(R u65 Z840 65),(R Z5405 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2016 71),(R (R Z7444 u28 28) u92 92),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3386,Z4668⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4847 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R Z5578 u93 93),Z1129,Z1129⟩,⟨(R Z2479 u64 64),(R (R Z7753 u28 28) u92 92),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3727⟩,⟨⟨(R u74 Z478 74),(R (R Z4998 u100 100) u117 117),(R u74 Z478 74),(R u74 Z478 74)⟩,⟨Z1341,(R Z5812 u117 117),Z1341,Z1341⟩,Z2838,(R Z4035 u117 117)⟩,⟨⟨(R u7 Z725 7),(R Z5303 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),Z6985,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4396 u93 93)⟩,⟨⟨(R u84 Z891 84),(R Z5431 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u102 Z2070 102),(R (R Z7502 u28 28) u92 92),(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z3470,Z4735⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4894 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),Z5622,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),Z7781,(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58)⟩,Z3801⟩,⟨⟨Z540,Z5049,Z540,Z540⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5858 u114 114) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4191⟩,⟨⟨Z771,(R (R Z5334 u93 93) u114 114),Z771,Z771⟩,⟨Z1836,(R (R Z7192 u28 28) u92 92),Z1836,Z1836⟩,(R u126 Z3301 126),Z4459⟩,⟨⟨Z969,(R Z5475 u114 114),Z969,Z969⟩,⟨Z2214,(R Z7566 u52 52),Z2214,Z2214⟩,Z3534,(R Z4778 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4806,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1044,(R (R Z5509 u93 93) u100 100),Z1044,Z1044⟩,⟨(R u109 Z2336 109),(R Z7641 u52 52),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3610⟩,⟨⟨(R u7 Z338 7),Z4953,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1221 84),(R Z5677 u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2658,(R Z7846 u52 52),Z2658,Z2658⟩,Z3862⟩,⟨⟨(R u109 Z629 109),(R Z5226 u93 93),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u63 Z1569 63),(R Z6852 u108 108),(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R u57 Z2945 57),Z4287⟩,⟨⟨Z803,(R Z5384 u114 114),Z803,Z803⟩,⟨(R u7 Z1984 7),(R (R Z7333 u28 28) u92 92),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3353,Z4604⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4831,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1104,(R Z5554 u93 93),Z1104,Z1104⟩,⟨(R u109 Z2440 109),(R Z7732 u52 52),(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3661⟩,⟨⟨(R u71 Z370 71),(R Z4977 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1276 121),(R Z5705 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2745 u61 61),Z3987⟩,⟨⟨(R u74 Z695 74),(R Z5279 u114 114),(R u74 Z695 74),(R u74 Z695 74)⟩,⟨Z1635,(R Z6957 u52 52),Z1635,Z1635⟩,(R u57 Z3032 57),Z4334⟩,⟨⟨(R u65 Z849 65),Z5410,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2022 71),(R (R (R Z7451 u28 28) u52 52) u92 92),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3424,(R (R Z4678 u114 114) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4872 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5584 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R (R Z7759 u28 28) u92 92) u108 108),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3756⟩,⟨⟨(R u74 (R Z487 u66 66) 74),Z5024,(R u74 (R Z487 u66 66) 74),(R u74 (R Z487 u66 66) 74)⟩,⟨(R Z1364 u28 28),(R Z5840 u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u63 Z2843 63),Z4058⟩,⟨⟨(R u71 Z740 71),Z5310,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1773,(R (R Z6994 u28 28) u92 92),Z1773,Z1773⟩,(R (R (R Z3120 u92 92) u108 108) u122 122),(R Z4411 u93 93)⟩,⟨⟨Z917,Z5438,Z917,Z917⟩,⟨(R Z2081 u100 100),(R Z7510 u52 52),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3491,(R Z4745 u114 114)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4901,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1184,(R Z5634 u117 117),Z1184,Z1184⟩,⟨Z2613,Z7790,Z2613,Z2613⟩,Z3809⟩,⟨⟨Z545,Z5193,Z545,Z545⟩,⟨(R u126 Z1539 126),(R Z5869 u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2910,(R Z4206 u100 100)⟩,⟨⟨Z777,(R Z5340 u100 100),Z777,Z777⟩,⟨(R Z1843 u52 52),(R (R Z7250 u28 28) u92 92),(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u126 Z3305 126),(R Z4479 u100 100)⟩,⟨⟨(R u84 Z1002 84),Z5479,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2234,(R (R Z7590 u28 28) u92 92),Z2234,Z2234⟩,Z3550,Z4782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4810,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5516 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R Z7648 u28 28) u92 92) u108 108),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,Z3616⟩,⟨⟨(R u7 Z342 7),Z4961,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1225 84),(R (R Z5689 u100 100) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2663,Z3868⟩,⟨⟨Z654,(R Z5233 u93 93),Z654,Z654⟩,⟨Z1585,(R Z6876 u52 52),Z1585,Z1585⟩,(R u121 Z2955 121),Z4293⟩,⟨⟨Z807,Z5388,Z807,Z807⟩,⟨(R u7 Z1993 7),(R (R Z7356 u28 28) u92 92),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3372,Z4614⟩⟩,⟨⟨⟨Z159,Z4835,Z159,Z159⟩,⟨Z1116,(R (R Z5568 u93 93) u117 117),Z1116,Z1116⟩,⟨(R u46 Z2456 46),(R (R Z7738 u28 28) u92 92),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3689⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4986,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5799,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2825,(R Z4002 u100 100)⟩,⟨⟨(R u7 Z710 7),Z5293,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1646,Z6968,Z1646,Z1646⟩,(R u121 Z3047 121),Z4359⟩,⟨⟨(R u65 Z856 65),(R (R Z5419 u93 93) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2047,Z7458,Z2047,Z2047⟩,Z3430,(R Z4688 u114 114)⟩⟩,⟨⟨⟨Z247,Z4884,Z247,Z247⟩,⟨(R u7 Z1146 7),(R Z5593 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2506 u108 108) u110 110),(R (R (R Z7763 u28 28) u92 92) u108 108),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3776⟩,⟨⟨Z514,Z5037,Z514,Z514⟩,⟨Z1384,Z5845,Z1384,Z1384⟩,(R (R Z2872 u117 117) u127 127),Z4086⟩,⟨⟨(R u71 Z748 71),(R Z5321 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1791,(R (R (R Z6999 u28 28) u52 52) u92 92),Z1791,Z1791⟩,(R u126 Z3203 126),(R Z4422 u100 100)⟩,⟨⟨(R Z942 u20 20),(R Z5445 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2190,(R Z7518 u108 108),Z2190,Z2190⟩,Z3501,Z4749⟩⟩,⟨⟨⟨(R u71 Z326 71),Z4934,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1202,(R (R Z5639 u114 114) u117 117),Z1202,Z1202⟩,⟨(R Z2635 u52 52),(R Z7796 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3827⟩,⟨⟨Z555,(R Z5204 u117 117),Z555,Z555⟩,⟨(R u126 Z1545 126),Z6757,(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2921,(R Z4240 u117 117)⟩,⟨⟨Z784,Z5347,Z784,Z784⟩,⟨(R Z1894 u38 38),(R (R (R Z7255 u28 28) u52 52) u92 92),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3319,(R Z4488 u100 100)⟩,⟨⟨(R u84 Z1009 84),Z5491,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R Z2239 u105 105) u108 108),(R (R Z7594 u28 28) u92 92),(R (R Z2239 u105 105) u108 108),(R (R Z2239 u105 105) u108 108)⟩,Z3568,(R Z4787 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4795 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1019 84),(R Z5497 u114 114),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2251,(R (R Z7628 u52 52) u108 108),Z2251,Z2251⟩,Z3575⟩,⟨⟨(R u71 Z331 71),Z4945,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1210,Z5645,Z1210,Z1210⟩,⟨Z2644,(R Z7829 u108 108),Z2644,Z2644⟩,Z3833⟩,⟨⟨(R u74 Z574 74),(R Z5216 u114 114),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R u63 Z1557 63),(R (R Z6829 u28 28) u92 92),(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2926,Z4262⟩,⟨⟨Z794,(R Z5356 u100 100),Z794,Z794⟩,⟨(R u102 (R u98 Z1957 98) 102),(R Z7276 u52 52),(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,Z3333,(R Z4502 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4819 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1079,(R (R (R Z5526 u93 93) u100 100) u114 114),Z1079,Z1079⟩,⟨(R u63 Z2420 63),(R (R Z7688 u28 28) u92 92),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3644⟩,⟨⟨(R u71 Z363 71),(R (R Z4967 u93 93) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,(R (R Z5695 u100 100) u114 114),Z1235,Z1235⟩,(R u84 Z2710 84),Z3883⟩,⟨⟨(R u74 Z679 74),(R Z5249 u100 100),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R Z1604 u127 127),Z6926,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u63 (R u57 Z3019 57) 63),Z4303⟩,⟨⟨(R u1 Z814 1),Z5401,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2010 71),(R (R Z7401 u28 28) u92 92),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3382,(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4844 u100 100),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1126,(R (R Z5574 u93 93) u114 114),Z1126,Z1126⟩,⟨(R u46 Z2467 46),(R (R (R Z7750 u28 28) u92 92) u108 108),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3718⟩,⟨⟨(R u106 (R u74 Z470 74) 106),(R Z4995 u100 100),(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨(R u74 Z1322 74),(R Z5805 u114 114),(R u74 Z1322 74),(R u74 Z1322 74)⟩,(R u63 Z2833 63),(R Z4026 u114 114)⟩,⟨⟨(R u7 Z720 7),(R (R Z5299 u114 114) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1656,(R Z6980 u52 52),Z1656,Z1656⟩,Z3071,(R Z4386 u93 93)⟩,⟨⟨Z884,(R (R Z5427 u93 93) u117 117),Z884,Z884⟩,⟨(R u102 Z2058 102),(R (R Z7484 u52 52) u108 108),(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z3445,(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R Z4890 u114 114) u117 117),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u71 Z1167 71),(R Z5619 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2518 57),(R Z7778 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3786⟩,⟨⟨Z529,(R (R Z5043 u114 114) u117 117),Z529,Z529⟩,⟨(R Z1391 u92 92),(R Z5854 u114 114),(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R (R Z2877 u117 117) u127 127),Z4114⟩,⟨⟨Z764,(R (R Z5328 u93 93) u100 100),Z764,Z764⟩,⟨Z1823,Z7035,Z1823,Z1823⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4447 u114 114)⟩,⟨⟨(R u84 Z950 84),(R Z5451 u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2210,(R (R (R Z7527 u28 28) u92 92) u108 108),Z2210,Z2210⟩,Z3521,(R Z4772 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4800,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,(R Z5503 u117 117),Z1023,Z1023⟩,⟨Z2261,Z7634,Z2261,Z2261⟩,Z3593⟩,⟨⟨(R u7 Z335 7),Z4949,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1217,(R (R Z5674 u100 100) u114 114),Z1217,Z1217⟩,⟨Z2652,(R Z7843 u108 108),Z2652,Z2652⟩,Z3859⟩,⟨⟨Z599,Z5220,Z599,Z599⟩,⟨Z1564,(R (R (R Z6844 u28 28) u92 92) u108 108),Z1564,Z1564⟩,Z2930,Z4279⟩,⟨⟨Z799,(R Z5360 u100 100),Z799,Z799⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z7287 u108 108),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,Z3341,(R Z4600 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4823 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5530 u93 93) u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u109 Z2431 109),(R (R (R Z7695 u28 28) u52 52) u92 92),(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3651⟩,⟨⟨(R u71 Z367 71),(R Z4974 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1265 121),(R Z5700 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2741 u54 54) u61 61),Z3974⟩,⟨⟨(R u74 Z689 74),(R Z5255 u100 100),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6950,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u63 (R u57 Z3029 57) 63),(R Z4315 u93 93)⟩,⟨⟨(R u65 Z843 65),(R Z5406 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2018 71),(R (R Z7446 u28 28) u92 92),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3388,(R Z4674 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4869,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5579 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2488,(R (R Z7754 u28 28) u92 92),Z2488,Z2488⟩,Z3729⟩,⟨⟨(R u106 (R u74 Z479 74) 106),(R Z4999 u100 100),(R u106 (R u74 Z479 74) 106),(R u106 (R u74 Z479 74) 106)⟩,⟨Z1358,Z5814,Z1358,Z1358⟩,(R u63 Z2839 63),Z4038⟩,⟨⟨(R u71 Z733 71),Z5304,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1765,(R Z6988 u108 108),Z1765,Z1765⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z4399 u93 93) u114 114)⟩,⟨⟨(R u84 Z892 84),Z5434,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u102 Z2071 102),Z7503,(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z3471,(R Z4737 u93 93)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z4895,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),Z5623,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7785 u52 52),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3803⟩,⟨⟨Z541,(R Z5051 u117 117),Z541,Z541⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5860 u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4195⟩,⟨⟨Z772,(R Z5335 u93 93),Z772,Z772⟩,⟨(R (R Z1839 u34 34) u52 52),(R (R Z7217 u28 28) u92 92),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,(R u126 Z3302 126),Z4464⟩,⟨⟨(R u84 Z997 84),Z5476,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2215,(R (R Z7568 u28 28) u92 92),Z2215,Z2215⟩,Z3545,Z4779⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4807 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1046,(R Z5512 u93 93),Z1046,Z1046⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R Z7643 u28 28) u92 92),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,Z3613⟩,⟨⟨(R u7 Z339 7),(R Z4954 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1222,(R Z5678 u100 100),Z1222,Z1222⟩,⟨Z2659,(R (R Z7849 u52 52) u108 108),Z2659,Z2659⟩,Z3863⟩,⟨⟨(R u109 Z632 109),(R Z5228 u93 93),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u63 Z1571 63),Z6855,(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R u57 Z2946 57),Z4288⟩,⟨⟨Z804,Z5385,Z804,Z804⟩,⟨(R u7 Z1986 7),(R (R Z7343 u28 28) u92 92),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3355,(R Z4607 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4832 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1107,(R Z5557 u93 93),Z1107,Z1107⟩,⟨(R Z2452 u127 127),(R (R Z7734 u28 28) u92 92),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3663⟩,⟨⟨Z387,(R Z4979 u100 100),Z387,Z387⟩,⟨(R u121 Z1277 121),(R Z5796 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 (R u102 Z2812 102) 126),Z3988⟩,⟨⟨(R Z702 u110 110),Z5280,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1640,(R (R Z6961 u28 28) u92 92),Z1640,Z1640⟩,(R u57 Z3033 57),Z4342⟩,⟨⟨(R u65 Z851 65),(R Z5412 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2023 71),(R (R Z7452 u28 28) u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3425,(R Z4682 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4873,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5589 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2502 u108 108) u110 110),(R (R Z7760 u28 28) u92 92),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3762⟩,⟨⟨Z493,(R Z5025 u117 117),Z493,Z493⟩,⟨(R Z1365 u28 28),(R Z5841 u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2848,(R Z4066 u93 93)⟩,⟨⟨(R u71 Z742 71),(R Z5315 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1787,(R (R Z6995 u28 28) u92 92),Z1787,Z1787⟩,(R (R (R Z3121 u92 92) u108 108) u122 122),(R Z4415 u93 93)⟩,⟨⟨Z935,(R Z5439 u117 117),Z935,Z935⟩,⟨(R u57 Z2097 57),(R (R Z7512 u28 28) u92 92),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3495,Z4746⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4925 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1191,Z5635,Z1191,Z1191⟩,⟨Z2632,(R Z7791 u108 108),Z2632,Z2632⟩,Z3823⟩,⟨⟨Z546,(R Z5196 u100 100),Z546,Z546⟩,⟨(R u126 Z1541 126),(R (R Z6721 u28 28) u92 92),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2914,Z4227⟩,⟨⟨Z778,Z5343,Z778,Z778⟩,⟨(R (R Z1844 u34 34) u52 52),(R (R Z7252 u28 28) u92 92),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,(R u126 Z3306 126),(R Z4485 u100 100)⟩,⟨⟨(R u84 Z1003 84),(R Z5488 u114 114),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R Z2236 u105 105) u108 108),(R (R Z7591 u28 28) u92 92),(R (R Z2236 u105 105) u108 108),(R (R Z2236 u105 105) u108 108)⟩,Z3563,Z4784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4811,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5517 u93 93) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R (R Z7650 u28 28) u52 52) u92 92),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3617⟩,⟨⟨(R u7 Z343 7),(R Z4962 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1226 84),(R Z5690 u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2664,Z3875⟩,⟨⟨(R u46 Z656 46),(R Z5235 u100 100),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1600 u93 93),(R Z6878 u108 108),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u121 Z2957 121),(R Z4297 u117 117)⟩,⟨⟨Z808,(R Z5397 u114 114),Z808,Z808⟩,⟨(R u7 Z1995 7),(R (R Z7357 u28 28) u92 92),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3373,(R Z4651 u114 114)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4836,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1119,(R Z5569 u93 93),Z1119,Z1119⟩,⟨(R u46 Z2458 46),(R (R (R Z7739 u28 28) u52 52) u92 92),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3690⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4987 u117 117),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z5800,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,Z2826,(R Z4004 u100 100)⟩,⟨⟨(R u7 Z713 7),(R Z5294 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1652,(R (R Z6972 u28 28) u92 92),Z1652,Z1652⟩,(R u121 Z3048 121),(R Z4371 u93 93)⟩,⟨⟨Z859,(R Z5422 u93 93),Z859,Z859⟩,⟨Z2049,(R Z7459 u52 52),Z2049,Z2049⟩,Z3433,(R Z4695 u117 117)⟩⟩,⟨⟨⟨Z268,(R Z4885 u117 117),Z268,Z268⟩,⟨(R u7 Z1148 7),(R (R Z5594 u100 100) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2507,(R (R (R (R Z7764 u28 28) u52 52) u92 92) u108 108),Z2507,Z2507⟩,Z3778⟩,⟨⟨Z515,(R Z5038 u117 117),Z515,Z515⟩,⟨Z1386,(R Z5847 u117 117),Z1386,Z1386⟩,(R (R Z2873 u117 117) u127 127),(R Z4099 u114 114)⟩,⟨⟨(R u71 Z749 71),Z5322,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1813 u97 97) u100 100),Z7002,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,(R u126 Z3208 126),(R Z4423 u100 100)⟩,⟨⟨(R u84 Z944 84),(R Z5447 u100 100),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z2194,(R Z7520 u52 52),Z2194,Z2194⟩,Z3503,Z4768⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4935,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1203 u20 20),(R Z5640 u114 114),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2637 u52 52),Z7824,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3828⟩,⟨⟨Z564,Z5206,Z564,Z564⟩,⟨(R u126 Z1546 126),Z6761,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2922,Z4243⟩,⟨⟨Z787,(R Z5348 u117 117),Z787,Z787⟩,⟨(R (R Z1895 u38 38) u45 45),Z7258,(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,Z3320,(R (R Z4490 u100 100) u114 114)⟩,⟨⟨(R u84 Z1012 84),Z5492,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2247,(R (R (R Z7595 u28 28) u52 52) u92 92),Z2247,Z2247⟩,Z3569,Z4790⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24628 ok24628)
