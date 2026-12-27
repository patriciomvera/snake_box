import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s25649 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116559776055380) (lf 155653) (lf 155653)) (node (lf 12148170899) (lf 9150566962934502342742) (lf 12148170899) (lf 12148170899)) (node (lf 128108608643271) (lf 972891882009526342) (lf 128108608643271) (lf 128108608643271)) (lf 3391859)) (node (node (lf 3422773267) (lf 1035940076561678412) (lf 3422773267) (lf 3422773267)) (node (lf 401441) (lf 828744803935240200) (lf 401441) (lf 401441)) (lf 132507192074449) (lf 1026938369496236043)) (node (node (lf 4228128799) (lf 9150503894947532996662) (lf 4228128799) (lf 4228128799)) (node (lf 1827025) (lf 118758261948436) (lf 1827025) (lf 1827025)) (lf 17114718399) (lf 1116994972370796568)) (node (node (lf 11879637157) (lf 136351925076064) (lf 11879637157) (lf 11879637157)) (node (lf 1117012018962530456) (lf 127557845647392) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3424567) (lf 139650460254334))) (node (node (node (lf 2483134469) (lf 1035947772606201946) (lf 2483134469) (lf 2483134469)) (node (lf 11437512784544503578646) (lf 9150666042126304673878) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 16175145189) (lf 3383707)) (node (node (lf 118207768879251) (lf 1026938374865059926) (lf 118207768879251) (lf 118207768879251)) (node (lf 14295867525) (lf 936849886690279432) (lf 14295867525) (lf 14295867525)) (lf 1859795) (lf 1080989262411497483)) (node (node (lf 1335331) (lf 8855419040162426601526) (lf 1335331) (lf 1335331)) (node (lf 12396716473473078755344) (lf 828750302432985110) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 3482023) (lf 9150566928849641881624)) (node (node (lf 15637881009) (lf 8043744298613848326220) (lf 15637881009) (lf 15637881009)) (node (lf 120410617757850) (lf 909828290939273254) (lf 120410617757850) (lf 120410617757850)) (lf 3457357) (lf 136349911810144))) (node (node (node (lf 10201669764) (lf 1117021361992040554) (lf 10201669764) (lf 10201669764)) (node (lf 9076653868811560468630) (lf 9150666044325327929434) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 130857656139978) (lf 116560312827915)) (node (node (lf 101715631349911) (lf 131953475846240) (lf 101715631349911) (lf 101715631349911)) (node (lf 22012362822) (lf 828753600296828940) (lf 22012362822) (lf 22012362822)) (lf 16712130775) (lf 98967590469656)) (node (node (lf 1351717) (lf 9371999931821271629878) (lf 1351717) (lf 1351717)) (node (lf 14698569875) (lf 972891878788300822) (lf 14698569875) (lf 14698569875)) (lf 3195157) (lf 116559776546900)) (node (node (lf 102266125508770) (lf 1144026463994642508) (lf 102266125508770) (lf 102266125508770)) (node (lf 1585320401457250336) (lf 8781650071668893925418) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3440987) (lf 136351522848888))) (node (node (node (lf 112161729912964) (lf 112162669756492) (lf 112161729912964) (lf 112161729912964)) (node (lf 104466155454634) (lf 1144046255204073568) (lf 104466155454634) (lf 104466155454634)) (lf 140203907735787) (lf 119859250413579)) (node (node (lf 120407060603027) (lf 1144046258828066928) (lf 120407060603027) (lf 120407060603027)) (node (lf 129207314768067) (lf 7453376395475658784780) (lf 129207314768067) (lf 129207314768067)) (lf 136905775325369) (lf 963869286505037848)) (node (node (lf 99517413499013) (lf 1144030866067931220) (lf 99517413499013) (lf 99517413499013)) (node (lf 119311441649815) (lf 828753601639006240) (lf 119311441649815) (lf 119311441649815)) (lf 3178789) (lf 126455918067814)) (node (node (lf 4228243499) (lf 8486529211176512684116) (lf 4228243499) (lf 4228243499)) (node (lf 8634112179769926238370) (lf 118760813297738) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3457383) (lf 12483657824)))) (node (node (node (node (lf 1204357) (lf 1080980470345105492) (lf 1204357) (lf 1204357)) (node (lf 12550824099) (lf 1053959967663194198) (lf 12550824099) (lf 12550824099)) (node (lf 131407143526567) (lf 1044957172628963398) (lf 131407143526567) (lf 131407143526567)) (lf 3252619)) (node (node (lf 12013756563) (lf 1144026467618766924) (lf 12013756563) (lf 12013756563)) (node (lf 1663171) (lf 828750301493461000) (lf 1663171) (lf 1663171)) (lf 16175145137) (lf 119853210615819)) (node (node (lf 6375596059) (lf 8486457137089800208438) (lf 6375596059) (lf 6375596059)) (node (lf 1958091) (lf 108863999754260) (lf 1958091) (lf 1958091)) (lf 140204310257855) (lf 9150503878454858579992)) (node (node (lf 12416589991) (lf 1080989267377651812) (lf 12416589991) (lf 12416589991)) (node (lf 52232909905995) (lf 972870989006585892) (lf 52232909905995) (lf 52232909905995)) (lf 3547567) (lf 117658213941334))) (node (node (node (lf 1122437) (lf 1144034163663290458) (lf 1122437) (lf 1122437)) (node (lf 105015777091735) (lf 1035947767908532314) (lf 105015777091735) (lf 105015777091735)) (lf 1925227) (lf 3506559)) (node (node (lf 117657945956498) (lf 1117010367412633686) (lf 117657945956498) (lf 117657945956498)) (node (lf 116561924341892) (lf 1071957875511640072) (lf 116561924341892) (lf 116561924341892)) (lf 2023543) (lf 1144046255204073483)) (node (node (lf 2886000675) (lf 1035927976699232310) (lf 2886000675) (lf 2886000675)) (node (lf 5839167571) (lf 972867689532129302) (lf 5839167571) (lf 5839167571)) (lf 3211529) (lf 1143997876692320280)) (node (node (lf 1044936280432230564) (lf 8855401037858544992332) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 53332690034719) (lf 127555698212902) (lf 53332690034719) (lf 53332690034719)) (lf 3342673) (lf 1144040759659315302))) (node (node (node (lf 614411) (lf 102266796671030) (lf 614411) (lf 614411)) (node (lf 12416639129) (lf 1053967664244621408) (lf 12416639129) (lf 12416639129)) (lf 1071985919098699946) (lf 126455917625355)) (node (node (lf 119307817394313) (lf 1053967669210726500) (lf 119307817394313) (lf 119307817394313)) (node (lf 58829040083011) (lf 972870987395973132) (lf 58829040083011) (lf 58829040083011)) (lf 17114783927) (lf 963864888458526744)) (node (node (lf 11611185315) (lf 963882482926272588) (lf 11611185315) (lf 11611185315)) (node (lf 22817710100) (lf 8191120065332397817882) (lf 22817710100) (lf 22817710100)) (lf 3227927) (lf 126455381196902)) (node (node (lf 97318390292621) (lf 9150639015030982262860) (lf 97318390292621) (lf 97318390292621)) (node (lf 7181475939) (lf 1071957878195994672) (lf 7181475939) (lf 7181475939)) (lf 3375457) (lf 954863188104085558))) (node (node (node (lf 3288473613) (lf 12483723360) (lf 3288473613) (lf 3288473613)) (node (lf 1564735) (lf 9150639029324633423974) (lf 1564735) (lf 1564735)) (lf 16040943847) (lf 131953878499339)) (node (node (lf 119857237680274) (lf 981886985562701878) (lf 119857237680274) (lf 119857237680274)) (node (lf 182524299550794) (lf 8781559983183671934988) (lf 182524299550794) (lf 182524299550794)) (lf 136904835801273) (lf 1035926880543096856)) (node (node (lf 8412526040113556504708) (lf 1035945574522470486) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8191327264458147414166) (lf 972874287273082912) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162407) (lf 139650057601150)) (node (node (lf 7449600047) (lf 8855473099850629562452) (lf 7449600047) (lf 7449600047)) (node (lf 195719848542244) (lf 122060287705182) (lf 195719848542244) (lf 195719848542244)) (lf 3457387) (lf 131953878990960)))) (node (node (node (node (lf 1597587) (lf 1026938374328189014) (lf 1597587) (lf 1597587)) (node (lf 12349513906) (lf 8855464093750886432854) (lf 12349513906) (lf 12349513906)) (node (lf 9076843046387410583718) (lf 999917878491463760) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3449251)) (node (node (lf 10182981044251920580612) (lf 1026937275353432148) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 14161600707) (lf 972867688592605192) (lf 14161600707) (lf 14161600707)) (lf 974947) (lf 1144034160575987723)) (node (node (lf 1318945) (lf 8043744286519220420662) (lf 1318945) (lf 1318945)) (node (lf 1071978771065159878) (lf 122058139484180) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 2089201) (lf 8855392002071987912728)) (node (node (lf 15637733513) (lf 1117019163908309094) (lf 15637733513) (lf 15637733513)) (node (lf 1558297154224209946) (lf 1071957877390688292) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3408201) (lf 1117010365802020950))) (node (node (node (lf 73735) (lf 131952938975328) (lf 73735) (lf 73735)) (node (lf 105015642742935) (lf 1144034160576036954) (lf 105015642742935) (lf 105015642742935)) (lf 1630363545429098570) (lf 128653330300939)) (node (node (lf 1253401) (lf 1035947773143072858) (lf 1253401) (lf 1253401)) (node (lf 1630279) (lf 1071975467697684488) (lf 1630279) (lf 1630279)) (lf 8121147447) (lf 918820096091717656)) (node (node (lf 11476967587) (lf 8486529194683838267446) (lf 11476967587) (lf 11476967587)) (node (lf 14430150867) (lf 972874286601994262) (lf 14430150867) (lf 14430150867)) (lf 3244301) (lf 9371972893730832941080)) (node (node (lf 1044936280432214152) (lf 8634058123372137234508) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 14967070935) (lf 127557845696550) (lf 14967070935) (lf 14967070935)) (lf 3473749) (lf 116560313548884))) (node (node (node (lf 9887797105876965343236) (lf 981884786405228598) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16711622837) (lf 1053968763756265568) (lf 16711622837) (lf 16711622837)) (lf 69826572574823) (lf 136351522422795)) (node (node (lf 972878685320454294) (lf 1053968768722354278) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12175328519691862294538) (lf 891813890684928012) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 9372063017957162926262) (lf 1053936881006100504)) (node (node (lf 125905692565667) (lf 1035940076964331596) (lf 125905692565667) (lf 125905692565667)) (node (lf 47834326425623) (lf 7674701303260138422298) (lf 47834326425623) (lf 47834326425623)) (lf 3490073) (lf 100067639001142)) (node (node (lf 96768634470540) (lf 9372062994310682837068) (lf 96768634470540) (lf 96768634470540)) (node (lf 15772459235) (lf 999903583229689918) (lf 15772459235) (lf 15772459235)) (lf 3490145) (lf 1026920782142144566))) (node (node (node (lf 5435957257) (lf 131953879056496) (lf 5435957257) (lf 5435957257)) (node (lf 12819316918) (lf 9150666053121420951658) (lf 12819316918) (lf 12819316918)) (lf 1974385) (lf 112156629106699)) (node (node (lf 88521223397517) (lf 1053944579600760886) (lf 88521223397517) (lf 88521223397517)) (node (lf 182524299550732) (lf 101165136265236) (lf 182524299550732) (lf 182524299550732)) (lf 1720444884563640414) (lf 1144013271600185368)) (node (node (lf 10847144907794593103878) (lf 1144031965579558998) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9076798001593970114710) (lf 999900283084193824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3309863) (lf 1080963976596946998)) (node (node (lf 16174686381) (lf 9371999948313946046548) (lf 16174686381) (lf 16174686381)) (node (lf 15369789605) (lf 1071978769453793374) (lf 15369789605) (lf 15369789605)) (lf 3342703) (lf 963882481986748492)))) (node (node (node (node (lf 872488965) (lf 1117010366875762774) (lf 872488965) (lf 872488965)) (node (lf 1499191) (lf 9371981935014948159574) (lf 1499191) (lf 1499191)) (node (lf 136904835916005) (lf 130857454731374) (lf 136904835916005) (lf 136904835916005)) (lf 3187075)) (node (node (lf 84023517438318590189256710) (lf 1117009267901005908) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 14295867587) (lf 972874285662470152) (lf 14295867587) (lf 14295867587)) (lf 1666396739890462770) (lf 131948912312331)) (node (node (lf 10625756950164884619280) (lf 8634040096878999814198) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 62128917192781) (lf 999913472794427412) (lf 62128917192781) (lf 62128917192781)) (lf 3260675) (lf 8855401009271242670104)) (node (node (lf 12416491657) (lf 1144042960695836778) (lf 12416491657) (lf 12416491657)) (node (lf 120410684874907) (lf 828759099599880230) (lf 120410684874907) (lf 120410684874907)) (lf 3195211) (lf 125354795368544))) (node (node (node (lf 1122313) (lf 1080989266438127716) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651925158) (lf 9371981937213971415130) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 131407411962059) (lf 126455380754443)) (node (node (lf 18143619751945) (lf 1144034164200161370) (lf 18143619751945) (lf 18143619751945)) (node (lf 127008023044291) (lf 8781343810401557757964) (lf 127008023044291) (lf 127008023044291)) (lf 7986798679) (lf 1053928084913078296)) (node (node (lf 12013854883) (lf 8634112154473037873206) (lf 12013854883) (lf 12013854883)) (node (lf 14698602707) (lf 999900282413105174) (lf 14698602707) (lf 14698602707)) (lf 3244303) (lf 9372062965723380514840)) (node (node (lf 102815948431523) (lf 1026932871938179148) (lf 102815948431523) (lf 102815948431523)) (node (lf 139652943790294) (lf 8191264189316566958122) (lf 139652943790294) (lf 139652943790294)) (lf 3424599) (lf 125356406571108))) (node (node (node (lf 112711552835717) (lf 1053942380443287606) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015911276715) (lf 1080992560946430048) (lf 105015911276715) (lf 105015911276715)) (lf 13503521126143666995246) (lf 1053942375476805643)) (node (node (lf 1270031589404983306) (lf 1080992565509881962) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 129206375243971) (lf 999900281742016524) (lf 129206375243971) (lf 129206375243971)) (lf 25233924214) (lf 819754098428919832)) (node (node (lf 15369347237) (lf 1144026468021420108) (lf 15369347237) (lf 15369347237)) (node (lf 12618104419007622332438) (lf 8191291202118238208026) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3178785) (lf 117659825045590)) (node (node (lf 3288719399) (lf 8634040113371674230868) (lf 3288719399) (lf 3288719399)) (node (lf 15504007363) (lf 999907981276201030) (lf 15504007363) (lf 15504007363)) (lf 3424613) (lf 112162669690956))) (node (node (node (lf 1204243) (lf 963882482523619404) (lf 1204243) (lf 1204243)) (node (lf 139650796044470) (lf 101164196724744) (lf 139650796044470) (lf 139650796044470)) (lf 1657386792661942320) (lf 1026937269984591883)) (node (node (lf 10537353356) (lf 8412634131997808754742) (lf 10537353356) (lf 10537353356)) (node (lf 14027432077) (lf 101165404733460) (lf 14027432077) (lf 14027432077)) (lf 17114783983) (lf 963872585039921176)) (node (node (lf 15503515811) (lf 1144034164602814554) (lf 15503515811) (lf 15503515811)) (node (lf 136903762026649) (lf 1044943975939096608) (lf 136903762026649) (lf 136903762026649)) (lf 3211569) (lf 125356809093220)) (node (node (lf 1378131176212152338) (lf 8412697199984778100822) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 61029808136231) (lf 1044949475510583358) (lf 61029808136231) (lf 61029808136231)) (lf 3457393) (lf 1117004869317623884))))) (node (node (node (node (node (lf 286725) (lf 1026937274816561236) (lf 286725) (lf 286725)) (node (lf 12550856883) (lf 9371927891819419615318) (lf 12550856883) (lf 12550856883)) (node (lf 128108608643239) (lf 8781587036667273412678) (lf 128108608643239) (lf 128108608643239)) (lf 3424627)) (node (node (lf 10403111059) (lf 1053954475071193164) (lf 10403111059) (lf 10403111059)) (node (lf 175926021586976) (lf 7674521149379438624776) (lf 175926021586976) (lf 175926021586976)) (lf 16175194321) (lf 1053959967663112203)) (node (node (lf 6375612447) (lf 9371864823832450269238) (lf 6375612447) (lf 6375612447)) (node (lf 1958097) (lf 101166210138132) (lf 1958097) (lf 1958097)) (lf 17114587327) (lf 1144016570135068696)) (node (node (lf 12416508069) (lf 139650460008544) (lf 12416508069) (lf 12416508069)) (node (lf 136354006220952) (lf 1071975469308297248) (lf 136354006220952) (lf 136354006220952)) (lf 3244351) (lf 1053954473460580428))) (node (node (node (lf 2483200005) (lf 1053962171115716698) (lf 2483200005) (lf 2483200005)) (node (lf 105015777091763) (lf 9372026971011221946454) (lf 105015777091763) (lf 105015777091763)) (lf 16712016101) (lf 3408255)) (node (node (lf 118209782161559) (lf 1035945574119817302) (lf 118209782161559) (lf 118209782161559)) (node (lf 15369609349) (lf 118759604944904) (lf 15369609349) (lf 15369609349)) (lf 1859763) (lf 1144039658134208523)) (node (node (lf 2617548835) (lf 9150566945342316298294) (lf 2617548835) (lf 2617548835)) (node (lf 16174948557) (lf 7674566193072293806102) (lf 16174948557) (lf 16174948557)) (lf 3514795) (lf 9371927857734559154200)) (node (node (lf 15637815433) (lf 963882476886474828) (lf 15637815433) (lf 15637815433)) (node (lf 1826911) (lf 936849888703545382) (lf 1826911) (lf 1826911)) (lf 3490125) (lf 139648446742624))) (node (node (node (lf 106507) (lf 1144042959756312682) (lf 106507) (lf 106507)) (node (lf 12416639157) (lf 9372026973210245202010) (lf 12416639157) (lf 12416639157)) (lf 130857656139946) (lf 117659824472075)) (node (node (lf 119307817394327) (lf 136351522422880) (lf 119307817394327) (lf 119307817394327)) (node (lf 22012280840) (lf 828755799320117260) (lf 22012280840) (lf 22012280840)) (lf 16712130743) (lf 102266125352984)) (node (node (lf 160531180961796) (lf 9150666024534118629430) (lf 160531180961796) (lf 160531180961796)) (node (lf 8043744303020015894674) (lf 127557845565462) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3227925) (lf 117659288174678)) (node (node (lf 128654404575394) (lf 8634103159368411021388) (lf 128654404575394) (lf 128654404575394)) (node (lf 193520556703776) (lf 855785096081817648) (lf 193520556703776) (lf 193520556703776)) (lf 3473755) (lf 139650057732222))) (node (node (node (lf 9961448981879765155846) (lf 116560716267604) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 104466155454618) (lf 1144050653250650208) (lf 104466155454618) (lf 104466155454618)) (lf 16175194347) (lf 125356808634379)) (node (node (lf 120409073885339) (lf 1144050656874578040) (lf 120409073885339) (lf 120409073885339)) (node (lf 1053962173263995074) (lf 7674755338759085572108) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 16712016089) (lf 981883685014552600)) (node (node (lf 125906229502117) (lf 981902378993926230) (lf 125906229502117) (lf 125906229502117)) (node (lf 135804250415255) (lf 972868789714862112) (lf 135804250415255) (lf 135804250415255)) (lf 3195173) (lf 128654941323370)) (node (node (lf 7449468971) (lf 8634103163766457532500) (lf 7449468971) (lf 7449468971)) (node (lf 1876069) (lf 118761215950928) (lf 1876069) (lf 1876069)) (lf 3359083) (lf 125356809224292)))) (node (node (node (node (lf 1335429) (lf 1117009267364134996) (lf 1335429) (lf 1335429)) (node (lf 12550824083) (lf 1080981565830070358) (lf 12550824083) (lf 12550824083)) (node (lf 9076870068535266394310) (lf 8191291228506517274698) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375481)) (node (node (lf 14161240211) (lf 963886880570130516) (lf 14161240211) (lf 14161240211)) (node (lf 1728707) (lf 7674566185375712411656) (lf 1728707) (lf 1728707)) (lf 132506789224625) (lf 1026940568519524363)) (node (node (lf 4228112407) (lf 8634031089679745056822) (lf 4228112407) (lf 4228112407)) (node (lf 1827015) (lf 111063023042580) (lf 1827015) (lf 1827015)) (lf 140203773386943) (lf 8412670144302153367576)) (node (node (lf 11879637129) (lf 1117018064396681316) (lf 11879637129) (lf 11879637129)) (node (lf 52232909840411) (lf 972874287541518372) (lf 52232909840411) (lf 52232909840411)) (lf 3211591) (lf 1026938373254447190))) (node (node (node (lf 11074117765) (lf 125355869110368) (lf 11074117765) (lf 11074117765)) (node (lf 135802102669463) (lf 1053962166686449754) (lf 135802102669463) (lf 135802102669463)) (lf 61030076801099) (lf 12080873483)) (node (node (lf 963870386017198226) (lf 1144031965176905814) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 125358017364100) (lf 1044939576281907208) (lf 125358017364100) (lf 125358017364100)) (lf 8523817079) (lf 94568470216728)) (node (node (lf 3422871587) (lf 1053942375477149750) (lf 3422871587) (lf 3422871587)) (node (lf 6107603027) (lf 828753600967917590) (lf 6107603027) (lf 6107603027)) (lf 3227913) (lf 8486529178191163850776)) (node (node (lf 1044931881714614408) (lf 9150548943038434689100) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 69825498701911) (lf 1071957877524906022) (lf 69825498701911) (lf 69825498701911)) (lf 3375445) (lf 100067639132214))) (node (node (node (lf 1155085) (lf 918834391621926966) (lf 1155085) (lf 1155085)) (node (lf 16711622839) (lf 1080989262411497568) (lf 16711622839) (lf 16711622839)) (lf 1957999) (lf 128654940913671)) (node (node (lf 119309428072601) (lf 1080989266974998628) (lf 119309428072601) (lf 119309428072601)) (node (lf 58829979623499) (lf 8191120057635816423436) (lf 58829979623499) (lf 58829979623499)) (lf 16577781975) (lf 981879286968041496)) (node (node (lf 12148056227) (lf 981896881435787340) (lf 12148056227) (lf 12148056227)) (node (lf 14564368595) (lf 1044928582373425178) (lf 14564368595) (lf 14564368595)) (lf 3277079) (lf 128654404452458)) (node (node (lf 95119232770189) (lf 9371999943915899535436) (lf 95119232770189) (lf 95119232770189)) (node (lf 6778806339) (lf 1071975470382039088) (lf 6778806339) (lf 6778806339)) (lf 3408225) (lf 963870387358842934))) (node (node (node (lf 5435957261) (lf 125356809289828) (lf 5435957261) (lf 5435957261)) (node (lf 8523341879) (lf 9150666050922397696102) (lf 8523341879) (lf 8523341879)) (lf 17114718443) (lf 139650460008459)) (node (node (lf 119859250954395) (lf 102266795982902) (lf 119859250954395) (lf 119859250954395)) (node (lf 1495239061920104460) (lf 8191291194421656813580) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1121531562716496056) (lf 1053941279052611608)) (node (node (lf 1368103) (lf 1053959973031985238) (lf 1368103) (lf 1368103)) (node (lf 9076798002144061571222) (lf 891813892027105312) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211559) (lf 102266796474422)) (node (node (lf 1450033) (lf 9150621005030519259220) (lf 1450033) (lf 1450033)) (node (lf 195719848542244) (lf 15571026104) (lf 195719848542244) (lf 195719848542244)) (lf 3506539) (lf 136351925502072)))) (node (node (node (node (lf 1597603) (lf 1035945573582946390) (lf 1597603) (lf 1597603)) (node (lf 101167217918116) (lf 9150611998930776129622) (lf 101167217918116) (lf 101167217918116)) (node (lf 9076870068535266164902) (lf 127557846040656) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473785)) (node (node (lf 30238650343447) (lf 1035944474608189524) (lf 30238650343447) (lf 30238650343447)) (node (lf 15235342531) (lf 828753600028393480) (lf 15235342531) (lf 15235342531)) (lf 974931) (lf 125351037239303)) (node (node (lf 6509830175) (lf 963870382258569270) (lf 6509830175) (lf 6509830175)) (node (lf 1712209) (lf 15570763796) (lf 1712209) (lf 1712209)) (lf 2040049) (lf 9150539907251877609496)) (node (node (lf 12416589989) (lf 1144040761672581222) (lf 12416589989) (lf 12416589989)) (node (lf 1558295504352788506) (lf 127557845680164) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3457353) (lf 1144031963566293078))) (node (node (node (lf 188423) (lf 136350985551968) (lf 188423) (lf 188423)) (node (lf 135802505322647) (lf 8855464095949909688410) (lf 135802505322647) (lf 135802505322647)) (lf 1630363545429098538) (lf 131951865233419)) (node (node (lf 18143619768341) (lf 1053962171652587610) (lf 18143619768341) (lf 18143619768341)) (node (lf 6912794691) (lf 7453160222693544607756) (lf 6912794691) (lf 6912794691)) (lf 8523800679) (lf 963856092365504536)) (node (node (lf 12013838499) (lf 8634103147273783115830) (lf 12013838499) (lf 12013838499)) (node (lf 14698586323) (lf 891813891356016662) (lf 14698586323) (lf 14698586323)) (lf 3293453) (lf 9150620972045170425880)) (node (node (lf 1400875) (lf 8855419052257054507084) (lf 1400875) (lf 1400875)) (node (lf 140202699612375) (lf 1071975469710950438) (lf 140202699612375) (lf 140202699612375)) (lf 3490133) (lf 117659825176662))) (node (node (node (lf 1207006482449645572) (lf 100067638509622) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 136901614280857) (lf 1080990361923141728) (lf 136901614280857) (lf 136901614280857)) (lf 62129856897071) (lf 139650057355275)) (node (node (lf 972878684850667656) (lf 1080990366486626406) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 14698520779) (lf 909828289194442764) (lf 14698520779) (lf 14698520779)) (lf 2039929) (lf 1080958478770372632)) (node (node (lf 125906229436579) (lf 1053954475473846348) (lf 125906229436579) (lf 125906229436579)) (node (lf 52232641372183) (lf 8191210137324945391642) (lf 52232641372183) (lf 52232641372183)) (lf 3195163) (lf 12483723420)) (node (node (lf 95119165653132) (lf 8043744303011894837332) (lf 95119165653132) (lf 95119165653132)) (node (lf 15369789635) (lf 127556101013566) (lf 15369789635) (lf 15369789635)) (lf 3514795) (lf 1053942379906416694))) (node (node (node (lf 3288604689) (lf 136351925567608) (lf 3288604689) (lf 3288604689)) (node (lf 139650796044470) (lf 9372063010803357253738) (lf 139650796044470) (lf 139650796044470)) (lf 62129856716849) (lf 1053954470104891403)) (node (node (lf 87971467575436) (lf 1116994974384062518) (lf 87971467575436) (lf 87971467575436)) (node (lf 14027432139) (lf 936831191234035732) (lf 14027432139) (lf 14027432139)) (lf 1720444884563640382) (lf 837769596450029592)) (node (node (lf 10847144912192639614982) (lf 1026940574290968666) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 136903762043093) (lf 127555698163744) (lf 136903762043093) (lf 136903762043093)) (lf 3244331) (lf 116560716070996)) (node (node (lf 16107577516) (lf 9150666041026793046100) (lf 16107577516) (lf 16107577516)) (node (lf 15638241445) (lf 130857454469230) (lf 15638241445) (lf 15638241445)) (lf 3375473) (lf 981896880496263244)))) (node (node (node (node (lf 1409359877) (lf 1144031964640034902) (lf 1409359877) (lf 1409359877)) (node (lf 30239992635415) (lf 8855491115348650704982) (lf 30239992635415) (lf 30239992635415)) (node (lf 15638257893) (lf 1071984269562069086) (lf 15638257893) (lf 15638257893)) (lf 3219847)) (node (node (lf 84023517546408279848181766) (lf 1144030865665278036) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 15369609411) (lf 855785093397463048) (lf 15369609411) (lf 15369609411)) (lf 2023651) (lf 136347495694343)) (node (node (lf 1319068) (lf 8855401025763917086774) (lf 1319068) (lf 1319068)) (node (lf 7584096337) (lf 15571025940) (lf 7584096337) (lf 7584096337)) (lf 3318163) (lf 9150548914451132366872)) (node (node (lf 15637880997) (lf 1144050657277231224) (lf 15637880997) (lf 15637880997)) (node (lf 122060489244874) (lf 972874287675736102) (lf 122060489244874) (lf 122060489244874)) (lf 3375437) (lf 126454307012704))) (node (node (node (lf 1677860873) (lf 1117018063457157220) (lf 1677860873) (lf 1677860873)) (node (lf 9076653869361651925142) (lf 8855491117547673960538) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 131407411962027) (lf 128654404042763)) (node (node (lf 1261025489527685140) (lf 125356405981280) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 15503909063) (lf 7453205258689818394636) (lf 15503909063) (lf 15503909063)) (lf 7986667575) (lf 1080949682677350424)) (node (node (lf 12013887651) (lf 8855473083357955145782) (lf 12013887651) (lf 12013887651)) (node (lf 14430134467) (lf 127555698081814) (lf 14430134467) (lf 14430134467)) (lf 3260687) (lf 12081004700)) (node (node (lf 129204227498147) (lf 1053954470105055308) (lf 129204227498147) (lf 129204227498147)) (node (lf 53332689952801) (lf 1044946175633473578) (lf 53332689952801) (lf 53332689952801)) (lf 3490135) (lf 126455918198886))) (node (node (node (lf 112711552966797) (lf 1080963978207559734) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015911276699) (lf 1117021358502264928) (lf 105015911276699) (lf 105015911276699)) (lf 13503584177088541540398) (lf 1080963973643681803)) (node (node (lf 10404368998033136959498) (lf 1117021362528911466) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 129207314784459) (lf 127555697999884) (lf 129207314784459) (lf 129207314784459)) (lf 3080313) (lf 102266662223896)) (node (node (lf 12148056197) (lf 1026937275756085332) (lf 12148056197) (lf 12148056197)) (node (lf 12618104422856248573974) (lf 1044949473094664218) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3211553) (lf 119858848301146)) (node (node (lf 4228259887) (lf 8855401042256591503444) (lf 4228259887) (lf 4228259887)) (node (lf 15504007331) (lf 127556637884486) (lf 15504007331) (lf 15504007331)) (lf 3457381) (lf 116560716202068))) (node (node (node (lf 1543675923) (lf 981896881033134156) (lf 1543675923) (lf 1543675923)) (node (lf 516145) (lf 936823494652624904) (lf 516145) (lf 516145)) (lf 1657386792661942320) (lf 1080980466318344203)) (node (node (lf 10738704524) (lf 8486421108292781178934) (lf 10738704524) (lf 10738704524)) (node (lf 114362968260748) (lf 101165807435796) (lf 114362968260748) (lf 114362968260748)) (lf 17114783967) (lf 981886983549435928)) (node (node (lf 15503646887) (lf 125356808634464) (lf 15503646887) (lf 15503646887)) (node (lf 136354006221012) (lf 7674755349754201849888) (lf 136354006221012) (lf 136354006221012)) (lf 3244337) (lf 126456320720998)) (node (node (lf 12282405043) (lf 8486484176279750525014) (lf 12282405043) (lf 12282405043)) (node (lf 13208400242012121219142) (lf 8781587032269226901566) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3482023) (lf 1144026467081896012))))) (node (node (node (node (node (lf 286739) (lf 1035944474071318612) (lf 286739) (lf 286739)) (node (lf 12282388643) (lf 1026938369496318038) (lf 12282388643) (lf 12282388643)) (node (lf 135805324288199) (lf 127557845958726) (lf 135805324288199) (lf 135805324288199)) (lf 3473779)) (node (node (lf 12013723795) (lf 1080976072835465292) (lf 12013723795) (lf 12013723795)) (node (lf 5033746499) (lf 972859992011096072) (lf 5033746499) (lf 5033746499)) (lf 16175194289) (lf 1080981565829988363)) (node (node (lf 2080595991) (lf 7896161326730020814902) (lf 2080595991) (lf 2080595991)) (node (lf 1663175) (lf 999892582073188372) (lf 1663175) (lf 1663175)) (lf 140204310388959) (lf 918817893310365720)) (node (node (lf 11208532105) (lf 1035953271103864932) (lf 11208532105) (lf 11208532105)) (node (lf 136354006204568) (lf 828753601907441700) (lf 136354006204568) (lf 136354006204568)) (lf 3350935) (lf 1035944472997576788))) (node (node (node (lf 9463472261) (lf 1080983768879988826) (lf 9463472261) (lf 9463472261)) (node (lf 101717107957927) (lf 9372062999808240975958) (lf 101717107957927) (lf 101717107957927)) (lf 16712081641) (lf 3441023)) (node (node (lf 118209782145171) (lf 1053959972629332054) (lf 118209782145171) (lf 118209782145171)) (node (lf 15369674885) (lf 999900281473581064) (lf 15369674885) (lf 15369674885)) (lf 1728691) (lf 1080992560946429963)) (node (node (lf 2885984291) (lf 9371927874227233570870) (lf 2885984291) (lf 2885984291)) (node (lf 16107839692) (lf 972865490508840982) (lf 16107839692) (lf 16107839692)) (lf 3383707) (lf 1080947480969609240)) (node (node (lf 15637880969) (lf 8412679180088710447180) (lf 15637880969) (lf 15637880969)) (node (lf 53332690034775) (lf 118759605190694) (lf 53332690034775) (lf 53332690034775)) (lf 3244369) (lf 1035953269090599012))) (node (node (node (lf 221195) (lf 1144046258291196016) (lf 221195) (lf 221195)) (node (lf 101717107974297) (lf 9372063002007264231514) (lf 101717107974297) (lf 101717107974297)) (lf 130857655943338) (lf 119858847760395)) (node (node (lf 119307280507017) (lf 139650057355360) (lf 119307280507017) (lf 119307280507017)) (node (lf 22012362760) (lf 7305676342096147333132) (lf 22012362760) (lf 22012362760)) (lf 17114783975) (lf 918828892184739864)) (node (node (lf 1315106069256880132) (lf 9372062982216054931510) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1744981) (lf 1071975468637208598) (lf 1744981) (lf 1744981)) (lf 3162391) (lf 11544002656)) (node (node (lf 128655344099490) (lf 8855464088253328293964) (lf 128655344099490) (lf 128655344099490)) (node (lf 1859683) (lf 936849889374634032) (lf 1859683) (lf 1859683)) (lf 3490139) (lf 102266796605494))) (node (node (node (lf 1140957193) (lf 117660227895382) (lf 1140957193) (lf 1140957193)) (node (lf 104466155389082) (lf 9371981942711529554020) (lf 104466155389082) (lf 104466155389082)) (lf 16175194343) (lf 126456320278539)) (node (node (lf 120409073868947) (lf 954865387798429750) (lf 120409073868947) (lf 120409073868947)) (node (lf 1679437) (lf 8191264172823892541452) (lf 1679437) (lf 1679437)) (lf 16712016057) (lf 98966247833624)) (node (node (lf 125905692565637) (lf 117660227207254) (lf 125905692565637) (lf 125905692565637)) (node (lf 122609976631495) (lf 7010555469509138186272) (lf 122609976631495) (lf 122609976631495)) (lf 3227941) (lf 131953476206704)) (node (node (lf 4228243495) (lf 9371972926716181774420) (lf 4228243495) (lf 4228243495)) (node (lf 23891583074) (lf 999913478834339920) (lf 23891583074) (lf 23891583074)) (lf 3391851) (lf 126456320852070)))) (node (node (node (node (lf 1597573) (lf 1144030865128407124) (lf 1597573) (lf 1597573)) (node (lf 6863008549520194945170) (lf 1117010363385905238) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076870068535266394278) (lf 127557845991498) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408249)) (node (node (lf 945853788618670227) (lf 981901279079645268) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1859779) (lf 972865489569316872) (lf 1859779) (lf 1859779)) (lf 16174948529) (lf 1053962166686400523)) (node (node (lf 6375596055) (lf 8855392018564662329398) (lf 6375596055) (lf 6375596055)) (node (lf 1958087) (lf 114361557975060) (lf 1958087) (lf 1958087)) (lf 1148553160883421374) (lf 8486457120597125791768)) (node (node (lf 15637815463) (lf 1144039662160953444) (lf 15637815463) (lf 15637815463)) (node (lf 1558297154224275530) (lf 936849888569327652) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260743) (lf 1035945572509204566))) (node (node (node (lf 1155205) (lf 126455380754528) (lf 1155205) (lf 1155205)) (node (lf 105015642841239) (lf 1080983764853325914) (lf 105015642841239) (lf 105015642841239)) (lf 61030076604459) (lf 12483526663)) (node (node (lf 117659959230615) (lf 119858847809626) (lf 117659959230615) (lf 117659959230615)) (node (lf 125358554235012) (lf 8781505937789120135176) (lf 125358554235012) (lf 125358554235012)) (lf 8121147495) (lf 98966516727832)) (node (node (lf 6644097059) (lf 1080963973644025910) (lf 6644097059) (lf 6644097059)) (node (lf 5704933395) (lf 972868789043773462) (lf 5704933395) (lf 5704933395)) (lf 3293449) (lf 8634103130781108699160)) (node (node (lf 1044936279761125512) (lf 9371909871923351961676) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 69825498701855) (lf 972881984257245222) (lf 69825498701855) (lf 69825498701855)) (lf 3391829) (lf 12483723436))) (node (node (node (lf 1206973497100812292) (lf 954863188640956470) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 136901614297241) (lf 1117018059967332448) (lf 136901614297241) (lf 136901614297241)) (lf 62129856929895) (lf 128654940913675)) (node (node (lf 828750302635278472) (lf 1117018063994028132) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12175256454401242972170) (lf 8781415867995595816972) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 16577781943) (lf 1026915283241828376)) (node (node (lf 15369281699) (lf 112162669068364) (lf 15369281699) (lf 15369281699)) (node (lf 14497259730) (lf 936849887898239002) (lf 14497259730) (lf 14497259730)) (lf 3293463) (lf 131952939335792)) (node (node (lf 792728653582860428) (lf 9150666036628746534988) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7181492323) (lf 936853188446388286) (lf 7181492323) (lf 7181492323)) (lf 3440993) (lf 981884785868357686))) (node (node (node (lf 2214731785) (lf 126456320917606) (lf 2214731785) (lf 2214731785)) (node (lf 11732696719070564040734) (lf 9372026979807314968678) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 17114718439) (lf 981896874993221643)) (node (node (lf 981886983818403986) (lf 1026922981836488758) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1495239061920104460) (lf 127557845483532) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 2089087) (lf 1080962876816883736)) (node (node (lf 56628540203047) (lf 1080981570796257366) (lf 56628540203047) (lf 56628540203047)) (node (lf 9076770979996205891734) (lf 936849888300892192) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227943) (lf 1035927980323160118)) (node (node (lf 7583703087) (lf 9371981933915436531796) (lf 7583703087) (lf 7583703087)) (node (lf 23891583012) (lf 130856380727406) (lf 23891583012) (lf 23891583012)) (lf 3285391) (lf 139650460385406)))) (node (node (node (node (lf 106663500726404) (lf 1053959972092461142) (lf 106663500726404) (lf 106663500726404)) (node (lf 12148162724) (lf 9371972927815693402198) (lf 12148162724) (lf 12148162724)) (node (lf 9076870067985174806694) (lf 8781650092559614853200) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506553)) (node (node (lf 47832447000599) (lf 1053958873117704276) (lf 47832447000599) (lf 47832447000599)) (node (lf 14161633475) (lf 972870987127537672) (lf 14161633475) (lf 14161633475)) (lf 811091) (lf 128649974775819)) (node (node (lf 6509830169) (lf 8412679167994082541622) (lf 6509830169) (lf 6509830169)) (node (lf 6510223437) (lf 130854232637460) (lf 6510223437) (lf 6510223437)) (lf 17047683312) (lf 8043744270026546003992)) (node (node (lf 11879620745) (lf 1080992565912535146) (lf 11879620745) (lf 11879620745)) (node (lf 12765570287405265141786) (lf 828755801064947750) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3490121) (lf 119857237196890))) (node (node (node (lf 319495) (lf 139649520484448) (lf 319495) (lf 319495)) (node (lf 135801968320663) (lf 9371972930014716657754) (lf 135801968320663) (lf 135801968320663)) (lf 1630363545428901930) (lf 12081004555)) (node (node (lf 13745439023113) (lf 1080983769416859738) (lf 13745439023113) (lf 13745439023113)) (node (lf 6912925767) (lf 6272586616372495335436) (lf 6912925767) (lf 6912925767)) (lf 8523800663) (lf 1026906487148806168)) (node (node (lf 15235063971) (lf 8855464076158700388406) (lf 15235063971) (lf 15235063971)) (node (lf 14295916739) (lf 936849887629803542) (lf 14295916739) (lf 14295916739)) (lf 3162383) (lf 9150638986443679940632)) (node (node (lf 1342097980609806346) (lf 9150566957436944203852) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 17114587355) (lf 1044957170481479718) (lf 17114587355) (lf 17114587355)) (lf 3359063) (lf 119858848432218))) (node (node (node (lf 95118293049477) (lf 1026920782679015478) (lf 95118293049477) (lf 95118293049477)) (node (lf 16711622809) (lf 1117019159478976608) (lf 16711622809) (lf 16711622809)) (lf 69826438324327) (lf 918834384642424843)) (node (node (lf 972878685320454280) (lf 1117019163505655910) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 15772262603) (lf 936849886958714892) (lf 15772262603) (lf 15772262603)) (lf 25233924214) (lf 1116987275789402136)) (node (node (lf 12148121765) (lf 1080976073238118476) (lf 12148121765) (lf 12148121765)) (node (lf 12618104422856248672326) (lf 7674755346455666966554) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3244315) (lf 112162266906700)) (node (node (lf 96768634421388) (lf 8412679184486756958292) (lf 96768634421388) (lf 96768634421388)) (node (lf 15369789603) (lf 1071961177267748926) (lf 15369789603) (lf 15369789603)) (lf 3375461) (lf 1116992774689718326))) (node (node (node (lf 5436088337) (lf 139650460450942) (lf 5436088337) (lf 5436088337)) (node (lf 17047216314) (lf 9372063014101892137072) (lf 17047216314) (lf 17047216314)) (lf 202317723713616) (lf 1080976068271767563)) (node (node (lf 10738704538) (lf 1144016572148334646) (lf 10738704538) (lf 10738704538)) (node (lf 114912724082829) (lf 118757322309652) (lf 114912724082829) (lf 114912724082829)) (lf 1720444884563509310) (lf 8412535036313332006936)) (node (node (lf 10847144912193109417990) (lf 1053962172055240794) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 119311441764505) (lf 1071957877122252832) (lf 119311441764505) (lf 119311441764505)) (lf 3309867) (lf 117660227698774)) (node (node (lf 1466419) (lf 9372026969911710318676) (lf 1466419) (lf 1466419)) (node (lf 127558718603428) (lf 1044943977952362558) (lf 127558718603428) (lf 127558718603428)) (lf 3408241) (lf 112161729544268)))) (node (node (node (node (lf 2483101701) (lf 119858310938714) (lf 2483101701) (lf 2483101701)) (node (lf 34638307581975) (lf 9150639020528540401750) (lf 34638307581975) (lf 34638307581975)) (lf 16175145191) (lf 3416479)) (node (node (lf 84023517546408279781031942) (lf 981902378591273046) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15369674947) (lf 891813890416492552) (lf 15369674947) (lf 15369674947)) (lf 2023635) (lf 139646433230859)) (node (node (lf 1319064) (lf 9150548930943806783542) (lf 1319064) (lf 1319064)) (node (lf 6510223377) (lf 7010456384819777716246) (lf 6510223377) (lf 6510223377)) (lf 3350935) (lf 9371909843336049639448)) (node (node (lf 15637717129) (lf 8412670172889455689804) (lf 15637717129) (lf 15637717129)) (node (lf 122060489244826) (lf 855785095410728998) (lf 122060489244826) (lf 122060489244826)) (lf 3391821) (lf 128653330301024))) (node (node (node (lf 9739988966106397196292) (lf 1144039661221429348) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 9076626847213796245654) (lf 9150639022727563657306) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 131407411765419) (lf 12483723275)) (node (node (lf 1261025489527685128) (lf 126455917625440) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 126458200121538) (lf 972867688861040652) (lf 126458200121538) (lf 126458200121538)) (lf 17114800375) (lf 1116978479696379928)) (node (node (lf 15235113123) (lf 9371981917422762115126) (lf 15235113123) (lf 15235113123)) (node (lf 14430134419) (lf 1071957876451164182) (lf 14430134419) (lf 14430134419)) (lf 3293455) (lf 100067102130230)) (node (node (lf 129205167038635) (lf 1080976068271931468) (lf 129205167038635) (lf 129205167038635)) (node (lf 193520556818512) (lf 8191291210914331230250) (lf 193520556818512) (lf 193520556818512)) (lf 3359067) (lf 128654941454442))) (node (node (node (lf 94568470126724) (lf 1116992775226589238) (lf 94568470126724) (lf 94568470126724)) (node (lf 105015911211163) (lf 1144042956669141088) (lf 105015911211163) (lf 105015911211163)) (lf 13503584176538450182190) (lf 112162668904459)) (node (node (lf 10404368998033136959498) (lf 1144042960293183594) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15772246211) (lf 1071957875780075532) (lf 15772246211) (lf 15772246211)) (lf 16712130793) (lf 918833290231250968)) (node (node (lf 15369412773) (lf 1053958873520357460) (lf 15369412773) (lf 15369412773)) (node (lf 119311441748119) (lf 127557845598234) (lf 119311441748119) (lf 119311441748119)) (lf 3244321) (lf 12080873568)) (node (node (lf 7449485359) (lf 9371909876321398472788) (lf 7449485359) (lf 7449485359)) (node (lf 15772442819) (lf 1071965575314260038) (lf 15772442819) (lf 15772442819)) (lf 3506533) (lf 117660227829846))) (node (node (node (lf 1812111379) (lf 112162266415180) (lf 1812111379) (lf 1812111379)) (node (lf 516129) (lf 118756382769160) (lf 516129) (lf 516129)) (lf 202317723467824) (lf 1144030862041055243)) (node (node (lf 2214846491) (lf 8633995060882726027318) (lf 2214846491) (lf 2214846491)) (node (lf 1712331) (lf 118757993480212) (lf 1712331) (lf 1712331)) (lf 17114783935) (lf 1026922979823222808)) (node (node (lf 127005875298467) (lf 126456320278624) (lf 127005875298467) (lf 127005875298467)) (node (lf 119311374647448) (lf 972891879459389472) (lf 119311374647448) (lf 119311374647448)) (lf 3309875) (lf 128655343976554)) (node (node (lf 12550840499) (lf 8634058128869695373398) (lf 12550840499) (lf 12550840499)) (node (lf 13208400242012121219110) (lf 1071975471321563198) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3506545) (lf 963886880033259604))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1053958872580833364) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282388627) (lf 1035945568885276758) (lf 12282388627) (lf 12282388627)) (node (lf 131407143526599) (lf 1071975471858434118) (lf 131407143526599) (lf 131407143526599)) (lf 3506547)) (node (node (lf 14161207443) (lf 1117004869854494796) (lf 14161207443) (lf 14161207443)) (node (lf 1630403) (lf 1044917586049024008) (lf 1630403) (lf 1630403)) (lf 16175145169) (lf 1144031961552699403)) (node (node (lf 4228112411) (lf 8412670160794827784246) (lf 4228112411) (lf 4228112411)) (node (lf 1827019) (lf 104465953177620) (lf 1827019) (lf 1827019)) (lf 140204310388927) (lf 8855355973274968883224)) (node (node (lf 15637733541) (lf 1053967669613379684) (lf 15637733541) (lf 15637733541)) (node (lf 1794139) (lf 972868789983297572) (lf 1794139) (lf 1794139)) (lf 3522881) (lf 1080980469271363668))) (node (node (node (lf 11074084997) (lf 1117012565899018330) (lf 11074084997) (lf 11074084997)) (node (lf 101717107957911) (lf 1026940568519573594) (lf 101717107957911) (lf 101717107957911)) (lf 1117024664621465828) (lf 3473791)) (node (node (lf 100065759912082) (lf 1080981570393604182) (lf 100065759912082) (lf 100065759912082)) (node (lf 125358554316994) (lf 127555697967112) (lf 125358554316994) (lf 125358554316994)) (lf 135255098540210) (lf 1144042956669141003)) (node (node (lf 6644080675) (lf 1026920777310273590) (lf 6644080675) (lf 6644080675)) (node (lf 1728595) (lf 1044923084546768918) (lf 1728595) (lf 1728595)) (lf 3178761) (lf 1116976278525444120)) (node (node (lf 828759099600830600) (lf 8634040108973627719756) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 69825498701915) (lf 999900283486847014) (lf 69825498701915) (lf 69825498701915)) (lf 3260753) (lf 1144039660147687524))) (node (node (node (lf 352267) (lf 1144050656337707128) (lf 352267) (lf 352267)) (node (lf 136901614297269) (lf 1035953265466703968) (lf 136901614297269) (lf 136901614297269)) (lf 129207784521898) (lf 125356405981195)) (node (node (lf 119309428007063) (lf 1035953270701211748) (lf 119309428007063) (lf 119309428007063)) (node (lf 1663051) (lf 7453250294686092181516) (lf 1663051) (lf 1663051)) (lf 17114783959) (lf 954857689203769368)) (node (node (lf 160535408844804) (lf 954875283671515212) (lf 160535408844804) (lf 160535408844804)) (node (lf 22817710162) (lf 828753601236353050) (lf 22817710162) (lf 22817710162)) (lf 3211543) (lf 125355869569124)) (node (node (lf 97318390292645) (lf 9371972922318135263308) (lf 97318390292645) (lf 97318390292645)) (node (lf 6913040483) (lf 118759605272624) (lf 6913040483) (lf 6913040483)) (lf 3318163) (lf 918834391085056054))) (node (node (node (lf 2214731789) (lf 119859251150938) (lf 2214731789) (lf 2214731789)) (node (lf 102816283967642) (lf 8855491123045232099428) (lf 102816283967642) (lf 102816283967642)) (lf 140203773485287) (lf 128655343566859)) (node (node (lf 102265051635858) (lf 963872587053187126) (lf 102265051635858) (lf 102265051635858)) (node (lf 44535388921869) (lf 1044946173620207628) (lf 44535388921869) (lf 44535388921869)) (lf 16711884985) (lf 1026919681288339480)) (node (node (lf 125906229436549) (lf 1026938375267713110) (lf 125906229436549) (lf 125906229436549)) (node (lf 9076798002144061571270) (lf 7305703374689027883040) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3309861) (lf 136351522717816)) (node (node (lf 7449468967) (lf 8634112170965712289876) (lf 7449468967) (lf 7449468967)) (node (lf 195719848542244) (lf 127557308973136) (lf 195719848542244) (lf 195719848542244)) (lf 3441003) (lf 128655344107626)))) (node (node (node (node (lf 1335443) (lf 981902378054402134) (lf 1335443) (lf 1335443)) (node (lf 101167217918116) (lf 8634103164865969160278) (lf 101167217918116) (lf 101167217918116)) (node (lf 8781695141208057757862) (lf 1044957172897398858) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424633)) (node (node (lf 1243006692703223812) (lf 116560312926292) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 13624729795) (lf 1044923083607244808) (lf 13624729795) (lf 13624729795)) (lf 1085498367650955440) (lf 1080983764853276683)) (node (node (lf 6375858207) (lf 9371900852629469298742) (lf 6375858207) (lf 6375858207)) (node (lf 1958111) (lf 14497021972) (lf 1958111) (lf 1958111)) (lf 2089209) (lf 8634031073187070640152)) (node (node (lf 15637880999) (lf 1053968769125007462) (lf 15637880999) (lf 15637880999)) (node (lf 1558297154224275482) (lf 118759605174308) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3342663) (lf 1080981568782991446))) (node (node (node (lf 1351813) (lf 128654404042848) (lf 1351813) (lf 1351813)) (node (lf 100617327796375) (lf 1117012562409160794) (lf 100617327796375) (lf 100617327796375)) (lf 58830516477995) (lf 12483526667)) (node (node (lf 117659959222418) (lf 1026940573888315482) (lf 117659959222418) (lf 117659959222418)) (node (lf 125358554316932) (lf 127557845450760) (lf 125358554316932) (lf 125358554316932)) (lf 8121147479) (lf 102265051611160)) (node (node (lf 11208532131) (lf 1116992771199860790) (lf 11208532131) (lf 11208532131)) (node (lf 6107619411) (lf 828759098526138390) (lf 6107619411) (lf 6107619411)) (lf 3195149) (lf 9150611964845915668504)) (node (node (lf 1044936280432230536) (lf 981896875395989580) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 69825364451415) (lf 8191291208715307974694) (lf 69825364451415) (lf 69825364451415)) (lf 3424597) (lf 112162267037772))) (node (node (node (lf 9887797105876965343236) (lf 963870387895713846) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12416622745) (lf 1144039658134208608) (lf 12416622745) (lf 12416622745)) (lf 69826572574827) (lf 131953475846155)) (node (node (lf 972865490711134344) (lf 1144039661758300260) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12175328511995280900106) (lf 828759097855049740) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 16577650871) (lf 1035922482496585752)) (node (node (lf 99517413499043) (lf 1026932877709574220) (lf 99517413499043) (lf 99517413499043)) (node (lf 1761367) (lf 118759605092378) (lf 1761367) (lf 1761367)) (lf 3326231) (lf 136350985846904)) (node (node (lf 96768634470564) (lf 9372026965513663807564) (lf 96768634470564) (lf 96768634470564)) (node (lf 15504023779) (lf 118760007991358) (lf 15504023779) (lf 15504023779)) (lf 3473761) (lf 100067101638710))) (node (node (node (lf 3288473609) (lf 128655344173162) (lf 3288473609) (lf 3288473609)) (node (lf 140200551866551) (lf 9372063008604333998182) (lf 140200551866551) (lf 140200551866551)) (lf 1144046262788374758) (lf 112156629106695)) (node (node (lf 119859250946194) (lf 1035930181091246134) (lf 119859250946194) (lf 119859250946194)) (node (lf 182524098199564) (lf 8781650055176219508748) (lf 182524098199564) (lf 182524098199564)) (lf 69826438225983) (lf 1116991673835913240)) (node (node (lf 10846928735012479320070) (lf 1117010367815286870) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 9076798002144061472918) (lf 118759605141536) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3260711) (lf 1053942378832674870)) (node (node (lf 1369155862660497424) (lf 8855491114249139077204) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 15638241507) (lf 127558248497246) (lf 15638241507) (lf 15638241507)) (lf 3309935) (lf 954875282731991116)))) (node (node (node (node (lf 1089541) (lf 1080981569856733270) (lf 1089541) (lf 1089541)) (node (lf 12349513892) (lf 8634112172065223917654) (lf 12349513892) (lf 12349513892)) (node (lf 132506789404901) (lf 127558248759390) (lf 132506789404901) (lf 132506789404901)) (lf 3539321)) (node (node (lf 84022336846697872777953286) (lf 1080980470881976404) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15235375299) (lf 828759097586614280) (lf 15235375299) (lf 15235375299)) (lf 679987) (lf 131948912312327)) (node (node (lf 6509830161) (lf 8486466144289054965814) (lf 6509830161) (lf 6509830161)) (node (lf 7583965261) (lf 999910174259494932) (lf 7583965261) (lf 7583965261)) (lf 3195139) (lf 963853889584152600)) (node (node (lf 15637815461) (lf 1117021362931564650) (lf 15637815461) (lf 15637815461)) (node (lf 122610245066907) (lf 972870989140803622) (lf 122610245066907) (lf 122610245066907)) (lf 3162443) (lf 1117012564825276506))) (node (node (node (lf 581639) (lf 1035953270164340836) (lf 581639) (lf 581639)) (node (lf 7010591510958326464662) (lf 8634112174264247173210) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1630361895557480490) (lf 116559775956999)) (node (node (lf 18143619768329) (lf 1117012566435889242) (lf 18143619768329) (lf 18143619768329)) (node (lf 12027736550504384708614) (lf 7453178237092054122508) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 8523800631) (lf 1035913686403563544)) (node (node (lf 11476983971) (lf 9371972910223507357750) (lf 11476983971) (lf 11476983971)) (node (lf 14295916691) (lf 118759605059606) (lf 14295916691) (lf 14295916691)) (lf 3211535) (lf 9150666008041444212760)) (node (node (lf 10994736874783047434250) (lf 9371927886321861476428) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 17114587351) (lf 127555698245674) (lf 17114587351) (lf 17114587351)) (lf 3408215) (lf 12081004640))) (node (node (node (lf 112710479093893) (lf 1035927981933772854) (lf 112710479093893) (lf 112710479093893)) (node (lf 1116994424628740248) (lf 1144040757645852768) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 61030076833839) (lf 100062001020939)) (node (node (lf 1269787) (lf 1144040761269928038) (lf 1269787) (lf 1269787)) (node (lf 120410282221763) (lf 118759604977676) (lf 120410282221763) (lf 120410282221763)) (lf 25233924214) (lf 1144008873553674264)) (node (node (lf 11611185285) (lf 1117004870257147980) (lf 11611185285) (lf 11611185285)) (node (lf 12618104422856248672278) (lf 8191264180520473935898) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3293467) (lf 116560313417812)) (node (node (lf 3288719403) (lf 8486466160781729382484) (lf 3288719403) (lf 3288719403)) (node (lf 15772475619) (lf 118760544862278) (lf 15772475619) (lf 15772475619)) (lf 3391845) (lf 1144014372453990454))) (node (node (node (lf 5436219409) (lf 954875283268862028) (lf 5436219409) (lf 5436219409)) (node (lf 17047216310) (lf 828739306377019400) (lf 17047216310) (lf 17047216310)) (lf 202317723713584) (lf 1144026463994478603)) (node (node (lf 87971467575436) (lf 8043699250522946633782) (lf 87971467575436) (lf 87971467575436)) (node (lf 13758980237) (lf 127553415331860) (lf 13758980237) (lf 13758980237)) (lf 1720444884026638398) (lf 8855256894083166552088)) (node (node (lf 12282290339) (lf 1117012566838542426) (lf 12282290339) (lf 12282290339)) (node (lf 136903762043033) (lf 972886381901168672) (lf 136903762043033) (lf 136903762043033)) (lf 3178801) (lf 12483526752)) (node (node (lf 3691405347) (lf 981902372954128470) (lf 3691405347) (lf 3691405347)) (node (lf 1892455) (lf 8781541996272953114686) (lf 1892455) (lf 1892455)) (lf 3441009) (lf 1080976072298594380)))) (node (node (node (node (lf 1409392645) (lf 1026940573351444570) (lf 1409392645) (lf 1409392645)) (node (lf 11437512784544503578662) (lf 9371999949413457674326) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 16712016103) (lf 3359103)) (node (node (lf 100615582834835) (lf 117659824554070) (lf 100615582834835) (lf 100615582834835)) (node (lf 15369674957) (lf 909828288926007304) (lf 15369674957) (lf 15369674957)) (lf 2023603) (lf 1053967664244621323)) (node (node (lf 10805805208) (lf 9371909859828724056118) (lf 10805805208) (lf 10805805208)) (node (lf 62128917192721) (lf 8191048005539336503318) (lf 62128917192721) (lf 62128917192721)) (lf 3449251) (lf 981868288093667352)) (node (node (lf 12416589961) (lf 8634031101774372962380) (lf 12416589961) (lf 12416589961)) (node (lf 122060489179290) (lf 891813892429758502) (lf 122060489179290) (lf 122060489179290)) (lf 3440973) (lf 131951865233504))) (node (node (node (lf 10268778629) (lf 1117019162968784998) (lf 10268778629) (lf 10268778629)) (node (lf 9076653869361651826838) (lf 9371999951612480929882) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 129207851638955) (lf 112162266251275)) (node (node (lf 88520954929289) (lf 128654940913760) (lf 88520954929289) (lf 88520954929289)) (node (lf 5436399625) (lf 6272640659568023879692) (lf 5436399625) (lf 5436399625)) (lf 16712130791) (lf 1144000077460652056)) (node (node (lf 8338730055520019054755) (lf 8855491097756464660534) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698569923) (lf 8191210135125922136086) (lf 14698569923) (lf 14698569923)) (lf 3326223) (lf 12483657884)) (node (node (lf 129205167022243) (lf 1117004865827766348) (lf 129205167022243) (lf 129205167022243)) (node (lf 193520556818464) (lf 1044957170749915178) (lf 193520556818464) (lf 193520556818464)) (lf 3391835) (lf 131953476337776))) (node (node (node (lf 112160656171140) (lf 1144014372990861366) (lf 112160656171140) (lf 112160656171140)) (node (lf 102816351084699) (lf 1117024657037197408) (lf 102816351084699) (lf 102816351084699)) (lf 132507192090855) (lf 117660227125259)) (node (node (lf 102814874558611) (lf 1117024661063794800) (lf 102814874558611) (lf 102814874558611)) (node (lf 15772377291) (lf 7453340366678639755276) (lf 15772377291) (lf 15772377291)) (lf 16712130777) (lf 954862087250280472)) (node (node (lf 15369281669) (lf 1117009268303659092) (lf 15369281669) (lf 15369281669)) (node (lf 122610110881943) (lf 972867690203217952) (lf 122610110881943) (lf 122610110881943)) (lf 3277089) (lf 125356406440036)) (node (node (lf 3154468903) (lf 1053958868151566420) (lf 3154468903) (lf 3154468903)) (node (lf 15772442787) (lf 936859785516154954) (lf 15772442787) (lf 15772442787)) (lf 3424615) (lf 119859251085402))) (node (node (node (lf 1812127763) (lf 1026932877306921036) (lf 1812127763) (lf 1812127763)) (node (lf 4228259873) (lf 127552475791368) (lf 4228259873) (lf 4228259873)) (lf 16175194345) (lf 117654187327499)) (node (node (lf 2214846487) (lf 8855355989767643299894) (lf 2214846487) (lf 2214846487)) (node (lf 1712327) (lf 127554086502420) (lf 1712327) (lf 1712327)) (lf 17114718431) (lf 1053944577587494936)) (node (node (lf 126456052375714) (lf 128655343566944) (lf 126456052375714) (lf 126456052375714)) (node (lf 1117012018962530456) (lf 1044949473497317408) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3359031) (lf 136351925371000)) (node (node (lf 12148170915) (lf 8855419057754612645974) (lf 12148170915) (lf 12148170915)) (node (lf 13208400238163494748198) (lf 1071984267414585406) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3359091) (lf 981901278542774356))))))
set_option maxRecDepth 524288 in
private def p25649 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3486267823a9a23344468b4d1f89420fd4017828b05513476198834c9a37133c051823a9a3306f41334d17889e10d268ac3d10881344e16d839a9a23171c2cd4d0f8b5a0eac686c5cb0779342e071839c9a13314c26c4d0787aa0052682c3a70721199630a84d88c93183426c46398cca19240fe82150c7205543244d0382aa0852680c115078533fe1ea83d3002933f618983bc99f70ccc1cd4cf98092011c21a4cf782ba083a67ac1bd088533ce1e883f499e306f41304cef8b42170a676c1fd04c133ae024804305d933a60248047167d339e26a8ce58c1e179a176c31905d91426284826299c732b464ec5c116a7183c26c4b3f879210da1c9c32b07252c7e263850c963b00b402f4109963a04140844b1d963e2c740868b52963f042c083810f163d04260848107167d1636297858a813b00cc1a98c9d0b1a0272670c3d70881337e012805e99bb0ec466dc3390735336604180e699af0e5c6134cd58216087404b45ff80de077c09485fe99a7039c075808b073503de02d80f6997f0f7c65f4cd187c2129a149c2930522129a667c5f1055133362ec85c10719332e0fd820e8ab315142ac457380ca006401e41b784ee080c1334125824a06dc2b98144999300bc154455b8232013c297855a998f17c41564233846608b42534cc587a2111a623c5430a61001e04c8c47000d32de14382a88c43004c155461d8a6a15622ffc0190bfd186e6218168804f009c02046198aca050a308c50104e9182628582768a5714ac01e4607850e0aaa302c2f900c1180e1f98601850e0ab22ffc1b70c0200f22fdcc95007917c6146828b094d17be28082768ae715942b9423f8ba20ef211bc237093e08fa031c03500c517a607f8cb6800303fc00040518086014201ec0310079036602280d882df00d40b740538086014a06ec04501b90136021804c859f012416742b7806e0ada0b9c03502e50276019809c813300cc04c409b8066026a04bc033012d0b3602482cc809f010c02745df86320ba20dbc047036d0b4602482d08bb3184430145d38c22177a2dcc6110b71167630885d88b2f18742ce45658c1215922a1c6090a8514d630c85348b1318642cb45878b12161a2e8c5d30ba117162e985c48b77174c2dd45b38ba616ca2d1c5d30b4516562e985948bc717ec2f445e18bf617822d0c5fb0b41164e2fd85928bb717ec2ed45198c4214622e3c6210bc516162c285f083f3171c0fc45ed8b8e17ba2b3c5c70acd157e2f6855e8ac7186c2b144998c0e12622bec605093114662ff849883f315f40fc40078a32001a661c0291875330606080a6997f0f7400a4cbd804a010265dc3ab101d32e618182fa996f01ec0598096996b004400482ac9967027c0464cb1805201020b8c03502e1326e135876a93fb092411c4175947e28ac1d589fc80c705d40314c998b16166630d8598992f018c64d809880a3006402846018a5615ca29fc53f00c514d629a80628ae3187430084988a6f00c400e803c800302dc03681d9000114b61dd867e800700c42fc4001806200042e3857102de00140018c96800300c4296854d000105d664c81748a2f001c03185370a2d15d62e38574995f04c40e8458f8b0a163a656c32f074a0e3a0dac047036916a625583a71915147628e85a88a47148c2d94cab98a60efa654c6230b7f18742df460f8c22183a29ec53d00c5329e2dd85d30c5116b630e85ac994b12d41d584f48c3f188430f8c82994708a4053456d8c1215b2295c6090a5514be30d852e8aef15dc0f74ca19856175264ccc990ad9327e012805c8a3b018c28e853e8a7314e40314c9d850a0d4c15b4001807a000404b453b8a76018a2a4c6090a91326e2a48c998c1214e229dc53b188e025a2a2c6190a8917e601e80630bf2149a2b4c6190ad1154e30d85528adf04c40e240db81b6018c2a985378c3614da2acc5590231152e2a585ed0add325e04b803d192b151430c85269927156c2a0c61b0a81146e28d85709923188c2f2c61d0bc9323e04180ee8aef018c2bb85f98c3214d2290c5210bf132361b5830b06d930be2558c2e99170c6c62b4c898b661364291c5230c291496292861e990f028c11e4c85895a1352641c4ab09e91496292860b09b1320625c82b506a931fe0fd821098fb12ac26c4c7b86620dcc1a64c79896e13d22bfc6210afd094e0fe8253042131de1de85ad0c3a172a63ac11101e931ce197838e98e30cc41ba834c98df093c636c1fd0421300e22882b51805301e15a8c0698d7025411046038c0612622d7c6110b5d31a604484a68aa3148c2a84c678b5616f631085bc8b0316f4310860a8a3f147c2c0822098cb0d542d585b58c4216d2631c26304ca08240e14c61894e317e007801107c1317609e81c298b713c423a8c598c3e18842f94c5789aa31561de8c538c1e18442e64c5186520d1a627c00900220aa2626c1330262099a625c267189304c40e1458d8b1a311e2f6854a988b07f41074c43826604d42534369860a0da2620c49b09420daa61fc4bf09d530f61d383c098770324020436f86de12741b44c3982ce054c00a4c37826e070261ac4d707ce30ce30685d78c3a175a618c2cb072530be26b84f3185b182c615c6210c3d30a625784d8984f022c0744c2589621362611c335066e0052610c13702fd307e1d2832f0719307618b831b137d) (q (ReplayFast.packedGroup 6 0x3af6227845511a53aee1958db49d730cac6da84ab19393ade00a820b1d6b0cf42534ea786120c8c0f88ea69d670cac63383929d6330ac6524eaf916622fc46e8ead865636d4633cc67068d3aae1d38c829d4f144c24784211d4d281e1d78a06980f1da475588a9180e2352755c4ab09aa30bc30684550b7e228c60f88b09d4f10747534d23867a02946914ea988aa30ba753c7570ece1d7c3b08ea5990a3a8e69a860c9d43171460f4e9f874e187a74ecc2b1ccd3a6e2de85c89d3316f41c94e9780b603e274ac3c318a7314c26d4e93889a27b2748c2b507f53a3e2278e309d1b0eac1df4e8b8b720d52744cc7d09aa12bc4554e878b66185463e4e85985639ea741c41b07e93a062278c2e8a4b12ac2928ca49cff345c2278e7d8bc6189c2794e69879239a46124c2d985a3092583cb07162a13bc5884e7b88a2361273cc42107e939de6728c849ceb05641fa46498c9216b42f28347092a10da739c1150d5939c609b81c4980f11546034e6f91a611544704e6d984a217a735cc7d079239a667284368ab7019c2ad4ddf8086377a6c4c0351b1136461ba8d90813b043404e4e47895e391a70ec07d1c39371e2278dc69b0f00746c34d33865e34ca733c26b18f117a601985e898bb10ec62e4e639cc60182732c19f034a123a731c00b03853986071839e9cbf038c72ec39d094a099a341c0490d06307c3464e5b89aa183c2cf4e5981c6391272bc203047139562ce83e69ca7327460f4e518012004468e82ac9c9f128c2084d6f88fa35bc26d4e4d894a08f2725c1fd04c539261d98d429c8f0ca41ac41c784ce071c625452b803214aa2a5c54b01353916199839c9c87129c2f88e4187b60052718c4ab1c6114ae032852a9c7f0f7416c84409ad7006c6b54e3d825e05fa71dc1bd039d38e62b1856a80bb00b402e4dd1895a0f1c6e884d69bcf0fe46f34e378202187a71ac0f100bd38ce19583469c631494278455b803e156a64ccd7109a915d607f8073192d06d60da8575193138be26d8e2d8656148a715c51104ed38a62a38541011d157e2af81189c4f04341a980989c4b14a401e4e23809a14c42b28d869c43043404b4e1f868a0aa2332c3550b76199270ec01f012115562a18554988f007c0338c469c3735bc23a4001843a000270cc61309b514be297804e8a3b14741904e17824605ba70ac45104d6361257cc38b15f12c2653c8b09057e2c32291c523068d36462678d908c3f187c63e457983de158c2bc4e1396da0afc5b5412d89aa184c2c982c0825704b409585189c23135428c860a9c1f0f3c1fa44138942126c1b6440f8826126c20745f9803217e2706c487091a06ba705c4db1c13148c6284e07879238166e884da9c0712ac2784e01878a0f926ffc2db08810b3614282cc988f013c62380908a17142c1204dfd878e0f9257dc5370a4e05b429a4af181662a02541ca83016e02e45784a8395f602d45904a7b950602cc53d4c09954a2ce405a8b10976b2ed460483f9183537ee5ec83f917e1354e6a985c89bf313d411fc23f0c5137de07180f495ef02dc05c8af695e702dc05c8af29beb0f3c2084df39a6a34326f8c43d087e102a6f7c4a1094a04fa6f6c1c51bd7080c1314de98246379e0f381709bcb030c08e4de388d20f5c2054de180fa03726efc1dd00d214e26eec0f100b9376e19d8dd9852e129a6ebc1c91bab04dc0e1458585a6337222cc58508b1374e2f185c29ba318346e7c5d707c9373619884cf094d372e1e483e4848b091463f4dc986720e6c18283709b8f0e9c6e38495092610c464884f09b8f0e9c6ab8db49b8b12541f54dc38bea11f26e0c2e91b7f168c2ee4d3b87ea00bc69d4dbd899e0d9a6ddc2d505f536e622783c9055e10c26dbc201042936d61d3838c9b6711341e684309b63016c0e84daf83d611da6d6cb95174210b45d54dab8b3a17da6d4c155042d369e18b84749b4b30ac27944998932368e2d9834688b7116c2f6853c9b430b2c1c64c6b897631aa6cfc2cb086d367619983a08a3f147c3124d9b8c2a30926ccc3a7071d17662ec86249b2f325404b4d95805a01826c9c491092a0d526c8c0a3066232326c7c13b027a129a6c6cc1f074a362e2df85cb077d326602381d70a790b4614282b719320b426c4c1e5021e14e26c3c1230285361625984f29b07071c6c0c1310381187e30f860a9aff0cac1c74d7d87da35ee61984d69af30ce46854d7787920faa6bacc21035535ce0178cc69ae311dc6b7c5210c250416654838e81b3010c64b407f820a01fc06c4d6d85ce00f4028c5290a5e0194028452b9ada14ac2984d6d80ca00640264d6b80de00f26b4c08901dd325e0198c969acf11cc0f74d65805e00526b1c3d91ac313342534d5f810602ba6aec25d04e1356e2198d5984d206cc1304d578b8a18a42e185e3089e10c424884f09aab080c13044df80b603ea26ec25509ba137c5f54d53985613c26a8c3c707cd353e1d58ca51a9b0efc6a5c5d10c51352612882109a8f05541074d45849e08426a1c3390739350622784f29a7f0dcc69b42af87ca16742f342a7854e003415742f585ea0c9269ec02d05ee34ee14482a89a730e9c1df4d3786660d3269ac5ad0bae0f9424a83469a670ebc1ca4d31865234be2d683469a5b058c10a4d2b83fa0852694c0e301f1349e2cb85ca9a4b028c691c4cf06e1) (ReplayFast.packedGroup 6 0x5458e8f29805e3a1a790c3a70b8218946828ed79dae320a78fc2030986129a775c88d1136223c44983a7180d39de13b826098ab315463e4d7b9af6372a324ce771e4516062c086491e861ec2324c64919230a241714c079e46324460345818a2216026d1cdcb1b4617726dac2951b69376e20e840a8b03144c2c04db59bb60ddc1b345818c92160416388dd1166236c75c88be8b03144c3248db50b020c14144830905c60c8c79487c3058e3baa6aac2691aa93bae3da87b71d760e9c75c85c511aa18a4603c455096613c22c0cdb50c92160479082e28b03301c775858100b605440e94ee782f63c7a6dacdb50c920b1c3e187b50f6e3ae43e04db59b6a19247a182c71dce23344438f3f116d3b9e77388bb10fa3cfc4564ee79dce3c561e48f149dcf12ac77388ae9e87301c2c08f409e7f0cac79f4db58c920b1c3b488cf11720cac79f88891b6a3d060f88db09e7f0d1c2d885db0b42178c6bb82ef167e050402581b303a53cf60e182609e7707d41334f0981d23c241324f39875613c279bc2b509b2184c2f083fa986b0f1c2568c349e6b12b442b4d0787ea0a8c6834f33889610c46488ec89e6316cc628464985a61922797c2031e5b133411e4f2b860a0d9a787cdd51cad36fe1778dbf07d519263248f0f1cbe1cea6ecc2951bb13ca620b8f19081e3c960c0848e9e470f3422a84309cc7398c6944f1f899a395a787c6491cc634a439d4f0d8056017a324c5130c923c7a72ec1f1039d192628886491cba3ac60f88f0a9cbb3c3c3ae8f0f0ec63c3c3b386491e1a3c3c72e83991d613c561f28c3318f93ac618282c71e461d7c3b487551d621d44612860d0bae165c6bb82ef0282012c0e94eb1840609841348f251e2a1d6475885aa9e4f05040e74f25899a0d9c1b880a307093c8e3af8dd10ec13c8614b84211a753c7e78787569e3b337c0ea4f1b879e105c1fa81651e013c661e7841707e93c5e1a080e50739192628885130c913c5662887588c930b1c78781b30eae1d9c3b1876909561922789c2031ac536ce6d988dc9e2312941314f0f81c60e7472e8341052a06e400a805501f13c362c08e5f180d3c2e0ac81ce9e1303a40db4c078b02301c1328267040638aa603c5130b020b4c18280e904160984288826904ee348c1848323060a0b1c3ae876303e2123c20e837b180d3c1e0f881d09e0b0a5404580149e07131c2534b1f963e0a840dc805b1dd30a247744b1f853e2c7a77dc4b1123d3a861d7838c963f1d8c58f82d303660b1c3ae875f167e1d6c2f58ea10eb13946611834c963f2c7c0dc82a118460c140d982c71ca20dcc780820b1a463bec26384a7078a1d8c3b384370bce183c2ce84d51b9612c442a4f0185120052728c2a10512394400a4eff83e2123a77dc305051200541058d231d8309dc1314e6b9a120efa58fc2d31cd6097476085150612143458f84a91df53bf61d28c8a9df71d6c3b2875d0ece322c1d287589d830b4c3b18e6b058e143c7604e6b83661444289829f058e1d8c3b387691cd61d7a77cc00901d13bce2f3859d1b953b6618d83c28b030b4c2c0805b1db23bcc77bc0ef01f13bd626985149de7003c0e24ef18b7e3432776cc8511ad3b662c082d31b69148e29184da9d5f044426f4e8783e207526dac1b91dd636d26f6c32b1d0d36d60d982c71bda3abc6da8ed91de23bb444888971b72226a778c4370792233c68b88ca9ddb016c1638ef09db322bc45a8db911713b2625b826b09e536d602d88c91166225419588dd11b20b1c45f8db50b82170c2ce85211d913abe0d982c70a1e3abc1848ec71de63b6444888991cd2213276ccef506563b6477688549deb016c77b88cc9de722bc45b8e6910a13abe28788b3112a236c19583091d8e3bb442c4ded837206cc16385130a223abc7798891111a226c44c83c9086e17ac2f185c50c4e223c1d38d051906399c06b82691bda2132779c05b058e3bcc1958ef51d5a22ec77bc3c9086e3bc62f585c51de13bd64678ed9879210dc76c85e69de7144c16388af116e39ac45c4eaf9d5e2252778c39301ae03e2777c49109a93a1e74383469dd7016c7754eed8a463092763c26f1d8d3bae14d82a31dd3005476fc0df01f13b662d783469d5f0b1c75745818b021d4a708c3cd095a3842763c4c90a193a9e2d985dc827b04f409883f48b030b4c0d982c71d4e3b1c76c85811dbd3b2e4468ecb11293b9e64e8eba9dcb128424d83669dc30f3c7704ee3810603a26d9c26b10b116063b18767058e1d943ad875d1b66131c26487590ea2307c2c08c249b670c140d982c7061214341378751184a18342f28db3086e1d841e284c51dc3106c2054ed99d8e3a9c0d982c71db23b7e3b187650ed2345c22785e30bca189c2fa8767095613cc13d84769d973b2c44d4ce79a2e12ac6734ed983663b6276ec5e70c1e136a76dc60d09b53b66163876306121d9c3af83c9086e179c30784d5184a12a43a8826f0a193b5e13480d704c53b5620c83cf1d893b4e2f28ed18bea11d2767c31b08e93b36259845109e13b2e44b8dc7111d3b0e76189ee9d933b240f581d502820fb2764c31b08f93b1e169850f1d4e0b1c3b18ec18eba3b043b44ec5897e102a761c45113cd3b063ad8dc70ec93afe227845514a527a6227845513d1274e1d383ab13a5376e14a801109820dc46ed8203014d))) (q (q (ReplayFast.packedGroup 6 0x322471945af813a03042d78eb91ea516be101809d1d961edc3da85af0b821f0c3de87af05963aea2d7c5af1c653b2e06088771136223444a888f05960e9c18a8ecb1dd63ddc74d4f7b80c203e27bbc0d7082e376a7afc32b18613ae60e18e898016004c1544e5b805206aa6edc0cf18960fd26b0c3cf1ac136661658eb89b1b0cac6cc4c6387aa0f4c7c54523876635e2270c0cf07ea0a6c6268f8a813b138404e82a30536318c6408d8d0a461f026c6c3271f0a3c0a640c0c10f61318e26384a11f6d13ee22a843281b3037c67f40cf89460f547a4409d813a033c7bb80d883b7015c07c40d9813a033c07182d307421294133849d06160c3c2508dd5082a0c9c631826907461f04744861f0c16235c45585b51901033e1698e60813b1384151829b01823e2c0ed813d013a1384060837b05460a6c7c5800f1cb612a426484c509f613f427c8c6304ae0af405780d7034a033c08887b71b1a0c4418980d9111a3bc44454d8d858e1ed47598d8d11152f861e6844d1e6d076e7c28f8b04c213f472d409d813a138206cc3c30b9617342d6860f068e135419588b6813b0a6c1518f5f0a2203041bd8f851f16003c72d84c509f613f427c82bd1bb602bc7bd80fb023a02c40f980d905fa2c3c59b8be1179e2fa45eb8bed174a01ec7c783f9013903665878b3717c62f1c5e78be917ae2b5c03d810d00d6076c1a980d89ef734f417c83109ebf09bc2648ddb1cad3d7609e8f8a9cb7003c1a18f749bb7375449ecf8504c1138628a82a305363e2c1ea84211bb50abe25584b1095a24f20a9c0a9046d030614e82a502a6030414e82a5055e0cc42608fb6855f0304287829f0182144c1928f69054a0a741dc8f5f1eba3e6c18d8c1106963e2c7ba84e117c90306152829d0182054e0fe821502a63e2a060cf69054a0a7415780c10662131c7db40c1853e3da415785111cb603047878fa71f6a236c44388b7115230747bd40c19cb61ebc7da831b0182236c45b8f7b115103060608f991f41396e456889f10fa22fc46188c1059612bc18b8e5b05d13da61998e5901c639b618383a0855f1454152829d053e3ee47d8833118e239b415787b69cdb3c642658c431f150abe3d78315055e236c47188b711aa0e9c7b442af9f7e0ef42e6860f1cda32141574fbf8f860e9c3da4fbd91ba0e9c4594fb1853a0a947c28fb09f77365407c4fb9854a0a741018fb10662133c7dbcf751f153ec614f87b71f62035c7be4fb19f361ebc18a8fb1113a22941658e9a9f6b229c44288b511b23ece16583151ee13ec63da8ef1995a0e947784faf85960c5474d4fad83fa3eae0ae82149f53135430a85d1077a0c643df4fa78f7e1eac25884d50c26185429085d10f5e3e9618c847d1f470a041e14fa189aa18343de85bf0f661ed460f82cb0f5d3e7e1e6844d08653e6625884af109d3a6e1de8e9b07213a2e74585cc9ebb3e6c7cc8f9f060a3d727cfc885116a23647cec2cb1ed93e6e7cb88b9074a22aa7ccc8a7110a22d446c88e111a60e947b44f9787560e9c44e4e1b862e386a7afc8ad113e21f445f88c511820b2c7af4f95914e32944704eed98fa3bb27c9cf8504c53e462578efc9f1f09a410e82611baa2e927c6c3311e053e2e7c280151f0f037c7a44f0f9eae037c0548c928183080c7c3826f0992324c13080c11e1d3e264138cad10313e1e6ca80fa9f0b082410580149f070f5409f4f81860a2c7a7bfc11d01e93df607c8f49001601827bdc2cb1ee13de625784b112253dde071850318c5324e101826f09923c8c1204c5d84063b1c13784c904c2317425340918122324c08c4f7584120f542534f738596371a7b8c3a51de2307a11fc4b5047e13c27b7c3cd08aa356c6c24f6d862a302a7b5c4cd02f60f3c20d840c9ed30b2c6034f6796a617da6b8cd7118f93d961348f4e9ec71044186840c9ec3113c63e86130a423b3a7afc32f075e355c1c64f5d86123b52750c32f1d413d3e261820304c2098c6ea80df1e9d3d6e1bb8c3f883e30fa7acc0d71eaf080c13782629eab06cc7a9c20304de0982731ce5f05a6398a7a8c3550b7217027a0c4ab096225022c0c5811ea2324258fc0a706e116060be85810f7a2c7c3b1817d1e821ef251bcdd1146d3d462c08e590ec605f6289817c9e9f090472b824d01513d361358ca49247248c1358a449e970e9c7334f07899a0f6c2534ee9875e0e9c506464989960e0a157c4ab117a22c437483a7022a39aa0bec649192214443248ee9001e05f40dc8f411e1105f677483090412002c2c08305058e0abc3e18f0702fa1eea791cdd504c10abe14f87b882fb05f41e481b3055e2cfa783c3c9055e3c8a774c5811dd22c7c7834ee98b021cec15082f71dd13d260e182669e8f0c541de4f45840637320bec3db1e8a098424e827702fa10527a2c00f0412390c13084cd04ed3c1e17b8f069e87128c13046498b02396432487669e370f546edc14d07e919266ed85811cb21cec2c08e591e2e0b1c78d85110ec219243b44f1b9e32054478d4f3f8996129a6edcddb0b02396439d4ddb85a6376a799c3c91b9d39a62668e429bb7160472c87670b02396428887691e7e0c1428882c70ebe0f2432487510ec239a413b8261093e128c7998dda9cd30b1c0d98e689e7f160472c85110ed2080c2c083331e2e396416386490ec2133478984a707b6) (ReplayFast.packedGroup 6 0x3e2440c85c1097602541d285b906ad30060fe8d451e1e27cc067880b0f92309430a85d118221ffa422c5e70c1e30944054825980235da24cc4bb0931206e6d285f2902f080c7918e568d9312d419783af020a13d2067c0cf0d921eda40ac00f1f0d203e1d789a2901b015c07d41db81c60b5c0ed45cd9d7e3e8453045958b2a17722cec59d0b991b5e6a684f48da731d46a746d1994a09f41df44f7822a0efa129c1410429033e04e80cf0d921ee2067c0cf04a6144c3df42538a1e37cc28984f7019e211441283a704a631ec36988151011033e06787bd0dae033c27b844f1bb631ec3d840cf8dae13dc6f9825318f6203c1d380cf101a1b4440ac11509c30efc2e585bf09c1203627b86d718f637cc40783a7101a033e0fe80cf100d203e3ff880d104513862708f7e819f113c0678ece901b113c6ed46d78a1e1b5c12987c28daf143c27b8c7b101a34d436b81150b963b62365c25509d51b260fe8d4889ef320406b85131be613dc12986c90f7e094c65d87b5101e1eca364ceeb09ef320406b85131be6206c65d84f7102e20943698d2f195913de65d86cb101e1b2440a8115089e13dc31485d1063630f227bce6709ee3d943e5480f896a32b42e286291cce32942788269089e3d3c3e946cb99761b2c4078823022a12d42278d53077d362e1d383ab13fd20a606f81fd1c85091e12382109037320406b850f1be6206c41486d7195a0e94697c1151b1532066408f7f04a634ba640c50f1be63dfc6408f7c99770e9c65d4c8184a6144c7cd8c811e9e09a43de8dcb0baa30ac7ca844f09ed32061298f9b0a261ef41e487b50f561efc3d984b71cce113c19786230bca15c46408eb89efb3dfc775c2531dd53d7e1bc834c9ebb07f43dc4715874e0eac38a4eeb8a1e1f0a73ece7d1d730f242194e9b9d7a113446b4df39be63a6a759c3b11af13a6e0718e63094a3df20edc1db1f0937ce071809d1be61294199833f1e92002c1564e6381c639b46854df381c60b4c1d04ded863637ca6edc31b1a6a3b426cec32b1b45356e6e984309a5f02743dc4d2781c63672686cd2705d1338e1948da2990704543664c6781c63dfa631c6cd012a2042608c6c70ffa04541d283be980316f42ea4be1862e0ba224cc32909312d4e07189ca818312bc5f0409d8182038c5a9809d1ab62d4c04e80c10a1e038c7318fb11d8212947364b53818227ce07181fd139527ae18c8d0093bb045476c49d3895e338a4e5cc4b042903060608fad0a1e027241acfbd07791fbe19d8f028b5f090c108458b8676129a270c0d71b19030627080c10a2a16bc21081fd1bb6037c7e08c6307ea0a6c61c40d9874e12ac5a985c10c4a363464180d704d2392a060c0c101b2200406c8835103a03642708ded10650b2606b8f5e81b3030427085af03fa0364164880d0ffe201c2c582cb0fdd162e1d38dc7180e162c63e860f1e41162e4f5841713e50b2627082c910460cac2c589cb18023bac1c58c768b170e9c3d7860d18fa31dc4e442c989c216bc4e9882903fa1fcc18a8d0f104e31f430686130c1618542cb85ad0bca164c61585d105d20bc41a383491ede0b1416083c305920cb400f80b9056e023c2a0858a93a713844e98f770ff5274e1d38c770f5e183463e87f88f5f0cac69740d9818213842d781fd1d72035c06c880d0ffe201c3f783a71f5d036606084e10b5e07f475c80d701b2208c19583470b5616f46c689dc81b31ebc41487af0fe613842d780c10f5e07f47e08eb91a3e0c5468789d301b12d062f28c2b1edd03662d781fd1f82203c410882701b211542538c2f099e09ac3e647af818213842d781fd1d72035c3d7832b18ce36324eecc011395274e40783cf0996129c19d82a88f5f30043fd44e188461ebc151829b13a61edc3d782a30536274c06087b10f5e0a8c14d89d30f6a0cac1a385ab0b7a1f0c6c680d709c1274e7ae81fd04ce037c61c8d068f5f274c3fa89d30fe6274c3d789d30182094c4ee83b906fa1fec1d38c1693a703041728d0d03fa3ae406b89d31002207475982cb105d274e17280c11a1a27740fe8eb901ae2d047e1831513a63bc416589d893bb07f47e080c11d72304415449d39d363bc44e989dc9f8703041728d0d03fa3ae406b8c011681304619d8fc2980331dc1d38eb30596210a5a0c2e5018234340fe8fc11d72037c12983150a26347c1928fc307720df4054880f168230441548353050e30027e1c4c101b2129a7e0c1670429343e6878c509a1b1edc3da8d0d0f6131de18a8c771c653efe1d58ecc9f7b17442fe4fb9805a03e27dbc44f1d913ed612584ea9f63038c06082031d713ea606580f49f43113452b4d5b8846138615184e0819f17d42f985e5185613c427b84911ab502763e080c10b5e038c04e80cf0f6e3e847248f571f323ec41d18fa90f5d3ec6071839d094a3ae27d0c0c10b5e027406785149d733ae41334e6381c6398c1cf40cf81c6033c7d04fa7874635e27d0c4211a76347c1d04f8f81ae31d279dc1790821366e1248c86990306cc79d45af813a03042d78f8f1902221c44c88b71eee236a640c09d018216bc7c78c810f6a1ebc1958eeb1c660b2c2d98d9b10b1343619583151dd638cc16585ad1f7a34327c7c8531186223c64488ac9eef0cac7bb4eeb862a3baa7bbc31505963bae1a382e91d9716842d84c898962)) (q (ReplayFast.packedGroup 6 0x20c0664b53899e0cf410384a6967f133c6434a5580b60bea51bcaa30a562b5a391c3851a4a0dea38fc26b11cd1c5e5e78bc704fe2dba38ac7150e3e0ebc38b471d8e460e9438e49f384d623ca4e7c315139d21062618840923b31a407c409d89560272421c34d019603ea420c207047120ce1848446905f0e9c63b482986820e72413c3151109209613582208a0f141c2534823837a20761e88819888e0c242214817889e316a364c6c91a8120561358c2e900f029c1b6480381c60e8228ec4730a3920064128c308fab05dc11e47cf850e0af23e6c1af004e06a2393c2cb13551b4e04a8b368d93356475c4253889e3a0413d8d70820b113474840d98bae3b4204ec4b5096e2472049c4b5075e0cbc08284f080ff01fc3e6807f013a3d7403f809d0f72084412180d9042a3da440a809304a601fc04e87d70be212a426c860b103e30ac3e88f4b10790366049825300fe027436487b9103e200c06c883c8d93027403f8b530f71033e13586c88127024c04e807f1eb9024e03f809d0f72205404980cf0422200410a425380fe094a2e3c3071f0101fe03f85c7040607f464e45c780fe07f465d45b98996390a2d7c3d91c8106d61ed8f3a80ff01fc0da882e8aaf0ebc0eb41b5836a01fc3db83c9042a0e3e0a0880a836b01fc06788c300fe033c0da8d450e4d06d60da82151896038c067807f145e0e3c5318a5b0aae28341978ee904220d5c121892e86af12d404a8e67194e0d5a2abc21502820f24198802f07d6175461585c71ede29542658828871f033c0da82150422205440041f98656075e306860b0b7e30ac76b838e810331c4375407f83ae1ef436985af03ae01fc0408c710d8204540fc87d50f8612ac1d38e6a83f331c436081150f56309430a85d1077e0f0c1d387c306363002040c6d30b5e075c3e784ab074e1ec430f826904c6035c403407f8da616bc0eb8819190208641e483871f361f0c25587b3102e0cbc3648ca501ae188c3128f490ae216e4090808106ae07e42ab807e90331b4c2d781d71a99205e134826301ae274a405c84507cd1f5663888168da71b4c0eb8eb30f691b4e3ea81d70f6a075c071826304d21b4c3d947f981c6148c76047d58f9e075c7b487b48b5f32ec0ebc1d7036a1f3c3ea85ae83af1fe410a8c4b01ae05040eb84ab10160e9c26c860d0bae16fc1f58495071d202e6a287f903ae12ac10a8c4b01c6050440a80cf09b218342eb814b02b6005419a834d0be235dc1c184cb146d075e10882150ff2205406781d71002210a3ffc4af096224423fcc80b019e085462580d7028220543ff83a70296056c00a82990ff221046bb82cb0baa16f41c84801849e200240bcc931e1e0cc468e835f18b9202e10a8211102a033c12788471003056c0a587d718460d342f884c707051ffe06782151896038c41347d78296056c00a47d596a6036478a88228f930eb42bb45af96a606d43e785af0ffe0e9c3e48c2d1ccd1f3e0da80930f861f3c42181d70fa91f3e4218c750fad06d606781b50f8113862678d9a836b033c419880b019e024c0da8245108e1b5408a87cf104e0e9c270433b8676358a3eac24318891f3e1228c66836b07f44058093019e27cc42388270faa09ac0da8221874e36346548c788127024c11087cd813a20aa110c7cd0126027440187b9013a1f3c0fe87d1184a18342df89f3103e088440884c70422085462580d71afe205c1d18800902f31246764801849e07f440a8ca30296056c7c5833b05260dc23e7c26f0992205a3e6c09304a70274067883a844307f465681b581ae272a049c0930f6e200411080930f9a148c263882f103a0cac12987cf04de06d2129c2210126094c417480181262002110c81901271f342918093167e088469784c70f6a1ef41958d490f5606d67ab8f5301ae06cc0da8eda9a930f242588c250c1a15c40fa826304c2035c0d981b49a5f09bc64ec7bd0f5631d66128c3d9e661832600c5110f7d08863e6822101252cfe1108b3f19da31246954b3f84de2cfc31b87d2967f34ac0ebc14103ad21162ed8e18900f32746bf463789620ea675184d4871312c461e4221819e21042918d9d104d087e0ad821481271ec440587cd098e033c63a809283af300426d409383fa148c26380931c9633b406b81b3100e1ffc3e48d450d8e0454612860d0c2a17940da85d1167e0e241df41b58b7e17941c78eb902530e8c225850c812707f429182690ffe201c31b87c9079212c46a286c7022a3094422860b0c2a185c2bf85d10b0e0f0c1df828300ee075c24b8221043e024c1c48437025206d20ebc4b1079218dc08a8c25108a183430a86170ae217442c381f707860efc14183a900ee06d475c84730a2220220dac1d7036915de03b847303ba15da129c4b1186607f4129480b819e202a63ac26f102f090c40b47cd8f9a1edc3e68c751a5e32046a487b51a9b1eac3d98c25074a183430a85bf0ba232b47c783be9a93038c7ab87ab0f6638246124d2f8f9a32ee06787c0990309bc2648f0f0492205a63ac7cd0f6130ce26a8c01986635da3e6c1fd1a8a07f43e68c011e1e3de44178c3d89aa1834608c5d704a635da600c7cd1033033c41947cd83fa351460089f3019e3c3c7bf80d703fa20643ea87cd13a61f2a40cc8190962136430682150bae16b40a08dc5068d206641386d50656) (ReplayFast.packedGroup 6 0x4c7448d07055941fe0168cc6994332846e5402b805603e283ec177167d41ee0b18c2ca0f30a4c15e472994c60de43945077879237066e083e4a0eb0d0419f8c38a0e71e8c08f8b6e93670c6c18a89b2a03f407c44f507198ba298a6b7c3171add343618a8d0d18d141be00981c0a0db093c10b506b837a074a834c31908e90a5e14b82e29be32d2c74083051be1419e22f8fc08177136c05d85510c2941961ec82b90815418e0aa8cca82c305846954b0d966a2c3405a8aa094530e9451149fb93f60eac5145061945a362c5214eb384063aca82fc49d094a08ea82ecfed0706130c11d505b87ae0f442134d578596355c1c84dab878e36aa7fecd151ffa11022abc32f0aad41662278da6a0af0b842204e8780b63a1a82ac1bd088d414e00a83df037e414616d8446a09f0a6400a4c958946126c11c4c8782b23a0a29ac10f0a691bce379826b0e0514de0168f0086c720cc2374097812e325429b40c7818e02a4053835d06c6321a826c43d038905be10e816ea0971414253504984c60712823cd8f038933b60428cec9acb17c46b24005800a05ba6b3c0771acd41160f890209c8309ac47648ef84d623ba3f6ce410fd9410e71e81b093e727cc4cd4937984a24da1c6c32f0719410648f83a512493f5e22f8fd6a07f129c12c8446a07b050471d48eb84d623aa81dc08901cd40e60058013055940de1988f3ea06b05ec0d74cf783f633da819c319078531fe1218c7e9ab7057478c438d8596356c1c65031893e128c20540cd81f2046c0664fb589863ed2727c49f1c9d40be266817b0822128c11c5011898a0f5c808502d80260044106502b997a0752814c4af1af536e617d82c71b71409e7c981b912793e4e00a80e51f2540960de902380be074a810c155039d407e18d88a6813301ec0868098a03b048c0b9500185f22c7238ec24920011c5638a871d0e51406e2668240a0330f5c221501787ae119c221501583d63b4a809c1b904cd4046233840a8c43002c3104cbb99760052807c2db1cc140362628467081939a66408e68a017004c005893ca0130cc4803c4cf01460db2701c3a71c05401625783a518ad024603d80ff01210096012806098cb31441948c649b430cbc6d05003849a400605180d29d030f5c74041438ad6158c0a14ccb8486332a5a5c45f19c114fe02380451695040608080750a7d3d9e2108cf286b3125c1ac45679ece11f2299c5670a653ffe1c380e89ffb0a341554ffb9b1e07027fcc087015d3fd60048ff4956b011c0228ab49fef0fc47f34ff580220aaa7f9c013002208342f84ff18dca1b841d586f09fdf0f3c20c83f49fdb020c05446b3822a1aca3d1c7a3022a1afa741c3cf1d053fae65e81a69fd30b6c1d04fe7805e05a2654c25102ba32a27f2c4a307e93f8e2508fe19cda0e722ecc5d909e93f7e252849f06d53f7618b8dab88ea36ac1f2424783f6091a7edc17b1fb313347ebc3d708193f562f086269fa70b841cd4fd19cf63e1e6508d509da70f242ed85e31f0e0f9a218ced308613f3e0178f009f9b0ecc66d4ecb8bbe3b2c6284fcb9f26020c00a4fc987f22f6a06ec07d01fa03727e3c3d108853f162d685909f872e9410e8bce9f830f5c67a451f896a147c6524f1181c63c42284c49f093a038c2848d0a9f7b092411b416d82da0ff27d8c2c708813ebe1c1834c9f5b32ac64241f9874e07e27d0c1411aa13e565cf8353174d3e3e05a80b3151d3e2e251849b04793e2654983f9153914660fa85189f0f3ae40a081b3039d3e0667a81bd1e853df624281d49c2702cc7094e2380ca388a57dc03515f5116e024845a8a7700cc29d4e1381fe384a7b2c2d307353d765878aa3016a2cda75fc4211d7e3b3e0ae8ca29d7f3b3c75f805b02b23a1a646c0a519193d3e052823c9e9708ec0c182409e93027c11e4ebf9d7e1eb265dcc8119753afe03f8ecf08423c6c14d82a3002a037c07c82f71d7d3b3e2108f1b1d9e05640f88eb107ea0754251849b07a60f440168ccf1a9e04f279dc4cd02f63d8a799c3f507a60aa2791c18904813c3e251849b04753bae0bb813e8aa7154c2944ee9823a03ea767cecf0f593b5e26684109d9f108403f83d107ea057c0a68ecf1da30a746a7cf851a9d3b3e03f83d1084234ec75fc4631a29324e1528c929a9f308c6a780149d6b0f540a883f49d67081c0774c5d9dd231745174ea3864636ea748c01501be3e4a2c5c4cf0b152bc64478e331159059e0b38d4c94f32a0c5448af114f13a0622f84429c9730dc6de4e4184d61f1270cc301073d36f6182840e905303844144d098e4636f257ec083014d1c9e500872714392bd62de8d0494fb12ac68440b7964a2bf453e80b715e9384e03d8098964b384c54280b91649384e05980b5151937ce054823c9b8b08e406382409b4b384c5444d9b85fe0c342474d7197d213bc5f64d5386820384736839d01c200526a7ce5101be023407a80c31efd353664e82109a9313346a0cc81094d34be1438c9c9a4b08f4676c087094d32ee2678eb499530fd4251820e994f07042234ca387ea128c10a4c9d83fe080400a4c93853a30b2640c205190118160168604990f089c25340a181420332640c20700292f665ec8be5057e2a9263bc11518d104f609e81c498d30c541e14c5d87562802616cdb7042a07fc00a4991932e11544c84c0181e2)))) (q (q (ReplayFast.packedGroup 6 0x28fc8148a351e32105c792840c82eb0dd4182830b19f60af41868379093e0ac448881750a1a1e5c13c87ff135e41844fc8795136e0c5451847959836306475f879498370eac18a89a093f31ffc09649af84e204b23ffc4af0956280a3cbc4a3088109e662e8a4484e30c6c18b89ae82eb0c3418284a308820dd4182830d057a0c2c4888cfb06f2033412d82a502e9096e7c28c8104f105d60ba8c191836280c5008f1513f10336182830b19f60ac42888223054a0332111cf85190209c2066c37906ea0aac014802d04b63acc111822d0199096e13881fd04b603e4456879713661ffc096491199f60de41ba849f053e33841508f8519022444138850c922305d460c8c1b1406244450089f9096e35ea60dc3ab146a40a45224c19944e41c44fb90291455027e04f8e6882df07940b74ab5896a3ce253ec377200521be007886e94e309547ad4a6b8996419246ec24f1b51236e1eb900c826b04d47fb48d9817e0472468c375201123260218ab4917f108c65448b3840e3492452c28f1b6922562578f3690df00246a946eb840a3c1a0bec42902f9155618684408527410c0d742359bc2155470e422f8022029c1178235052500162a4856d000a335229ec033021614f222cc1231bce15b42bd81e708b2359c5e346b9805a0a2417b82aa88b30afc55181a317d5114e01482f90c0a056415582a705160d321a4c49d1c990c7e24d84a320f10ae608a86b882033bbc1f2408181022364288810111b622fc46e82b908b2237418f88bf077e040453e88da863f0d2444a831f1192040462c88da8693020446c85110202236c45f81150dd631c445288dd065b0eac13e861e863f1d8c0408ebf11b1020618f8349065a04442298080869322fc089832d86920cb2325c2811d290c7e45f831f022e0d241e1445383da1ef408088db0ec611c426f8ea68693040462988da8103192c326853d0bda0202196ced9117d020619688d10202236c45f8081112a0d2453888c8869334d46ed860d18fa1172196c8bf0692044c22981170659114e08088db190a184c29084528693040446d88bf10de3212196c64b0c9a14e42a1810111b622fc0408895190a18342d68349068e0cb430a85d10c26164c18d82c50786006c08a808e88a707b4229847686cb112c7b5408186ca2294040810111b622fc08a888389b621be30a85d11db10d9608088db117e12bc26a86130c2a14842e883651f4a220a2fec28108f90d9608088db095e1d8c08088db09aa18542e888bf06ca0f0c75787bc86cb0c6c45f41018a1e0404468851311b222fc18d88dd06ca12cc2288c5b08ea17f41d588a488f70f1c53541018202144c46c41018a1e21bc3b188bf11ba306444a831b08f622cc0718fe31a1e22946bc83390746040478f8f3088f71ef445f83a71bda11ec4644c19917e0c6c46e8c19117e0d941de85cf0b921484615847d04f6329461f8373114930664378763117e0e8c1d38e59116511ee28788dd0a26236445f831b190e234423784510966306423d88a5075604042118c1a9833139c2728c1888f7144c46c850f11ba11442fe847b03d6108c0ac8c1903620ddc65845fd91ba22fc2f985fd185617446c283c31b6604547d686ea9e970eac6fc436584960d9205dc09501753cc625b8858995732ac6144e87874e37e262ccd351db5300e2c985ce86cb237445f8365074611661d583a718b222921b2c8dd10b2399c31286290c1e17441b286eb04aa309446d42b987462374255810185720d3c1dc810111b23a1c61486151e6222543b1833308b1040615c88bf0202300c64588da980722fc18d86eb18060c0408e811516fe13a45b64c0391ba22fc18d830f06160c0460188d1083e304a080c10111b20ae41a783b9117e322c46d8f4b0c523cc444a83331ebd3d2e46c88dd117e3efc652886f11a209a46d9824d1dcd0406289876311b623742388ebf0202232222cce6310dd040645f864b0c9a374408042b98572144c46d87bd0572116445f88dd03e23d2a7d6c2691a36080c4374f4b98fa38c430a844b0ba233f42474e878a26236a22cc2b9114a107422c842511b5116646888bf11ba321430f861504d217447a388831f5a36cc08a8763099e21bc375820300fe028c7a58e86820331f430a85d10c3e38c40f48c55077e116408042b9914a425c46482b911b6236464588be8573130415c83772133108c36542b991b2237415c88d11d9a18a42e886eb06cb13dc45f42b989820f3c84c82b906ca3fbc253802f1f0a21ba84cc3cf08320c3c762509791b2425c46888a5117e0c6c64588db21320dcc1de88951a6a172a84cc41f117e23747da8db31bf1425e46e8ecd1b9f0f1c6e7862294d729ac6284ff99ff20d32753c8831ade236262cc8b310de35e43b1447989e6316423c46198c3214c253ac4510966206a538cc870f7929ae75383e487f70f1c1fd4a6994d229ac22a8a7094d3113c2288a6894df29bc53a844d14e517e6021803100ca17e20a1c1230042050a71bc1031c6d425616d8447088a128427f839aa1270b7c66e509188ce3382847c4211ce9036622780d91b95206e40d8474942726ac14f8dcb14253cfe1e78f3e9fab114473d8fd507f942360df813e9d0b3a142ea508b828230d2844c3b30672344a05ec033006202f2843ccbf088d42161af8feca1070d7c0565081801e) (q (ReplayFast.packedGroup 6 0x144c3b0876712021d9439d8753037a11147e38cf50ebe128c13089110ea23d4c845891f837a0b5416f902500123c22488c2191c5524063b0873b0ea606f447b84a307a234643af89010ece24442258445186a050416a82df1df24092488c7670e761d4c2568c99186a07ac81e490191ee1d844888451120124463a9873b037a128c130826907a21d7c3b0891108ee07ac71d81411fa22402488c2690be630ac6c289018a1e1da247bc7530e76154e82a830919e9037606e855300791ffe1ef81bb08851e760de81d08a97173452c416f821608742a5816e8f2f24a415a89128f2b326c3c04791918a0ebc44f4729990a33947cf442b88563102393c42717d519965f98fc91751105618284148c0709cc7c28ec0807b006c03680b9007911665f68b8f17c62f5c22c8ba48b9f29a453745bb808e010c56245b7837a3f1a2cfc4a5066a0cdc3eb821480bb017417d459598a23f14160457d83760f7c7754571837604fa224c4b3074e13d2217c0a304923482216c0a5011910ae185841286d700bc30143558292055c00a42c384d6212215cc08d0b5d0ac657f8f8f164d088e5e68bc308e62f520bac3d10277108c73a413986720ecc72484c719b20daa099c2b90f3904b624f836c821337241af8cd91a85041e720898c8203127c252904681db022407640cd86ea0c1418580cd03fe081410484a3061a04ec22481390202002c0968133020e23141ba8305061633ec06681ff040a0824251830d0276112409c8101001604b4099810712ca3de41588c7d0c1616d4456832f075e0d52083c4a3093e0af47b18305061633ec17f82b1020e0a7c78c810919f622ac4b1896b074e3e744a44109895e042426a89b30c16185461585b50ba205d445c83ab194a0d6c10e8bae82eb249447b83ab1e8d041e182830b19f60af41588107095e042426a860b12ea05d449283ab1d1e1074490417598563d344bc410781b6041c040412d893e088c28641079af62282080c375057a0334251849f02723d8c005841b05560dd4182830d057a0c2c06681ff0276081410484a3093e04e47b18cfb08920404158837902ea0b94161808109460c34182844906160bfc0fa82b1025a041c25d825b0a22250a096ca210a2204b2161c31b058216442c985d70b9e0ef41d28a13143905d61bc8cfb12ed04061bc8375145e296c506892f065e12ec080841b149904060fa83c90afa176c1f240cd860a0c3425184410199036e25884ab123d033606d80cd06ea0de40588100825b33ec506812d05423e144b7410186160c340fa82b102020a7c1508f85190232740e28175010222a412d81071301096e04e84bb128905d60ba8f4109b2182c61585b504b60cbc1aa83a5075e297212dca09143e0e9c38f84f482eb05d412d82c31af6027477d42c3942a0e9c720861e84b728147bc8d7a82eb12bc19781071852183430585710b6a0f246c983af149d041e19783a506aa16dc2df8571183e10ac2178bc082030c141858cfb05fe0ac4083810102ea042467d825b135a0c541658c0b05d241dc2cf8a150c1e0a946128c812081096e25583a7046b187c13e8e6a82eb0ac40848a1f134e0e9c18a8c54820304b419783a5020227245398f47096a3a2a096c727144a26ac62e8f6c82030e940808fb313a1040619784b502020d542dd86291cce24041018956820f0c141858cfb0562041c52d8a0d20e21ca44df84b50201041e158810714ba28241d784ab065e1992083c107113e07f44b24107856212bc197810713820ebc3324107895e0ac408083af118a40a464e82a5149d04061978f511b41036e0668375060a0c2c67d82bd061a0de424f82b10a22143411182a119c20a9401680db0202296c4df8a4d14be0b2c1e48c1d1b81040608381011496281418b84af025904060808317141640a452c4107934626e481489ba81b7036c0838109895e0cbc1d28664820f041c4d489a7134a0c6c6e585950581041e18a81011422283c16582c10bbe165c2c84101858216442c985d70c26040206dc0db0e4e26ac686811101f61e4206dc3a5020e3d1c18a80da820f273418d83bd01b7300c16040cd86160c3424f80db0a1a088c15080cc81b705d41ba8305061633ec15e830d05fe0de43ca80db13ee28bc6708cfb145604240838e8f1459041e5158417020e38c2084d029144d041e251849f081a123c607842d177e07140e18dd71e523e1206dc37506f20c1417f830d057a0c2c67d81750f2a1e5c5a589111c620dd4182830b19f60de417f830d02ea0af43ca8797169624443ff82b1020e0a847c2801504b607146b48079010a042430f84d503d2184c2c982c105860c7406d8b4916ae10b44ba40db8062011406d410786ea33ec5a58345016226bc0e289b11ad226d44d08c81005a26dc11a81070c3d268667d8375134126c658c8b0513622c5a4dbcae515d626c456549b596922d5c5ac89b1885a0c544d849af8406268663e860b0c2a30ac2e88f4713423d3447b491199f628f450084b5135e244415089b5062a37e4605842d177a07141018922935f305418a89b5054224467c289768f2f0c141858cfb061a0bfc3cb8911147a290418d844f18292446182830b19f60ac43ff8911053e26bc51d89ff205228ca4d7c31b0259244667d89b318a91e565018a45146212bc3ca8c8b14851e56251849f1696) (ReplayFast.packedGroup 6 0x136c61e86e7195622ea4bfc24501010f2e1e583e492a7381c3b147998d6a04543cc494f9ce61d721c7c245071e1cea37ec26b119d0e3e1228c870ec6136c30685d71b961d7a122c38f0dfa253c3f38d0d048a41b43f187c5028212c4619494f98de0e3a37ec8dd071d124e6bd84931b450e3e63f86fd071e01fc3e284b10dfa0e3c03f87e71af633b43f1474582ba324a1c7c6fd04521d2c4a7838f09a60e1408f86ab0e8a1cf408a84b1170235ec20d8746871f1cfc0fe9037078a0f3c3a3838f1a55253e7458cca8dfb26ac0aa8c8709b618542e8894f12f61bf408a83c3190e3a5418d8988929f26ac26d860d0bae3c1c4d58c871a0639ac26d860d0c2a175c2e888e791ce372c4bd86fd18ee253a473c97f0dfe31dc4a9438998b21de2114c8e71822239c0fe822900fe1d2c67683890e8d239e643906313563bac47384d50c1a16b4788895b18a2259a788c8e709aa18342eb8f079b963bea28cc3c90a313bee69a895c9dd7134c775838314b93bae4738eea98231f9c63f88e709aa18342d68c110fc6057464987db18a21f72608c8e71af51466194851918210e261c4873c9df3037c3eb4ced883633b2114c1fd099a05ec12182291cad239e25784b111cd3bbe6bd8493095e12c46d189049dd71de46bd877c9d2b107474a4ed9838a074a757c1c514391866172805b15da008430c80529d530554753c299054230b274ac1f120562442747c2991b6925864b0826b11c9087e10f8cc69d1707ec266824302f608f4052833b0fad28b6516906c9cdf056c10b4e6b853231aa734c1fd198e056c6954c6b854232724e5c1fd1686357c4e54359812a0d646354dc993b20254387417982f237226fbcdf71a52044402a83bf074627e272fc4b11122322462b8fa7115d396e46086ed114e04541df8a310746396445a4e4d8dce134c12b88a11c9302b43694cab90d604544508cab14620e8c72c88ae963f0c3c58f4e419a5625ea70ec07f0fc5386e26288f69bcf02047db88d69bc7115440a4de18d4a33a43504dd79cde02026e4c1b9027d35d666f8d749b83233c75488c69a630e2c06e499380aa3ca2488c911035523be4778992940f12c479a44ad895a34c24fdc9fb074e281a6dac21702b635326d9c33910522c7a6c9d06d042a35e62528201100d359e03f87ac9aa707fc10a4d519cea128c6964d43a08a05540f88c2103aa06ac0d4824f197934c625784b1122d34960f88159163a0752690c29d12aa0d3419b8c389a1b05748364d07997a06aa67bc07f0fd133b60ae8e0e99cb38cc45a4ce19a56262266dc1d5197a095c0d84cd988ca103e15d840e956f0fc455b4cd588d63f1a654c3cf1ec532961d98dc899370cf46204c9988c20e6a646c2031edd316e0af814d0029315675f873a98a7090c67b4c41899e323260dc3070b0130665518b0f01722dba60ac29b1a0d2d4e62f8b52981f07c471d4c0b83e206f46d84c0386620dc2114c22904792f3619984a6978734c43114bc18372073a114c1fb045208425dfc34d177b0a846114baf89420d3251ec203147a098a5b3d07f05f52d661b08e4e96af00bc72d4b49840e3d22593c8b31be52c6602a82aa8167182c61580e31cce0e8c68584a51d8102460598090962f038c0fe8ec086d3350c19c8cdb070a2bf41b44b058316073a28fc0950a3d2bae2cf834c94bb297402d8a7294d7112c5354acf88d2378c1828ce0882b10546704acb866216e2562c2a1002904261d98108956f0d2c253450d898a119c2864a739a6e0d3419b8ef694bb34dc1a68337066a03bc52e4a6f80b603e406f81611a56053c827496381c6258a534cff3055529767dc82aa94b70b6c8484a59850e393a526c0410359292e65881ac948b3fb47bf4a4395fa3dfa520c141141928fe0718f568fdf0f743f74a3d9fda08ea51ac1fd049e351a519ccbf19e928c61d28caa945f140467a4139881e0bfc2474109898e042409c4a2d828235da515c1b303d636c250fc2c71695287602d81d2942b148480a847694070a641508a028c13128c1018609088528267f48d1305b609745044a13837a3d0c82a4a119e22200a506c24f188928261878444940b11847e9801494070aac7f480e520a5280665f84a693ff119c7e049f99cbe342c0dc8460812f01bc04b49f784ba03aa4e4c1bd060611124dfc00f037203ba4dbce1b09a926d667680a8820b0f3408249b182c60752096c4a5025926be5448aa507762a824d6c3ab17d125564aa82149357055469549a3895a113464c49a180b607524c6cfc3166d25e66ff84a11a2525d62528461037e099a4b2c1bd1a32099425182030bde33d24b1c3b51c89255e1d58e6a92ab12941a649459ff6111a492c3150636255248fc37709824262217c207085d04be1ea812f07e9244673881ce8f233e6c3c888ac80d301a456a8077159d01a6034806b1789104e03b84129203010c0248ab6882701d45b3436d899e0db420984a50b15036e25780da8b17162c65d48f7894e11861a0833f00290ae625082b8887310e447b83d712021d94230891088731d4c39d855308721cec3a981bd094639da21cc73b0ea606f421c855307ae24043b28463123e111221cc7530e76154c0a087530e7606f4101826104d21da41e883d70ebe1d842598439088a112c7c384f29243175c6a8443987ae24043b284391223))) (q (q (ReplayFast.packedGroup 6 0x14c0608229022612b470484d48227134c1c084ad09aa182c2da857f0c2617844f1870f13b2279c6e482b50efa0fec1ac835b084e13bc28889f081830204029c0530226051c0ae8711028e044c11484ad09aa18342f285ad00a602ec0f780c118a2246c48b89a314563e7a0f7c4211a85051e0898229095a135430985e10c1a175c02980bb03de051c10dcdcb0fa107be2568d7b1261051e2d685d703e2051c6e58c511229051e48389091da61154288890e8227014c05d84d30702095c5f58113083610840a387cb10b6136c30985e1020a215a0a3c4d307022fac20d84ad08420f8c26d86130bc205640a3891b1ce6245a0a3c4d307022e3c5f586b3034606345518ba5003a048c0a285610ad205cc70b83cd08ae2252060c90512120304486411389b618342eb888100a7044c0298229028e05740f78c250c26178410d8d2b0fb9086e69587e9020a1f920f7c1ef0226014c1148147184a18342d685e502ba328c10b81a1039e06cc6288347092a34ac2198969089a25b20a3c0530452044c25880bb09a60e042138d7b054e051c3f18c631395051e2698727084e30943098155022e1aac38680950ef9045e5c989a10c3206240918bb080a7044c61286130bc212c405d84d30702095c5f581170836014c3b287610f121cea029c0bb09a60e0412b8beb022e106c0898c250c26178402985790f75014e05d84d30702095c5f5811708360f8c08981ef02b22e3c2698257184a18342d6838104360b9402d8ad70042014c29981468437134c12b84b118a21e4c45141179822044e0f78c250c1a16b408981171d7e31443a14117822612c435f81130aca08a40f78c250c1616d430985e1096201fc6bd89850436259a089c565045212c405d84d30702350c2108113090e35ec08f879919d9044e2b2815503e2268405d84d30702075465e82291a8610848228c210366309430a85d10c1a17942588d7b1c82044c3d4898482270f34219843708aa01242bd8281022a044c08b8b8b15322bec5cd457b98d214444e345658176134c1c0825717d6108425884d3070235ec72641ef896202ec26983810f1e08a438586b70d8e0254724877d033606940d0818f03de20243fe880483df40840d980ad16522cc45968a85024607646c3806f0ac215942b4857b02e21ca40f7470b81761c2c3a0870b017601fc3ed470b8f1e08a405d815503e2350c210870b1a561dca385c9a1184a18542e88eef0e16267463b8e408f1f02ec3c787b08ffb0f342268f370ff91e3e05d84d304ae27541c08beb184a184c2f084b10f1e106c0ac88971ce6224a3c7c0bb0f1d275605d84d30702095c5f584210f1f12c426982571af6134c1c0870b1c9227523c6cc250c1a175c3c5cdcb11211c4669587c48e1b1e3c3c6878b089a285235bc9db13ae1ca44d18a2b0ff91aae25886bb0d6e1ad439489a318661aac0d981eb1e4d1b1e38687110e52268c3638a2b836607ac81047a9935601fa1ffc15d0842328a10dc329079a384415a83ff0436391a3bec0ad16851d3603f87e682db0f3422b816c8da734ac3be438f984606e46f740bb81761b4c3a6838f095a135430985e109a61ea412b8a2b109e041415a885b08420a7415e8bda945712b426a89b78c1a26962eb88819b962152369c0bb0f520e3c42b40bb8f521b4c6b380ba8f53134c27d478982b239ca369c0bb071e12b426a860d0bae134c3a684fb04ae1e2475f87a9079a220444a84550da6253e28886f08da7134c36948819b9622823d4c6e909a6095c45186d38706290c36947898f12134c1c784ad09aa02ec3a684fb04ae1ea4453879b0f251ea630a85d10c2617840828e5b10e11e4e3c988a68f371ca451589a28f27135430985e1089a39cc4db814102b235f44d24789871e134c25684d50c26148427d825711a61e24440831708fa192c45e4789853e1dee1c187268e9b134c27d80808d67073c0ea8c211fd513ee2cf8fae817702ec27d873a8af31ecc08287be89f7134c1c1811f09f61e4c0ae80bb071e12b426a86130ef615e43a684211cf22e0418f8c05056a1acc3c4477b82ba34ac3bd479389f602ec1c784ad0d7f35ec3a345798bc204143a144fb8e9602ee26980bb04ae047c1c1894f16dd02ee66581f1071e12b426a860d0bca134c0aa9045036630840ea8cbd0af2047c1c180bb0eda1afc28884fa8d7f2d7c5b48b63151a07646c38e391c2d02ee665815503e2134c1c79045184215e40d984ad09aa02ec3cd44fb879a13ec3d140bb879a075465e84d3070636dc05584d50c1a179421984550a22047c3d186bf0f262c9405d479b8a22182c615879b0f523d343c6457983aa32f4238811f070604cc5af8b6916c62a340ec8d8700de15e23cfc1150f3d332e2698e2304ae332c1c784ad0ec61d940ac84d50c2617843b08e73879a1ca422689a303660ff40f581cd02d63faa711c935199533b65be8b6f034a2a3415f87cf16ed24d614e82a520f524c649a89311266041448a4ccb871e134c21384ad09aa18342eb811f07062e040998dcb0f3132ae6b3873a84b712bc12d486f802221ba480c045120130f612c81008033006471148a58016420225cc4c11149041625c810482cf059c10b4c1189b618542e8860d0bae02046e58989919625fe37389dd11750e3e12284d304ae0e3c20d838317d50e3e4bf8245071e) (ReplayFast.packedGroup 6 0x1ade1e78e1a8c6f12c426b860d0b5a28d43b98c510ee908a61148e1c82573a440958014828b00ec0298637028a24d4359cc6f0e7d051649a84b109ae18342cb81451a42324c03f8fa901960a7414f8c3901c203ec02587d905de0b2c3ef46378166014c01d8c6f11ba1cfa2bcc29918d6084453784df01962972059c03b0962014c6bd88dd1c39014e0598053027f12c42bc40538c6e02cc09f8053096232ac325c64b0d571e6c3554167911e059c2b246ab990e15a445e464b914e382c44b4637816604fc258861909ae18342d68c51113e21e42bf88a68c33223c43b857f112d16d60ac842113263cca09fc05301660a7c258813f0eca1d743aa857f8632159209fc4b1053a32ac2bd82a51a9e3e141ea815103723ad40e7818d027d15ee4388869124a1592059c0b31d7e014e0298c751176232c25885688af31d943ae856986361596325856680a7014c059c4b109ae182c615875d0eb23d34288876880a7014c25884d70c1630ac63a80b280a71444258805309ad158614e82a5193914d646e803a89ef004c0f8835517810d666868caa8653343401d42298962135430685d71459087e1998e6d1c89086e75f851482e70f3c81b41678636223a0a3c385100d051614e81668257037c30140c19e022952059c511119e3d3445d40538c1630ac44f88651156399c0598f96807700ec02980c1048a24e4095815d1a5623c2095c4db0c1a175c6fe8932818300ec42c805380760304029873c818300ec0a280c1048a0554029876d0ee2321422687290c2606cc2908daf039d014e01d8117028e04ac01d80c100a6134c1ac89ab11da316447241478076045c0a2c03b018209140aa81ef0a220abc6958d7b11d904ae01d80c10e8a04ac26d860d0bae086a095c7451a0639ac26d860d0c2a175c2e88dcb0dea249c63b88f8822f01fc3e240c180761eac01d80c109b618342698257022e26941f18159190e1acc1c281eb17d62e3c0d1818d15462e9400e8123028a15842b481731346216a08bc03b0182136c30a85d10c2614842698257022e056464386b3053e07ac09589a308fa24a418a88fa82571bdc47f8c771259045e01d8113936e136a060c4d3025621541e484d310160504060821e807700ec08b874b0076045c08981550da5045e01d874d007613dc25884d50c1630ac02984d3022609140aa8117065208a4695898f1c2a266208bc113028e00ec27b8116845334ac4ca41178962135430684d30a6a08a40aa89a1188a06841c281168a6b12c426a86150ba214d431b872d14ce29244f589c28a6b1c3c4f7899f13d6277a0a3c03b022609143a281468a67317c78144f7807613dc3a5803b0e9a13de01d84d30256044c122814684533bec4c341479356261c6e8898e8227020401dc1130076051c0ae82291a561cfa1fdc31b0fe908a6089814700a608a42698d51070a36a469681a1093e35e41adc9b1005a34ba114c113126a051e01d873b0962135430985e10076044c2698159190e087c12b87611ce61d9201dc0530226051c01d82290962135430a85d119ee01fc36189dd0fc108a6269835882db0c5c178403b9956134c12b84b1028e13543058c2b0c261784089805302b2321c01d84b102da375c76488e082db39cc6f3403b89a6095c0ac8c870d6607ac25884d50c2e161c30a85d10c2614842f083e304520e145f58b8f034606345518ba5003a048c0a285610ad212c401d8e731bd211da01dc0310c9e1bb446088d30076045427b816d0a6a0a0a114c4c709a6095c643815909aa184c2f0822910e239cc43643598a2a0ca60ae8ca30e8a131c1c283290342059c10782871af10ca63a2815d1362268402a82a9050e364a114c3311eea0a9476841478226108476784d30226359c095c42102b2321c651821e8227044c1ac81130256014c63a8d67048a051c25884d50c1a16b43f185231c66207a0a3c8371bc620f2089c229028e091463a812b068a134c2138113070a047c3cc8b808227051c122822909a6109c0aa8c7502560d141c28727022e0c94194811318250ca60aa8c250c2a174430685e5065207ac1408155204233840d990331f3e291a194c4b119c2159c4d18319148d08a60a38155048a31d40f8851104521e946f187a68453309430a85d10c1a175c4d08d2b11cd051e63a812b028e232c61286150ba225fa0a3c4d304ae0d142888147083a0e145f5421f84ae02ea095c12b045209140298c250c1a182c2f28c2b18ea27844ad81fd1ede2794263821e845304ac114832906b331d43a34329896208a426a860d0bae01fc6e587e2845312c426a86150ba218342eb81551356085473588e6825732ac3c6812b02e331d43af412b8962135430a85d118ea04ac0b8898900a6132c19882a109a607c420e80c11b6214440a49047119e353c535881482e331d40b888c70f36232a0b8c511028f1bf46e0412b98ea1b9c63a84b109aa18542e8887f18ee22ea089c9c5063626e2060c1f1083a336a05dc1f10d65014e0608053123202ec705890a81830304089815d00a604ac695896a825702ec02980c1045212b4089815d028e134c1c0812b1a561bfa095c32909aa182c2da80951c8e39243be81a1034a063c0568a8516522cc459681d90256361c2b08569056a05c20a3cd2b12b9044e060822900a602ec0898147142e3a9450741478176)) (q (ReplayFast.packedGroup 6 0x4c38686ff0e1e09cc2e78bd48c97192c4f48ec28e1f1b4c08384111c7e004c3f6870d82aa3aba37fc1070dfe0a1c2edd0310421104614384108b9f1fa43f3844d0fc9104613986d30bb600ec083828d08221c3c3a288bf1a1a27cc2e7870c8e1f1b4c14582a71b5214547af871e8823104428a470d870a2ff22edc1070af30f74232c2890881104620f8ec4820f36d414381068177055446e80ba836b127c4a241078da6119438781070a2611fc24182fb00ae36d42bc803b13e609cc5e9410788ca145445f8e8f1cde0ab436984650e1e1454392846f083e12fc73781b5187e3a3c45f827300220a2c146841106060304396821714e205040c2870d020e25843888c510b62176c6bb87e68e5b2c7c1be4725917e39bc74782ad0af3004c008828d194e0c0c060446588ca22fc3928211094a3d7c15344658e4a34342bc86d30e4a145410888dd03fe11fc2428025035e11940bf4025804a032407d47259b521b4c38fcd951dd11c6e0c2817c8e270abc6be47118e3e25c2387c2891b69192e4fa8e9313e118de325863689e313cc2788923074e3b24497470d95562fe415f8bf48e1705fc0d647079e022512382c943012a2882324c4bf0c911bfe20f85148da736a436946f78a260e12361c1fd193a41bc36146f5883a3a045a5845f1c951b4e636873e8d8f1c6c389872f08f61cca361c4a30d66327235fc1c106c51aae1dc86aa8d670b6422346b1860e1112355c27917d1192e4fd8a39074a286231bc9fb14ad09e662e907104f20e945124619870a1c9a2e3c5c700220b8a2dacea7070916565bf82bf16f10ac657b82b08af70aec188457995d60a9a2b4cf8f150d09c618b831b04e227022b2cd81088d14d629a8725062e1c1226ac4d5152514d618a831b0e0d09c60b882710636203a28cc6bb0d7a35bc35844d5973e0afc5d1432986522aba1b1c36308850ea665f844286b32f4459c821d174d0ca658d80b50ef9059e18d8166848b113c40d4235853e0c92114c35317b905f65538be7057e2f6a0b8c17102f9076e18a89cc82fb282c53083af20c105c66c58a2920c1059e41a847c82c32cf459a8473165d053e18b813f856a165208bccff19023732089c949074a2532059d0471439014e05980530ede00ee0298113029e02cc029811711fa058c0598053022e23f401d813f123231c40b3414f80a602cc01d813f123231c44858c59126504fe02980b3095e135408b88fd027e0a7c0a7413f80a602cc25784d5022e23f401d813f0fa615e40a7ce091215045e02980b3022e24fc495803b02c22464638890b18b2053c4994161863212bc2b2411780a602cc01d811718e2242c62c8ebf126504fe02980b310b1045e0598053123224ac08b88fd0fa612bc28884df128204444ab4117895e135430a85d11e8e0eac2888940816702cc029803b11ba044e08b873c8167044c09f80b300a632ac0b081678ea2212442681db1c5e21420b0cf990ea23afc325413f81660a7c089c053022502ce0598329027d02ce02988530ea2014c26d86150ba218342d68cab016621244268df71c662142059c13f00a602cc39e89350ea102ce029803b18e2045c75f8935016504fe0b08053027e1cf20b0c053022e04fe01d88dd00a61d44029813f10aa3164426413f80a600ec638813f016702cc42788531096216c424896306324014428413f807631c402985110167036c427885310be0eac11a405381660ca409f80530e9602cc029803b02c231bc4c341618962135c30680b30076175c09f805300fe09148368fa1131d053e6868080827f00ec46e80b38102014e01d80b300a60d62059c4b100a61afc01d84b100a602cc6378d7b0fc502ce6b380538166053c0b1805302c204fa029c14f0166058c0598053029e0a7c0b0816703b612c4438856910d1059e258816709621aac71788b482cf059c44b414f829e14d401d8a3502e2053e059805302c200ec0a788dd096235ec435414f80b6134c0ed817d1dbe07f46958515029e131c6b2417d896235ec63883a882c305f4114873f1d7e0582114c0b302c205f475f81630ea505f60b0803b02fa1b0c62a417d8076014c05981611d7e28d4114817d19121d6a114ca35053e1d5a0b0c03b02c208a439f816118ea3872114c07f0e761d1c258822882c3146401d80530166058429ac4b11af61de228cc03b146a00ec02980b302e205862588d7b02c22374435416198e2016c0ed83a91dbe0584695814f064603021d4c8911c5e22ba114c4d70c1a175c5208d7682c70a6c0b182a31859076e19c880303b61fe20bec3390a221da41148e31074605f41cd422988aa321c3b04145836607ac78540b38166051465586b300750516059803b028a34341144145995602ce29a80b3096205143ae87550afe34943b2414582e202ce01d88dd0a320ea40a28c250c1a16b402984b109a615ec0598e33115a26cc2b288b48a33051401d805318e216d21d4c1450076014c63884b10c320ea46438892875331c46f185111135051601d8053184a18342eb81450a3231c425883a910d622ec18a8e5e8a3331d443f414598e21e2a059c5230435014e0a28053007602cc31b873f0076014c0a280b30a321b0e0ae8a0c8a331b0c3a384b109ae182c30687410a321d0a361ca350ef212c426b860b0c1a1dcc28c87748167014c01d8d0d0165) (ReplayFast.packedGroup 6 0xdfe1288935084d0076055801c8653126c27c8440855f0944107c0170efd07860cd81ab9a56056a0c4c0170e9d058e00b86b482b7094405bc0170fd500761bf80b6802f005c6d4801720c6014c05e801d018f131456783d7098a119c0c78414803b005c6d480c702b6093c0b1801c82b7005c831815a82c7005c076c05b1dd100760b1801720c6014c05e80c709a6093c0aa811f003a131c8448ea70312067c1db8d2b042a129410080ed070a051c5c08aaf16362d7460b830501ba0e2c6064189802e055483181ab018d007600b9063049e047c0b184d302aa07841bf820f033e06245c98b8117622abc00e8d8700da0ca42b18e24841f005c83180c7049e058c0aa81aba04230840d581d500b201020f0c0171d52031a0efc15503aa40846108d06818f005c6d4801702aa34ac0634107898e3bdc0e48447060a051a063c0c7049e077c08382a682c7041c0b141138226252a0efc01720c602f4083815509a6340c6db8a5d093e290c1c18ca5038303bc7bf40c7818e005c0aa8d2b020e0e220b1c4d3084d049615886ae818f005c83180bd0a22005c0aa84d3020e08542518201049e109c09281eb033e255408f8519018e0ac2092c01720c605540ea8d752041041e00b8163002e0554831805319e602f46d4893503423a2462789b10a6e11ac68a4017820e314c083801700330a6c1518c9d1f55005e083815d1a56041c02983d1017a005c00c8e8908d6049200cc5611f19005e107824f020e014c05e84d30e8a313c1c080ab02ba1d146278e8919e606940c781a107a20f8c10a84a5093e25143838d3d002e0064092c1c10885006610a849f094a2514214904d0a0200640ef812516022a445c58b29157a2e1c05a85fe83bf07840ef8bac80332e5c5648a9500322e22000cb8317662ac45a28bcb00022ff2109cb7d16ee0afc546420f820e05741098561041d084e083815d0426014c0838e89189e0f44252849f1cde1c1a10bc4630885084600a82e1210d04e665f90570029041e09c81fb020e08420dac3c707f904e60298139075a014c09c8107036a0efc10b82111cde10420dac33300a604e40838db504220f7417081b4820f041c12180bd00a604e415786210382405a157c24300a604e415743e9898e32921dfc05302721cfa083c243020e04e40294107877e090c02980bd049e134c39f8aeb0b3e041c1c185b51e0605041e284db0c1a175c1f487e2877f090c0298139075b1f8c62c87da82b7144405e413998da04e469580bd0256056c0a5814103fa351463383ad186a1b3c4168821101604541e28a311026131c3f78eb6875b07f46a28c671a5602f440f882b0d9a045451888110fde15e20f7c15b029607f46a280bd15d6353c3f78382830714240718975094d04e663680bd0e7a12c469581410e4a04ae0cd818311b502f605d82510ad204ac05e815d1ece014c3f580bd0ad2356c0f740bd825615a405d8251017a014c4f989970fd607c482281b31ce223cc4c5899b096e39f4225871f083a04e205ec0bb04a204ac2b4824f07fe05540f880bd13e61bcc27884db0c2a174413e83bf0f2a26841d68c7712b10eb61358d39075623a48498710817b02ec128812b017a260405e856907fe07c40aa81d5009604ac4bd89830eee31f44d0860d129a165c6e882ef143e25f205ec0bb04a204ac12780bd0e020454479899b096e1b5c1d583a712de424c4bb40bd8176093c09583ff0ad207c40aa81d50c5a02f4381895911ea3094141c6150ba231da05ec61f185e149463e83ad074e185430b85510ba2161c3178115017a0f0c14185770cc2424c32f462f8df6424c37c462d84e6016c08f86af0ed6309430a85d1022a18bc3c0862d16ca0efc1e187c9185d13c6475898287ff02ec128812b0fd615a409586f502560abe3f18dd10fc90a3608a87a0825726ac2b483ff055e01fc157872d0176093c0fe8251162e1b0c10a8f7f0282052c0ad812b051a17c414480df209e12a4220844b0e0a20ec39785cb0c4613c439c8a6318ee2742397c5d707d60f1c41f470589b218342eb83ed09b218542e8860b18561cbc382881e8e5f271c5278c770e611c16701882a8d870abc15386c308c615a2361c0bb049e38fc69585799df23dfa157c5690d8615e415746c383fa1b0c3828d52855f0abc05d86b584a21d3a157c6b50e5a0abc26c860d0bae1cba35ac0bb049e047c0fe870f1a5606640cd82b10d691cce182830b19f51cbe6fe87488e5b26ac397872d00fd1cbe4d5872d01760944029874e8e5b02ec2b4841d08be2d2c6de81831a551c9626b860d0e8e24843a4470f95fa3b02382cc491ced1bfe18285548da70f247ee4107840207fc2518ca705b6041a361c2771e790e261c487728bb71c1439b45698176094428a42b1856215a453f4107820e00b477b45cf9e361c2a2bcc15d1ecd159657e90831c8910961eb856488230554083c2011dee1b0c03040bb98da36d405d8411020e10942bc8d47020241122bcc6d30822144c08380bb084a00ec4f98273050e176c37f8bfe884b0f742e784411a8e350c14790308177104408382730da6109420e85790176173c01d8287042e121c0ce86ff0e1d1c7e4c8899a8e1f2fdc5fd82bf15591bfe42387e508aa1f9a2e7c00d0022004c0e083a88177107405d4579884a27cc2bc80528823041c2088e3f0da6))))) (q (q (q (ReplayFast.packedGroup 6 0x12c74484db0c1a16b42cb8325040232f40b686db06da04741138c18840309248038be310e20c5c10043ad8992080c1378ccf00aa00a40ea80fb023a02c412489fd1a3606341bd80bc87130a741528c8110de33fc5e6438182960dfe00b8caa8297007410d84c907a20eb40a582a5053a320425384991845052e12783ad0436144400b814b09b60dfc08e83888297313c74483ad09a60074127821b0296144400b83808297092405884f102960dec02a8029146d0eb6127821b077e00741e884c9002e080c41183ad094e0c9c299421b8436093a0b6c87102da0802299c4db0a3318342d68518882b3afc12743ad853a0a9464083d1104610541d64519868e1ec2286cda717c2112c7d84509899209244fe850108b113ee00b8768893305dc2b8441582ee4232127c01d002e126412787630ea61d8426d860d0c16179461584151ea606cc394876489e30f441d983390dfe342224ccd2503f510563b187690ea632343b044118662310408bc2a5053a045a1ffc7cf19220c4215dc33305762f321b4c0091ded0ae605180d082270afc551403b8a6a2f8a00ec2b900760ae400e8113002e3d9c42482a5053a208c7c283ad037e33541b4401d857200ec15c8017003a3afc1c0c37f09b5060e00b87aa803b0f4467982b9002e134c1c081831d7e14546278e89041a052c00e805500523ee41bd838903aa357c08e81a101a50efe00b87ac8703208c0718fba82270ae401d8381057212c400b84d307a2208c1df82a51d7e0a741ff81e1002a21c428a8411022615fc434441198e23e340448f7e87ff0e0415c83bf09a63afc28a8cd506660a7415281bb002a20a40708e6c877f0ae42588017077e3afc1bf84d6877f0e0426982b91d7e208c1e88cf3002e14546438e89189e05fc0a5820d00aa3ee400e81d303aa357c6ae837b034226321c0c2b900760ae400b838119aa0efc152829d0f5a0ff60df8d4e877f060c2588f6709ae005c1bf418387020f4415c8017077e0a9414e87ad1f0a060a1dfc3810572005c7448c4f0f5a038c7dc814a87030ae410dc4d304350dfe30685ad15e20dfc0ff8380875b0a9414e80150717037c7dd436987a242347418368871303d407d80e100aa11ac3ff814a8703339444b41ff8c261484306859703fd0dfe43b8e3310f50da61e88c2106c50cee1878d14857740ec7f042b980a60f440fd8553041d0abe16d8dff20a206ec00a84610742344c044904a80a301442b942518e220ad4477424f83f6083c121d025005a41aa107c0170ea508064a38c511291044e4a68113191507fe2ef906903df0b1c0f741fb802e1cea0f7c44b1a2907860dd881882b717c40ad41df8e420b2c384418987ae10520aec305061a11120adcc4319a1055680b8d5d0a19052e50284ff027104ae2638fcd07660572063c2cb086102f6557852b15d902ee1928be2816f128c15c401985b63fa41cf84a109fe37fa00bcc7f017a143c00c80bd098a005c0fe8c6d1a56052c0aa812b189602dc06f8d64816f062400bc0bb0032005c0fd81df04860cec6da401783de005c0f081df017a02dc1d9836903be02f405b83b3067200642658d370aca0aec1b840b78032056c05b8155190e08540ff820f018e1c3415340c7817a031c00c415b817a00640ef84cb016e055410a8db7041e290c0ad41df83be02ee128850f017507be00b88dd0fd5077e0ef801703c336a43f541df8486006400b81e103ea0dfc4af80b7190e077c4c58997079225bc24c88f283c3340c05b41df8032090c06380bc82c700b476c40198032091c00c850f017904fe18d813e803331fc00c401d86723c0a00cc1631356058c0ef807f02c6007405e81df03fa351400c81e11a563dfc06f87d71c7e13e473441e183fa07bc10a41df82c606264d581888033006400e4163841e007405b88dd01d9007600e8c6d02c506ae1ee807e82c700740b180bb98fe02ea0b1c01d1b52143c05b4125830a08da083c1770d7d02ae1ee82aa803b04940aa8d2b048602f405584c7049e00741d981071f9a05761828db2820f00740558243021202f200ec01704a2041c0928155048602ac00e824f055e328c0ae8a4302c6262c4cb89771b3a257a0b1c201017a131c0adcef700aa34bc0ad415d9a060492083c12502aa34ac08390930155041e09281550156007412180bd049e094400b8215094a128c100815d0efe041c0ef415d848602f40928155042a128c05584c7049e094400b877f14861bfc0adc3b7180504960ad81fd0156090c09287f902c50496092815b1a560574153412582b634ac0ae81fd0156090c05e81ab00fe312c09280e88357090c128815b002e34ac0f7874e824b0cf429940ab848602f4288801704860944127801d024a055410a820101560782092c125048609440d5815d02b601fc0f782a686ff093c12884fa86b72bcc53d41e1870607842ed8b4283c30c941c18c1d182504960b181551a56090c1278215040202ac00e811f024a067c78e401d848602f4288801c834b18840a3c5f107c100760cd81a10486093c12881e1042a0dfc0a3801704860944127819b03c20854100837f06b606940d08f7f07021b1c00e80f103a90e0600b824304a2093c0cd8d2b03c20854100837f06b606947bf81a1136203c400e870086b7066c00b82511a561dfa0a3c201093e1294213835b028d) (q (ReplayFast.packedGroup 6 0x47c0d8821f012d06c619281b080f305ec3bd81770f2a3ed41a280790e2b062c20ac18520550d1602d837d01f20a6420a8eb30542353c3c5407982f61dec3ca8fb506fa0a640bd82bd02fa047c0bb877b1f6a0df420a8b7309860c0c17e834b057a05f43d183b9023e0df41a282e50e5a0be403c878f13921c5413a8b0701722a9a20ac77b09861054199878f15891e560c681871342047c0bd816b0f2a0df48398b6f178e1e643b08765078e09fc3b8479582f61dec0bb82a11846138c1a641b187721e445ec41ab836206ac0bd850f0ef506c665881b08e2b1c543ca41ab832206340d5837d178e1cec3cdca45166e1df407f811d16dd06c60bb8fe703610fee1fd8315062e20c21fdc3fb0fed025e1928b090432369453c853515422f145c68b3500f603fc04b479596222b646238b70835706440bb81ab0666308c39d82a10f26291408e8a78835705ec21384c303221eb40d5873b1cc628f41dc879304621e44604479387720c9429a871517c906ae0bd84271e3e05dc39d81ab0e191e3e1038c608f1b320c415478b84ea417205dc1db01751e2614f801c8f03050c70b477f87721e445f44725893a1c923becb37154608647ae8b0f1ad601ec6cb47798eca1da422887608eef0234500477583723e0a3a1c5150e860dea3b9ceb5002a059460a4739899e1ce23a1c4c907de1d0a3b8c4b31fa910b6103842c85230c2c18282bd05220e6a3b7c3d106c51db619182fa8ed70a7c0b6475587a237fa3a7c3ab0e9b0ef46a58ecc8e97130c20c8e0f079e05ec6fa88b3050e316a3a4c3f5005e162a3a3c4c306e60ab47f3474585360a8c6404743854a0d2c14e8d408e833c0417d473f94aa0b1c7564217840634640de873d042d093e10187051a321cf412740a982f630fc20f8237108240bc1b080a88e7b0f7406f8cbf06aa01548354739840e3d3a39bc8b300291cbe6ec82e28afb08142be41539082054a396c29915891c9e2618725894212945934723948a1c8a10fcfed043d1c8e0bd8f2f0e4309d411b441586661bcc7f484a31fda08ec20a82748e3f130c20f817b07ae10341868ed689e7113c65084f28e273a146fe470d8542353a384cbc315691c1e1018cf08d8f13340bd86c6887b132421e41db983a076c52f4705840609bc678470389ee00522bec1490af90e3e1aa838e8df70de461f46f986f23ed2168c2a105a11bce68982db033d1b3e0bd8f2c8d9b081483e46c7883a3f5a361cebd01011ad641983a8836307cc0d846b3891a0bea357c30f091d10b619e842c8c5f028c59f83491fbe0c2c803462d8372402a30dc35514b2359230cc05506d1185e23490188af30f8c1534577834606744d044ff84ea417a21ec26f1cad0ab6007820502ee37ca00cc01906460ab400c843900a607c428889a1028236c452a843d091e107438942ad80320c8c15643fd8f22305a156c43900a60ab414c82a1002e006428887ad1f0a0ff473b42d987ae15e2156c05308720ab402b8dba855b014c00c84631c7e0f8c156419f861e110200cc017003102f616c8014803302f421c861709a6014c1f18577033e0b6c1508cfb0a2a006484a84ff01c206ec09c4577817a10e430b805b00a6134c1f1819f0a2a15dc1eb909113fe119c26282d906d21ffc00a8c23123915de1f184d30872014c05e8617033e095c21382a10c3205040a48577186a21b22bbc1bd0aed186650e8c211499067e12b8619033e145230bc60900a610e426d86130c2a14842e887b70f5a1efc18d83c308ea0444225880d1c7e0ff46a7800f075115de1748d4e817b134c05e85148ae300fc30b44ad8aee12842b840bd80a610e426983e3095a016c05e80f921220c1c0aa44ad80a6067c30d8c71095a136c30a85d10f6e1efc18d8fa30acd186e029843909a60f8c30480bd033f0b5484840bd884e02f401f86170e4e06640cf89a08c2f30ec26f40bd80b602c417280bd0bfe177a304c4db0c1a34d43d845ff8196137a2efcaa700a22b6a2edc0e3003116d64148a048b3f037c07a4587876a3d9203bc07700de2a822bfc303061229522bcc4690ae515de16d88028ae70b5422045719bfe0c3c80745698c423fd429b449989323a4221cc0170871158e0de851d0ac30eb4174820b06a915460de846b0a670b54222451d837a41ac174805904ee24f2284c73b089611447e08760887310e402944f1878e225224cc1bf127910561998a028823112c7e043ff85b6415450984a114110eb60de8e76871b050442283ec8713005c1c4816d0ebd0e2600b843912a50e061d7838c83131324233817b031108761eb8d4882f30f6c0bc4005843a001212dc34f04b50ba61ee86b285a3005c30d4179841205e212cc2590c110ac625a8f4a800b0794002424f837a33d42348362844f3d1c18a8dcb074e0eac17482d10581086e0ee851c83830ccc6a4416d9d0600720a5cf01193100762698017003a093c10d814b082a0c941c0816d054a0a741008c8109920e240e0834b094e0f541f78cff1db2089c1c18cbd023a029415886da844f0d2c6598227049230047388b0483830a9414e8c81064a104472887cf001e05dc28481c0844f13246388dc50a0614041ff42019ea606e46a7416d849e0e0420a814b0436007400b84d31d120eb476c805505520a1c145816d06f60edc391416d85520a2c14384c9199e) (ReplayFast.packedGroup 6 0x2e84698802281230bfc5cf4023974a2e9c00e8ba100922c0c2d7830b173e00dc14280fd1746007c26a8075158202445d48cbd034606740628b99170a2cac011807b04fe0c3c5d581dd08e614ec2ba851709760ad41a881f7024e176422d40fd86022e9a048c0fd01fe181a00ec01d15820bf400f405f9986135200ec6d5003a2a4c18282bf173d007601682f700be36545d2828919620aa435c8379190e3afc0ac82fd003a076c5d1408f821e17e200fc52b1606007c03d8b2b00d732c4027c0c51749007e5d28ba300d62c0c00f85af009e2a4c0478d6d1741023e027830509a9013e5d1806b160616bc0148cc319622d840628b2b009e2e84144808f01fe007c2ad809105ca387a047cba307760c1c5d3404f80d6007c173804f0a62150c04740cd850e0dec1c1834b019a129a04ccb030b5e0d3c1b08099165514ae54985af0a551b5617e8ba28d8f0bfc1808f948d772c0c03d801f0b5e38a470946b1965601ec71346ab85ca0b9c154802d158119265d581dd173116be2d78b610162047230dc2e5054d16be2d78a93016232c2303cb471656031484245e984ba2e522d7c0b91605165602d8db906260362045c2db1bfe1284045457988de2fca2bbc0e312c915ae00b88908ad305640b64329895a01fa16ac29b18b63052157c79f0d75063600b8766827b0b5465c8d1481172954180839a80a3137c14d805b01f2014475f83d10546208c09e8515055e3bdc6b4808b094e0b54194413d82ea014602882a302b2016c07c82fb143a0b4c4df8ed901be0302028c29b00a2016c0ac84231d6a15a43b940518536016c09e805101f205642bb8eb50ee6037c76c413d823a016c07c8159049228744d08d5d03420a8c09e8eb51d21014608e8ebf053602c402d856b07e601444d0818d0e8a2cfc3a18a368ad7016c75a877301f2037c0ac8ed880a3014c08e80b100b60b941f989a105fe06346438529060615ac554805115b915ae7c4805115a20fe456045699dbe3b622a2c2c720aa1cf40a94541861e1ac2297c4b7074e205a108c0e5042114a600b88d48a0f0bcc192422997e208a459e436786ce0dbc19e8cc0890b07f473b423f875608fa22fc0170101023625084a3011910f61c383b8882b005464087d48817067c1cd43db86ee025a1ecc26f1ea60a8c1ec81bf037201fa1ecc29b1d210d167b5805285730ddc15c42d180a63d5439440a98e0a02a215ec24b1dcd0a4612a86fa845f06f4784416585fa0a240b2830505c633cc1848291091d059617e822f0612123a0a8c16502a2005215dc07b1c410ab62ca8a8e845f08bc18282fd052306540c9817c845f0a241fa816d19e60f54289822f054a3afc7c98b1d1db21faa117c3f519e6128c1178307189e3afc07382150b0109c624d84a31e463c3a117cfe307ea0a24183839d0682316a10fc4a7188602247e7409f83b2385a012c02500a6133404f4163805e058a04fc02500a605ec20e809f043e103420e802500a605ec10f8ed707c6181c2428b56843f0f14702409f804a014c10f84a105420f640bd822f0492027c7c5422f89a60094029821f05420f641ed84a3175e16bc288817b0e1a0e0c05282752035087e20e8f3a804b1b1c01241b185420872012c45f1696107401286f503e20bf42474025802e0f5c20e8b4b08be3a041f184d3037a00640d88305081612741a680250ad20bf4421817c8363095c5f586491be1054e68c84a320a902ee6c08cc481530ffc1e885b7037a0a8c174893d1f0a34641d68c270a0d025e26084ea80fb2b4453b82bf15a900ee03c84d3070600ec5d2809709a60e0c08e807c812f2fac10c8cbd0346067456b8bc7171e07643c0407d961e2dbc10c8aa31832006c01e85270a5215142a085e9166e3fb45a7807d011d01e601d8079099210f4156809707ee144428783830ea606ac5518ba50176054c02d80a882a72c3c00d82e504322b5c0d88b8f01da3f9a04bc0790a1e14443bd4079812e054c03c41b1a03a0194297856a835732f47744153987e1c8c3b340a98daa047460c4079812e00ec05486ab00f20a445eb40a98a261c9c7da80a9197a068c0ce80dd9dd2075439d40a9869a1dfc0548a451cc61c82054caa3161e1dfc1c3811f0ef21d7c5b78bed01ba15e42378b4f0de63fb47c5409780760e0c1be80970e3e02a420f84c3055a292c3a3861b040e3cb47f687cd038e09d204bc0970076009c1c184e31495025e01d8383012e1c9c5228152812f00ec1c1872706fa025c10f8153846e3e2c78f8274812f025c01d83830e4e054c26182ad0a260df40d882990542005464088410f1e08f47f68d1904e9025e01d83830e4e054c261837d012e087c7c58f1f0575054e18f8f1f04ea054a04bc383098600ec393851306fa06c416881f3034d00ee0bd803b09a61dec288803b09a60e0c5f58191031a08bc269838317d606340c8811f20e62dbc71b8bc70efa08c438b403b8076025c0f884150a260e0c0f88bc70f361d9a04bc03b0a261f0203cc8d5056a22a201dc17b0ef606ac287871502f600ec03c8325012e0a440be40978f9e06c201dc07902f61dec0c8818d0076025c1be822f8f362f1a04bca45012e138c69b4097864a0ee43c98b0d181209c40b8403b830e06340c8817b023e0c9404b837d183200ea04bc11f012e0c1418582bd045e33ec53c8792812f))) (q (q (ReplayFast.packedGroup 6 0x2a40f4c0810a1e0b4446141e38a1e230a054c0510151077e3db82e50ad1070e28785788353092c3a5418f88ce38fa0b3c87d0da6113c462850f079238144614155a05a1fba093c0b5154d04866fe85d51856385208cc01710d1043e6c781d281ff3a6c23b40fd889e08fa02fc8b700be22a2063c46b1465017e08788868047005c00fc01f018e048200fc01f0dce017c01140c78a1e008e09381190dda1bc401186e50636031a011c6ef00461b9c07e802301fe1b9a093c155024e0a9a0aac127003f1b7408c86ed02aa007c3604155990e1b02093c6df01fa1b9c37281190dda1bc46ed8ded0896113c1d183a7010225e437141218dde008c37380fd81fa1ab208cc1190dce3afc35640c798f63fc4063827b02cd046601185130ddd031e15886e080bf008c28786ee8047134c08c86c100be1bb44a784d30045017e06386f100be1b0438286da80bf134c029801900be1b72063c4d3018d017e02f86f1018f1b04011c0230db5017e377805f1ba21ba202fc6ef00be1b8c36d86ad0d82038c7ab857700a5017e37283190dde031c02f86db1f821b02063c44b08ce02041e480c68233017c3774023804604643744023837a4064225802282333744377401f8dd2046400f850f0de1046617286ef1ba215a4373401f823209a400f826b01021b6c36c9059057a080c2fa85f316821ba208cc31714ea1ba464386e701b202041eb85530db5043e6d0808081ff05b40ac86c081fb014436040d58666347a066c1df0e690266133875280b300bc1fa4001802e0004194873a800307c404c830f05a6337419180010a221db402c805b0236144c24781cf019a09dc813829903360dec38b40cd8a260b4c3b68059019a016c04c800106460c3c24781cf07e6005c0ce8cdd01ca046c1aa819b05320dec06a803a80030b4c288876d00b20334072805b0132335c08d83ff0a2606e400e825f0392072c187801506460a6c66e830b053217c400b848f00021074268400186f6123c6b180fd031e399411580010ec21d8c22a876881fb00ec22c819101a903361d084a52026118204cc0991e2e0e6c19f876d00b21c0a04cc3ff0123005c2c0407b802e216a038c017109d01be1b9809680db2f0c7a6406180a215a201bc87100631efc030803110460202018c7bf006e10a426d860d0b7e014c10188c1006222d403088970eca07e402888e1110a0b247ab40318f7e01842b48031006e230403680610eaa112c44b88e10e121614453406d80c221c43b2806580a201fa030c037112e3164465405f89b618342eb804f9b96020201bc7650f7e013c46580370ad1013e01b88851182013c4538c710dda0a0c26d404f918230a430a85d10c26164c30685970bae12bc01b88851ba200f446982271e8e31a447083a310e21efc088870502aa03d201ecd7b010100de77a80318eca00c476d8897006e1ebc45a40378eca00dc02985db10e100de3b28a3f10e100c628788df054221c43df805111960a641008018803f09a4135801e80471bbc617881504d2007e36c87070db5006e7c48aa8800f005c44740038046001c5d2801f15262e8c0388b030036000c2d7830b174e17ec04c402380062ea43e7840508022e9420f80cc800f0bfc001c00316c2001c6f28ba4800f001c00fcba50006330c5b0401d84ba0712003c02316062a4c00d801f165601ec00e8ba1173e0a1401b80490b5e13541818bab06022e9c0868e27000e151c2a781210b32163c16782b7085236b422b8c9700de01945cc8ac10392070a011cb2b173e0d4c5d3830109a9007e595801f17460b940188ac100062d840118065160601ec00e8ba1009216bc19283010d8e2e9c0868c97007a2ea2018c01f17460b940018b610062013c7068324809f330c2298325090e06a2018c48d0649008e5498cc31749007e189800316c2017c5d24003960616bc011810300062e8c03a83bb023215742a4801f173e013c358401f8046040c0018ba3077616bc03a801f158200c41728b1d023215742a4802d00c20e8c088801d17422c0c14386ab055633ec07a806d1656384c1a78c870f9d01b664780831f0a353c0a887748063000c00f8ac100462e8c1dd806d006600c401b8b2b15262e7c65e80c50cde2ea40d1830d17322eac23986970a261074210869b0f9e18bc00c869280db008c0018ba3077601d400e8ba1020601242d7861d0006008c5d183bb00ea040c2d7806d1656013c1868bab03ba2e64087847101f9013e001801f158213540278cbc80db000c0118ba3077601d408185af01222e6407f8471021e2eac2ac8b0300f6008c2d7806c821f000c00f8ac103c62e540e481f281ff000c0118ba3077601d408185af01fb0c842af85a681232c0c03d802300062e8c1dd8075003a2e8408180490b5e086c5d581ed064216942a4806d9c4e0c345cf403d89161204324400380062cac011803d00da1aec56082f90c0a0c940f883030c9101b60118003165600f4581807b003a2e8408180490b5e325c2ba806717322b0417c860500d707c4192403d86a60242001c01d1742008c0818049160616bc0358a93003601b407e8b47007a0e1c647800306062eac0f481e30bd22e7201ec2ff173e01ac5498ba900da2c0c00d801d1742008c08180490b5e00f400185270b120b3418182e517560c940ee848b173103f65498b03003a) (ReplayFast.packedGroup 6 0x31c40958c71023a063428880eb09be0c92075c18d0a2231c402e833109be076c26385c7002e08045b68199022a230a073ccaf03a9033621c8766816f303457682e7182502d600b88cc81330f7c0f0406b802a3e14809405d8132017405a80e700d6133c198815a813301740ab80e71b9a133c02e833118860264066817b014a090439c8117016a31ec03580b7021e03ac072811f0a2a3f3435c819303a1047e288827481d71ce40758f530a2a066c66c41179b2203b2066c0e71595026619880e71ac602d4155405d98e20264073806b099e0cc402e81cf03aa00b46c78e4302f6043a02ec117013202d435c802d019a039c63d84cf066237346b18e430556029417c805b023e01742bd411f899e101c20483710a160b2208bc0cd013231ec08b817b081d045e7be846d0a29033604c80e70662358c10a80b518f6045c0e981cf023e2c64066411f81ce373420184cf06620a8472181a10e71045e04c80e71b9a100c19886eb18f60854035810f15960a0c1508117003a3ee40664117899e068411c410f899e0294216801d0481026607380b518f601ac04c842703e2073c26783311b9a363c0a34099822e0cc4267829900d602d40738dcd07c2363c50e8b53042a043c39980e90131043e08b8331099e0a6403580b501ce37341f08d8f143a047c08b82990542010426f810f016a31ec035828d0f32381c099410f816a039c03584cf06620ab46e69001021e0f8208bc0b501ce01ac26781a51b9903361c48766816b02d40528116816b039c6e682bd02b20f541988f3f18f601ac14f8789054a0fbc08b8041085a084c00e90231d62047407080df064a076c14b80b506b61c0205acaff16462a2c5bd80b50199084e07383311e7e37341ea82bd02b2045c21682a500820fbc3c4829f07a631ec035827103aa244471a8d4f2002349414682b083333f340668bde81cf081c10982051e0233740cc8eb301ea039a166c19901e9084e102820300d6058a0cccc71023904960cc81248143120c192406b8142055c0508017054201ac1018139071231ec439413980aa424c1b440a180d6081c10280151e020a1c46880a119ba3acc7bf40a180d6081410380a1002a0a1c63d88d109463c0422082990406005c1c4811f051a0c0c1c480411b4a0ab410984e910e5028603584a3040a081c10180a1041e03e478081cb088d039e101820e814301ac10282070406005c07380ef0b6a34fc09c83a30766112c4398e3110e901ae6e683df07ba01ac1668705037a1c1c0ae802f002a028469142cd80d60b346e683dd07be00bc055858501da03ac216801480d734741b982cd1b9a0f741e884cf066201ac500842d05560bac2c280ed01d50bae3828c0f0a2901ae68e82cd1b9a0a841b9802d20d607540e9843f064201ac175432199ba0da2175c11f07120a340f8905b05610b366e682bd81460dd421542b183b62dfa050c275037a150202ec42d07620edc075830106160c3c18382070012003c08d805d11a2313c65a82b11a56028421784e113ee062c15cc1cf0e75028612480a080bb326c004804100ba139c0be405d8012010464d8385057a0ae402e8ff485730cf41038f3f05721e2414682ac859307c428a42bd9dfe145215cc0110012003c1f88cba851b0a3435e42b18e8a0fc42c542858c5a01fa12dc0291ca1027604e825b14490a0e01681d484af005c0b340fd863603f2115c0171125089e2e68a508437037c1748cbf127a17bc221407989a63ed4125842300f1080600b825683f30eac36841f786361d3a032c4ad00c907a612682b883c712bc72941b184921b320bcc00f09ed05260a4817882cf00dc46f40ab87a202aa083c51f092e0d5a05dc4231e36092c26183d102ea33cc02c874b020e02ec1448736828b108478d81c51d6103fe494826b14ad02a605488bd036202040a288c101fe1edc0b381e883631edc05488bd07ae154c434418f9f6e3b24208808081ff07dc0f181f703f2136c30685ad01fe001c3ae88691c6628fc45640ff83f207dc07f88bb015222f43db875d09b618342eb804f14b6119c0c789ff03621ffc30c8c2283f303fc45d81f90032230a0fcc50f03ef07dc4628145118202a445e87b70eba21a402888bb0b2a02041eb83ad0a3a415410582091f9d07de462814511821edc0fb80810eba01442ca88ba83ef05143db875d049e21a20f6c41f1fb507a664388ba828b1edc05488bd028a419c43441458102144c4618145000e124c0f44145828a07a645d8ebf0eb9051628988c3015222f4012875c81ff02a445e8c870f6d02a61fb80a9118a03fc4618eed0c1630ac0a288531d92112c08c87b700a609dc7c0414587ee03fc05488c31dda18342f288c5028a02040f48c2f089604643db8203037a16dc67a8d191176128424d8c350282074c3ae80df00aa28020a2c3cd08aa10cc61781b31aaa046207fc0a9118a0fdc28988c1028a385473d8853023207a410180811ede17942fa827b01fd05160a28dcf1175051631385210c46179405488c50a26230422883f70f6e07b404083cd0866051407f41ed82ea1eda0f4c7b704d21c1c43440a98152144446040a990d21edc05488bb03da21f40f485510f6d07b61e383171bfa3f742ee85d7089611342d185f5010211f40de81eb088a1e7416381df80960baa054c0a910fa077c0f140a98f6e)) (q (ReplayFast.packedGroup 6 0x2ce0458513028e03c40678132811701ac69480170256143c035808b016621d2045c2db1972022a059c12b00d6144c02480430afe199c059813915d102ce289812b0a1e199c054806b02ba0c1c1cc82d70a1e144c2bf815d01c2010c334844f15de0eac32f84c106aa02ca0aec0450086240416d8309157221d43338139889e19a2095c50f0a2601ac08c81390cd2197448082df025504e628981190272424c035804900860574250839707322b942aa844115c20c0c57181811fda04745598abb06a614b20c0c04300920954569415d80d6060c0ae82df08810576021804707ae18e40c681d303a205742dd8acd03020fe455f418d8092010c21f8ae709ca2b4a0c1c0490086011c16f8ac70876102a0a8c06b1dd1053e00b863c80d7143c03540999a32082c063406b8a2601aa049c0450092010c34886770cfa0e4c2e185a105dd01ae049805b00d602640ad815102320124021814f0b36060a0adc04500921a743488677026633ac63d859b1d3219f20a8c09300d6026402a805b008a0124023815b0d12063434a81531a2e0ebc0a885ea831b34640fe80a882b7032c68c81bd0946082c35a40cb8092056c3368dc70ce5026602280490d321aa434786691a0a0e9c2e185c50bc618a4733865b040637ac1338d1904d2072c6f084491fde18e2035c09300b60264065806b0cea1aa418a818d04d209ac32d8deb0cd106360658055008a01245aa8b51031a09d2035c05500b601ac02d8193063219720c9c045169a13945ad40cb85ea3862035c57713f221bc7f183a300d60cfc78f8b170ca6012402380cb0ce6195425b826b1cfd032e67580cb0b363a7432c40998126015404c8119031b0c1c4fc409987420d0419f806b0231024e28785130132024c071811901c20634071805b0271063602a8cbf0882111c0dd830f0b69024e289850f00b6012402180930232053c2cd866903070bb432e414f8cc216f402280491a0a19aa049c0990a26143c02a805b01be053c04983a3077231ec0a980f102aa056c352868f1eee19ea0adc0450092010c17680cb0b362bd43464155808a012402186a90d2219f41768cef1afd054e02286710d2a1a6434e8d570d11053e65f905481270264289850f008a0124023814f0d2a1a6434e86891a2e113c2f5809302a3171433f839318f6001a0a7c05b008a012402180f1029e130463d81510d521a4433e82ed19de0e4a0a8c1510d1a032c347415180aa012402383a71772097c12e81b90be23a420a7c13302a2033c123864e8267011402480430d521a4434382ed19de32b204cc5130a1e016c183814f039602640a380f102660a5c1718011052a03bc78f84b9090a194c067c0cf02a3012402182ed0196166c2de8682819f0114347865b019e1a12099c0f101c604ca04cc14f0396207402d80990cc6072c0a886170c7105460a081510cb9026604c80df0a6d05460248043078e36fa0a7c14f0d72015402d881d19e606ec14484e31ca20aa20a7c50f0a26016c0a380f10266038c64841478092011c34a86990d3a345c2f186271f6e046432b80e30986080c397413981e204ce334812b8cce032c33540f1809219d433b86731b8e19b4071865c8197012402180471a220bb2026c0170ca1012e21c804d01960c5402584da81970f8c02980f1003218847fa80cb023103c6099804d030612c421c831509ae012e30686150b2e17441788c690096044407d404d8872008400c804d0f8e1fd425884d70c2a17443ec80f1074639643f983a5074e1fc43fd8c710a221b141fd8d0081e3006402687c70fea12c426b860b1856315c73383fb0a221fea026c01900a60f8c7fa8621009a032e03386b91f9e41aa033c1bd142617bc222404d8872014c010804d09a6028403380550c3200a4017834d03aa03ec1c180cb05be33ec1da830b06021454244817c80cf134c010801907c6028402986211fea3c0465f8441089625242788951004210e402984d3004a424428a404d89420cdc19983350132154c30c80148043008462c80068043316400c812b062a136c6e880f10c1a184c30a834f0bae165c2c985d107960fb417882c118d2019c010804d0b1a0ada094c9d30252307a099c0170f6d04ae00b887681e3005c00c8053087202a430480f110c221e42bb887b13a6078c094c0d7058e054a078cf9909ae182c615805318b2222c431884d1e9a226c4ff851101e1045e00b8862821f07f41d640f180a6134c5038167063231642b3889303d630d40a08e3b10c503a623a8129077902ae46588a11122053c43f40a180ba003400b80cc801b0b3402e800d18f6014c638820115fa3ba40788cbd14f21c04636801e801b31ec638805d0402022428a8ebf026602ac0068289050e3ff4050847f008205f2055c2ab163204e4017906a8113043c074812b18e20224774813900b607240558818811304ac6388f7f028e04ac087805d01d2045c2638017027202ac5348f8d011208340a881bb039d051e095813398e203b2095c0e9041d045e00b815481d3043c2a8810f037a03a468c8265094628ba074c10f01d2128c2a940e981d2043c198873d1e0503a6087805d1a3a045c09588231fea03a2095c05d021e34741ba8117025606f42638d1902a609941828259180504ae7718d190416029a08bc3750aca0fa2087c50f01d70174029805d031a) (ReplayFast.packedGroup 6 0x5c09c40e98042005c3af8021002e31643ab402b802e033409f873a8043008407480530302045c28884d3005605741e883f51d06109c151829b0932140468a82f701f100ae01080e90302045c0b28017189a00ac0b4829b0042045c0c08c4d01d2059400b802b02d2014c1e88e910a0215ca010c0e9022e0594010818102ba057c7bd402181d2008408b8165002e05b43dc41818302060c0ae815f02d9060e0c0811701d214440b2805309a60a8c0f982d9001605fc2138b56830306040748053022e037c055815d18b617c412f8cd482bb03a4010811702ca05720c0c11701d200840b28053002e1ee40b6821b053606fc12e8e9082cb014c04cc1bd018e074c0ab8098818f015404cc09901be031a08bc3bf00c203a40108111802e21aa074c51101d204443828117002e1ec462c87b8822f03a47a981bf1eae037c10180ab07b235940b64111802e0444065801702c9044600b8861022e005c0c080a901d2316443584db0c2a17443098521002e21c481990690222112c7e38d81039603ea0c0c01702da05920b9c01710c103a6074815b80c20dfa074c0170a22059451f826f09b618542e886130a4218340ad80e9112e16b42eb8e331b9628ea074c0ab1a6a03a4003415b802e14440b28a3f04de136c30a85d10c26148430680ab02b600dc074c31b01d105964318c5910d5057600b87b8827f1c143a940ab827e12f405584a909b21324003802100a6131c00b888b112214440b381ff10ee057477e888c8157132409f8021098a131c00b816502e611c40c080ab118d060609f817302ca005c25484d90992014c05481ff002e131c705887882e704fc00b8511006d05c600b88ae82cb005c254813f09b218342d684c900a605742638e3318a222720aec49b093a37fc2828d12827f005c25e851102ce226426388a90152131409f8528809b32dc026415b944e1ebc0034155802e054a0a2c14502a710840a981f106021aba0a9c15302aa108475a82030e920f4c0f8815903aa00b43818d9b1a4505560a9851108423ad40f8908f02b2128424d83d303aa366c016837104ee3f2a0a9c42102a639d20a5cf170295054e28884a10b02144c1cd8ebf0ece054c032837a82a710841fe415187a206f469d8cc4829f005c4514147854605b2065c0cb0f5904e66438caa826709f4746401d803a14f2095c01d1b1104a600e853880c7007403140f18636209a070d0190a5103061d383af122502ce00b87b48117143c035407d86062f9a035c017117101960ac876a809b132c6fa4049802e22da023c1bd04223462022cdd31b3d010e3d7873f0b9633f200ec01d1db6005c31a814f008a16fc021801d002e02a4315800d0aee190c0948644808b011402685bf008e012400b808a8093010c1ff814e808f005c31f40458b2e02ca021c043003a117c76e8ce88087010c34f80450c76005c0288762808b0074021869f02da056431d4043803a3b74035801d00a6038431c804300fa33e41b286a2808701ac070863900ca0114060801d00a613340248043008e3c6420b812b040603c43978bbb15ce072c624412b8092011c2b78bbb020309d40b240f1879e105c02c8f19003a014c2668049008e080c6b088f720ea306c0988bba808b019400e805300d6038431c80450092011c35086750d5205b463e84370c1a12542df8c310cd21a3c1018d6120ea193a032c01d00a601ac0708639008a012407886a10d5231f430685bf0cd2080c032868f072634cc33d81730d090196032863281e30074029806b01c218e4024804702020f1424884d70c1a16fc09580f1089610d2095c04500921a8c33180010d160e4c69986791e8a1a02080c049008e10da078c345003903860248047020101ae07880e10c7201ac30685e50b2e0074023812b0e5218ec34a8ceb0c620144339412b8a22012402386a502030f3421b40f181c218e400e80470d3e1ca428886a081c301ac30680170c8e007402980e11eae007402982031ac20c9c2df8017008a012407883a3072e0e5432240f1803a014c2f280171d8e112c67c864c81c300740298049008e03846b08e830836057c0a681c517763c1429f40e18202007402982070092011c07082251d06106c62d8e4f051e2eea070c04708362eda065c0510ea5030600b86468167012402182ee81170114024808a812706f43b7408b8c820e4c322407d803a01240238ce680d7136c00e404d802e18d200ec01d002e18aa00ec04d002e18d40a7806b01f201ac0218047003a097456184e71591007631680df00d6022c287801d0086024c06080291dd20c1412a807c8127143c179801d80a20124021804705f62b1c48089c9037200741818adf15d20c0457284ef0d4e1a8c7798ce8811701ac024804302a202cc045824d15a5022e0358043009202cc0238ac7037206f4480801d15be022c04983a30a26143c1dc8153060231ec0788ae302aa0c64135865a812701ac02180490166011c56381b9037a240400e8adf0a1e2b940498c7b0a26032a049c0b30092010c0358ae5008e2b1c0dc81bd120200742878adf02a2022c28980cb09820ddc04980fb09de2ba4186836715a5032e045817102b6032c13586568167022c05981bd192102ce0a8808b00d62324070812b019e143c18382e3097202ca095c50f04ed03860218047049a2b0a067c3091f01)))) (q (q (q (ReplayFast.packedGroup 6 0xf8c00c82a6809f0a64386401989b618342eb8017009e0064034808901ab06f423185328113005c04487528033005c04480190ea600dc26d86130a4218342eb8069037a080c13383ff0e0a0ba41178c27001208741b183c507ce05040e781eb08ee14243b4408980d2134c04481b904ad0226034805b003215f417283e309a611c406a8021011206245df8383084e17fc2b880b10bbd03562388ef4819b0e6c0244069802e182400b87ad07c601a426d860d0bae03347008f44819b005c39d87ad0f6603347b48048819b005c3db804b0f5a03347ac89d2819b1f0c3d6804b0f6e136c10183a70c1a075c2eb849507c9031e46780a904d63aaa05ec0c720d502360468cfe80fb016c0de906b049e1582036c06d002e01a403e81590e75022e0ac806c80fb01a4036801702b2066c3d6406f8336064a036c05300da0124034816d0ed610e402880171c5e1ec2036c06907a21dac010816d0872014400b86f3064e0ce406d851909ad01a6025801710aa05a403580690a2201b40068c71105620e43c6888280db01ac00b806902d2144443581651ed220ac40888391f220122035c0170f72005c3af801710aa01a400680db002e014c03580170df901ae26b860b185621ac4508577119e01241d78c7880d3005c269802100a6224406687b910d615dc0348e2d009101a663e8936803b04bc0bf4011809201b478d806f01aa00441e880591e02102a008c06f01aa0f4437f8cf300b210a400780111a9a01f41cd839d1052052c10f808300d613b428884f90212132427e8325088605fc6c180030cca05f40a78cdf045201a40f3845d10e217b40b0801d044501ae03780d507a201f41cd8059001e052c03581010a2901f616f833a80df0f4402c8cf30eaa41440988461061e344a036c049190e0f4403e806f053a01640e08cf31e36316c0368425060a404467983d100b201f4037829d03823c6c62d806d0dea01ac28a406d9f0a039435b806c80fb0f4402c8cf305360b6c2128f1b1f261184504406f87a234ec2348d1480db180c7c9406b8a1e01ac28983d100b23c6c230817508160b8435f8f931e3e09da035c4bf159d01360268325196e1c6a033c0550f39012600b806b00da02f40248067115e12fc20c86ca80d722c403e806f00d501f603e889d0092144c45a81f7015101be287804880db02f403e889d009201bc428837901522234036808a817b02a403e806f10a2007c024850f020d01f6024808b0092019c457891f003e0124054811500ce22bc28988b5063601bc42884ed078617243da8c2b10ce3b240c780930d8501be0248513002e01bc03388af116a10a40248423049606a428788b108de11345f9406f802e01bc0408067115e01242118203040e081425283d10092130c1fa8fcf02b22512037c017116a0124037824d01520c6c03e83db0df2143c44e888d1a1e01aa03ec0170092019c21188ae80df005c03388af0092108c00b808100ce22bc1e880490986129c1fa806f0986373455b807880df019c457818d1a3e01443da4067802e019c42880490a1e01ac28988b500de112c228844f116207b4040406f80ce21440248513116a0f8c03e88b1083e02a46ed888d0df201ba03ec0490a2622d403e850f00d60f1c05e816b04f61dc205ec06710a2012428988b50496143c03587130092130c05e407d80ce21440248513116a092c261850f00d601f445884b308a211dc2fb85f30ba630ac0da8d8502d602f61348e5710cd01f60248513116a143c035817b083e01f4225844f1fb2020203ec0490a2622d4054841f04960c6c03e8bf280cf005c3da801710ce043c00b88b50092143c035826b096e0864033887b017a06f40548319075a128c67a905508960b1c76484790c4607ac2cb81df03a102f600b806710f6043c45a80490a1e01ac04083c9089e3f72033c1710412082c0c6810f002e22d4024850f00d609ac25b821902ae165404080bd00cd05c60c6810f002e22d410c80490a1e01ac2ca83ad0101055e00b81570a3a13cc040410780d609ac44e8791020d05562278080821f144c024406f883e092c037803a816701548354049809201ac2888198809305c40aa80490166014c276810f002e208c433410f915e043c4b9417182aa06640c68ebf103d0556024804b0167005c4338199034202cc214815502e106ee02d876c82e305c40598e07009106860598429031a01fc3ef40b3834202ca02bc05705f506e602d8ea2834b0cb474641a1802e219c0408199042e06320ccc049031a02cc03080490332136c30685d7002e02046e588ae8333005c45a8049034a31f43058c2b002e02cc0d08851102a3854225819910cd068605980170341069600b806b0f6a005c0c6809910cd06860c6824f10cd066e14e829f0716316a0cccfc11161064e1e88d8110310386225845101c1063600b875a8307005c1c4814109b618342eb873b0ebe30d46bb876120ce1d8a0c0c017119d05a610c843882bb005c3af41478b2a01fa022c0451b19010e1d3804281bf0e9c19585d880ab01541018d190aa6037c65f413f81e202a2074c44f01d1045e182855507ae0c7a074c5e70c4a1b22055c0170057208c0a240218a22008400b8765005602ac01080170ec61d4c16887608057134c010802a815702ac074811708ce34541828ee08273057c0a3411781d2) (ReplayFast.packedGroup 6 0x340b3806100020094030400d80c200bc01e800d00320184012845f028e00da017c06508e2003400c8025005e01b2006c04502ce321c006404581560182006c06100a600f4238809300de117c1e6845100ca00340348381009201142d886271d9a0e8c02e8c510095017667d82c7062e10c2022c5e10209003622f804500920034054404580de0ce402282c7100600da022cc070746342c01b400d806e011422f805100ca0c64417804b001a01a411f81ef1ee101167b98065008a014e0288036808b011402583a71bda0062022c31b01fa01a402e852f00a5000601b8511007a0004054805f0096306c5088049008a099413080d70406209402940458002306c50880490a22017c02582850152117c0a98019079200f40d9804500a612dc13580df044207d406b9048808b000460d8a110092144402f804b0152117c0a98019079200f46f581bb01ae01140324025804a059c00080cf1425009601b80250a8a019a012c025013200f2012c623037a0224764802500a5019e03380490bae16fc045803d1d4201a4006804b1d7602a2045c823003227fc05e8fa100dd01b618b803d1b4e17cc61580d908be01b41348ec900c21c1c029406d862e3f74248881a80cf15dc03340558666161a015c01700d50006288802b0002005c02f40018056028400085111d0201bc715820304ce208c06b8019078e0154835814108c6111416382df009201b41c88e550b81015606a8e2b00aa3c34121402b80023974288801700560004134808b012210840a84091807a3a04037801902820f1c05483eb006e17542bb8c2b08920122045c017006e000404580e3036d022e01580170282117c0a980190092022c06b804b00ca0cac400408b800206da015c017000200dc6d8848d0115000600b8037002e000412e802b01ee019a000c1bd02a61444000402b83e2047401582491c5500ae0158081802e0182015c02b00cf005c01b402b8a2209dc033808118da1444015808b00030004153408b9816306c52a40818236047c2888c6d00560c0c19182fd054e00040de844480bf00dc000c00d00be016c03080010772160435980e7009d017e0308065001a022c040845f028a00641e48f6900d2117c024806d065e0b2c66681f500bd022e030814508be00641e4808b001a080c7b4806d00bf012422f805f007a01942e185c5096a0b2c2f1862909ea356421b408b801a01a200cc0190169022600c80e08103006404e405f8032017a037c0190a5101b600c827880d700643e04069803222a2032c019110d018600c887280a7006442e404b8032226201ec01911c500de00c8766805f0064471815502cd008612e8274803300bc010801700321d7c032873a80630ccc024402f805e008401b8061006100de01e802f004201b4012801700321ee4010806d005e0094018c06f0ed500be0ad8021005e0ccc00b80191cc621aa017c02100da005c01780610ed605340af8c23006200dc3d680478406129a01bc02f00c2008403684db0c1630ac30685e5002e127c26484cd0f761eb43e18f6f0f7900c6010876b00c2005c09a402f80920064010806d09b6005c3dc886b001a080c4508557005e035c7ab8180805f008400c80170f72003445089d31175009610b824e8043009400b80190ebe009400b8753004a00bc26d860b185618342f2808b190e008400b8823040602047b78760805f00940fd4021804213ec012c021004a00c400b80610f85009600b803100c21ec40188017004a00dc0548c7d0c1a16b42d48049008e0e8c0178f61010100be1e881390b6a0534017816c808f005c01b80a90956322a01ec019022100c600c801710d6009401080170032060401887b9049e01aa018c017006e094c0404025802e008405480191d7e15ac0c0886b18fa183430586150bca30ac2e88031132605e401e8081004a014c43f82031b32323402481f9118e118443785b9114100f600c80170aee085c02480c710a900c600b80190f7100be719834700920c9c379402580320004029804909b6080c0dd860d0c1e0b1c60d87af1e4229bc4f24019809601a41c68019071200f405984db0c26148430685970bae005c017808907ca37f41e2886d0a1a0094438402f8202006404484d300d20284017803100a6136c101860d0c26183c2eb85bf008e35dc0748141071208544448f57147e035c0248a1508963b1c1d18c7310f1011e00c808909a601a40508031134e12bc02982031afa050410a80808063134c034802f08e2012c3828514805f00bc00b80190a2200c2017c02f0032036a017c02f0232006404484d300d202844a48c7d0c2a17440d2402f803202242698069014200bc63e86150ba2011c4d489bd0266041a023c05318fa182c615860d0bca13b400c808907c6134c03480a10122042430f80470746323467d8183004a18da084c0190112134c03480a100a602441018c7d0c1630ac30685e50b7e175c1348deb04c2035c0d981091aee323475c814109de0e2401280e3029e31cc0244109934e26ec65680491a4e1e0a048c3070121011e4d38525137500be00c808909a601a4050804b0e0e09a430f8c2f08961ffc01780491d3e203a017c2031ed2011c0178388820f26a429289bc820300640b940e9895603a2018c03110c100f626d860d0bae0f9424880170079036e00b88888113)) (q (ReplayFast.packedGroup 6 0x3ac0258057177e05dc102800304720c0c0188dfb04d204d453a88aa80af005c025801901aa009417f8bd7056a222a025c093003203540128301020a053c0258007135a27b2025c025020a053c00c80d501260c04018813517d1009600b80a9004a01ac082822b0096009402280b50022041400c80d5064a002c5b7811500aa1cac3d281b100ad015669a82811b8500960128055009500960228093004a02f403580b50022006406a832500162dbc08a87a70e6204cc02bc0a3101a0bfc1b64055804a00640498055017a37f42ee85d70ba217d42fe83c080ab024c0358105016a006406a83a31b5637f422585dd0b66141c17f80611dca38cc220864a804b00640258017004a02a2025c0b5008a006406a800b16de0c9417f82f90096028c07d82ae804b03a43a683a3074e0094795806080970c041b74045812609dc0058b6f04fa2f3a016c2b517ad006600b80a9012602d400b831b11c20c6c05a8019005a09ac03d403581fe0c6c536826b127500b6049801904ee2f3a00cc109020a00640228191000600d4075802d169200fc0ce81a3002202d410c83130016024c3e78b6f00ea2f1c5c7845903b2027c237856d028632fc0948ad702061ae40cf8be8808b044c3e78bd6805b006400b807880330044189800b00d6326c08c9039054e00640898045005a18045eb40458626004464d800b023201ac81c82a70032044c17d830517ad00660148cbd0e81002e0828093012e011408e80570016044c5eb871d0f9d002e0088097001602d402281050126015c03f9039196a046c08e80eb01aa0c0418182fd011e0064025820300fa17c41f0810700a9012e008800b008a03ac08d807f01aa0c0418182fd011e006417c8cb500a603e200cc0cd0096128425284410031023e06a82fd0602046c00b808f00961eb2047c093012e011402b807f002e035417c811b023a03e406b81070f6e3bc43d9407f80160044153405781d6064446c80b6808b0474058811b012609dc0058011020a2f3c81c82a702fe000c0f2804500fe02fc551808f01aa044c5eb830500ae1802047c00b00220a9c18082f917d2023c56b407f81d20d3c005809700222cdc0b78123171e35cc1b5812c808b024c13b8bcf020a0044005903902fe000c0f28035196a0474058811b0f9e02bc5eb8b37131a094408580050f2e160c094804504da0c746b8830301a9002e05d8097016a002c08d834d00fe0354089819111b20d2203fc4a106060bf4192844105422ef417c817714e60cdc19a838f00fd002e06d800b01a60472005c09304ee02ec082806b04b6046c0058251179d02ee08280bb17ad036e0358ff881a302a418d88d281830ea403f40b7847a08dc1018274812f047407e80e480d30c0417e80cc802704d46394011827202ac04b806901ca127c00980db04c6357c0828f1b02fe126c08f80b501260c0c0f9846f06120c3c3e680d10022025c6af80e5093601646ee813d012e024c4c68c17016e0304481413981b602ac07280130936016408f8f1b0272046c03f84651d2104e6055809700d2039424f801301b6098c6af8f1b020a05fc24d811f016a07cc06887cc81b7024c0348276802702ac072849b023e0efa005c0130016036a09ac3a5075e02f2099d039026302ac0a688a480bb02ac16a400180ba0002034c069000104be0e1800080f301e4000400d801a000208fc13b000104660f48000812f025c000411185220002087c175000104267da8000820f29f40004105987e0002080ced5000103f626e800081ef0ddc00040ef89ca0002075c4c3000103a6260800081cf12fc00040e589d60002071c4e7000103861bc800081973adc06540df84aa000206dc4990509036600b80a881ab00045f184e317cd033e2718000818f0c6c4e74031860200c205ec017118902ee03587ce816b144c000404987460e9c02440b3896612d40a74045860e10f40178263094a0112055c4230001029e1628d350b2102861d38024813b0c6c3a64099800213041d183a706e20c1406640938a1e0002018c2fd0061024601782628117005c4694089800212fc20c8ca881031c444b0825118c9017e20f80008057017c000c02b00020202018c0310199006600c8cc680bb0934058851301122f6c02e832505ca0be42ef4089849a0f6c37c830505fe0a1c3e7808905f600b40d48600811333247f782a680bb0174553406f8946127c206830d1c9d01b63878085014d0126017804880d731ec050801718f601aa034c4231f69019e06b8ef1005d015602a84a6802b00541458a008003005c000404b805e012a032c02f01f1018601280cc80bf144c192405d857e2f9a02ac3870685014e1c380ee80930e74024404b873e0122022c3a1009100f61698048806f0394024402f81c60122012c339009100660058162801b144c05d4001806e0004006802f00aa012c012845f00a2148c00c8ce300d100be01b8049005e012c195800d004a117c0288da3003100be006829f000214440b380a9063600940758069074a0ef42e585d708be372c00c400d804a117c000851102ce01940548319001a0124165802f01d63dc4034402f80ca117c0248f7700950036000800d0a4600da006c00d00d202a403280010a22059c0178ecb009500be7b48036801b0004032802508be0b1c1658049006e28442818e608003) (ReplayFast.packedGroup 6 0x1c0588219001e2aa45e48bf11722031459e8b150576153428d809f000606445f9400f801a002c0038005001e2a940d38a970022030c1188a8904fe2a6a008c00b000e03840588a81021a00cc0ee800504321f3c1538a9d06a6026c2a48ddf025229dc17c8076801f003400280eb0016001c070803f001e005400e8011000e002c01f80c5000a03ac05a8021022e009406a832505ea15c471f84ff19a632043bb40258626008400280eb04ea08ec18882dd1901008600280eb1ce208f461e8236803b003c00cc1cf002b001c00580c9007e031464f8015000e002c064803f002e1eb42cf80c0802b00140758019026e30dc6ea82030b3e005200cc00501d63e2c1a480471ff5003e003800d001e0754005803f018a00140758019186e41bc5a4841480330014075800b01c200461018cc6801f001c00580c901f6005c0e6873a801b0014075800b000e038400b80ab00023f94062803f01920fd411d8f33182a023413a80210b3e0ae2004c0170ec1001e0058007016a00341be8009063608d406a4009801202d400782b50115003e006800f00160df400380b5000a03ac14f802b01aa0454492820320f204745b5400f80160df400380b5053e0092006c00b06fa001c0068007016a0044055812e8013001c0048017113d002600b88ab029e02d40278009022a003c006846f1436115408e8b74801b001405580eb001600346798203156d003e18d845101aa04741818b748013053c05a87190636114406a830301562fca003c005002e00ea002c0b50016033c002800b000e03dc049800915fa3dfc00c4007805a003c00e8029035e001c0f94029800a002c01480e1196a02ba007c005015e00140058029001e039c0708085010e129c1e78cb4801f0014057800f02fd00b600280af0156002c01480e1196900a60568004803b004c04980050016031457e88d9197a03cc00480188027033c005400980da09ca003c1591d0602ac2e74005805a0014017802d00120c14003830d1a2a05641bf4009805a02ac00280070e360222002c009000a0d3c3e7400580260074005802d000e057c61d8185032a02c40ac80090156000c01480d5006a00dc01e82b517a62ccc2098005025500f605a801701a100de0498276806b024c13b802d000e00740c280ab012602d401b830f0cca00d45e94037805a02ac5f74029802e0bf41818d1519550076016800702b202ac05a801c802700b40038159015602d400e8027000f00b40558e831e36012401680ab07ea3a0c78d870b00521284004834f0f9e02d40498cf308de023406b8007062609dc180806902fe04d47788359176a24a2003c093016a005c06a8007118a0c6c4704007801600b474180ab1e361c2c1fa8029093602d47f280e1199e023406b8cff094200241a78093096a0104028800718a216ac61585bd002600dc01e80cd0746020427a4041805a02ac679837e800f001c3c281f70f0d00760f98292801300b405580091d06039c05a801d053e32a40128b3b16260614093401d805a002405a8017003a407c06a802f85fe0c0c080401d805a02ac1e78e83029a016407380b5002e013414d80ca801300b4004814f0096056400b87ba80130074021802d0156024c05a800b00d603dc098804500ba0024017804b008238f40f981ae809700b4055806b0262002c07b804982fe292a017c02d01560564020870a803b00b405a800b002e010c07b801d00621efc01780a8803b00b405580b508a204bc087801d03e61f32021c02d016a005c44f87b30eb200be028804a805b002c00b802f008600b407b80b50092053c45388a1024201c2024c043016a0124017800b005a03dc059801701520eac02a82b518c9015600b80d11a1d012605a80430092001c017800b005a03dc00b888b045607dc44b402d802e007c00b80a900ae010c02a80b5005e005c016807b013a215a02bc055008612dc13580d9022a00b436b40558092013e1be800a8093012400580e100450126024800b01c20472024ca790016038465840438126010a022c0bd064a031c06a40438086002c00b88cf10be011400f80e101ee226c23d88aa808b0f1c05e800b002e02c408a8045115601ac37b88e106360f942ce8d00808b02c404a811d1641010e01780170126235a00cc093002e00645e94031802e1d92017c0d9012602d400b804b008a0c6c017873b0ea61d443b48563096e1d8c1358244805f017c07380170062017c04980d9008a0c6c13b8017005e21d41618bd2805f002c05a804b1d2e024c00b802f00ce03b408880f71116010c4554045816a03640258093002e1d9403d88710f7e238425b826b0292011418982771d0e37e404884a50091011600b87bf0eca016c4388a55009e0b1c02288968097005c19280f101a90116756806480632b3c655402d81420262012c00b01c20c9429a80d48023004405e40198ed209ac3a84011844e11442a5400b8016024c00c80d5016a0094180810505fe005c0088bd717d200b453682b5144500b61d588a68023002c00c80d5020a009417f80b514a600b4505400b8126006406a802506020044082800b002e00c4022814f16de2fa402583ab0151012e02a8a64808b006406a802505fe012c01680448097006406a845106062fb2022c093002e22aa018c045016a006406a8325002e0094049830105fe))) (q (q (ReplayFast.packedGroup 4 0xd8407b8017023a2a0c00f40078006003415f80d5001e004405c80070016001401582f905e62a0c1af80a501f601845858b111ffe2be2008c0070016033c5b9400f8006002c07b8022801b002c0678bda800f002c07b811c800700140058007000600e40144003800a002c0038029000e002c00280eb01c2031401f800304ea080c11e818b030a003466340038016001c00180c5007e0014075830f060e0c04070823b1f7a04941018c81031606447f282a71c7e0bec01080188007002c0038003001e2a9400880c3002e0c0c4d780a88023002c1868005153a000405580b508de10a407080b104322a0408683530136053c2a382b30b320c2454f861b059d003e00280eb000e002c062800f032202da007c00700160314007800501d602d423780e1002e33cc18180d5061200441018b67027d00460058007000a03ac06283090192005c30884ff0476033410380530029003e00280eb016a11bc092818506123e2c1a4903f04e9000e00280eb0016001c0078003018a04940c28f8b06920072001c00f000a001c0008aa5155202ac0c38197152e0044002800303b22a94005821901862a24039810300c61f3c00d400f800a002c003800f004a00a60678000804b0014075800b000e03140c580b6803b011c13a401581ea1d4a007c0050016) (ReplayFast.packedGroup 3 0xc0bd800900be001c0d69035016a002c13a8233045a3c4c1eb81c701060d540f9400b800a03ac0058237047232545ac89b480130014005872506ba0d22000c05f0001001e001800b000e06ac062800502f63ef47978274800f000c004815d000600240038313001a00e400b80a70ead0036002800b002e01ac070803a800f02d401880d5002e001a004ce83030a0222003c31b0eb9000e005800301ee00240138007001900260038009001b004c55340098016000c07b800d1496002c00180f7197a02ac66180fb001202d401880170ebe02a43bc831b1b5500360c5800b000603dc65e801701b9001e0058003000e)) (q (ReplayFast.packedGroup 1 0x5c00f8017016204740548115000a2e02000c0ef0001001607180008007037c000c093000a000c0038001000600140bd805f001201bc3674009800a) (ReplayFast.packedGroup 0 0x10006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25649 : (runProg 6 (evenMask 217) (s25649,get4 s25649 0) p25649).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h44 h52 h64 h74 h84 h96 h98 h100 h103 h112 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s25649 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5270 u22 22) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u121 Z1271 121),Z5794,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2642,(R Z7823 u44 44),Z2642,Z2642⟩,Z3835⟩,⟨⟨(R u1 Z404 1),(R Z5368 u26 26),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z6754 u28 28),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,Z2910,Z4599⟩,⟨⟨(R u7 Z713 7),Z5462,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u103 (R u71 Z2012 71) 103),(R (R Z7091 u44 44) u74 74),(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,(R u128 Z3246 128),(R Z4824 u29 29)⟩,⟨⟨(R u84 Z997 84),(R (R Z5570 u29 29) u112 112),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z2292 u100 100),(R (R Z7484 u44 44) u52 52),(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3575,(R (R Z4978 u14 14) u29 29)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5287 u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1364 u28 28),Z5814,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u84 Z2705 84),Z3881⟩,⟨⟨Z523,(R Z5384 u26 26),Z523,Z523⟩,⟨(R u98 Z1756 98),(R Z6843 u28 28),(R u98 Z1756 98),(R u98 Z1756 98)⟩,(R u121 Z2961 121),Z4683⟩,⟨⟨Z811,Z5485,Z811,Z811⟩,⟨(R Z2054 u39 39),(R Z7192 u28 28),(R Z2054 u39 39),(R Z2054 u39 39)⟩,Z3335,Z4881⟩,⟨⟨(R u84 Z1014 84),Z5717,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7591 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3675,(R (R Z5040 u14 14) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R Z5308 u22 22),(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨Z1393,Z5835,Z1393,Z1393⟩,(R (R Z2766 u118 118) u125 125),(R Z4275 u26 26)⟩,⟨⟨Z578,(R (R Z5400 u26 26) u112 112),Z578,Z578⟩,⟨(R (R (R u36 (R Z1839 u34 34) 36) u44 44) u52 52),(R Z6961 u28 28),(R (R (R u36 (R Z1839 u34 34) 36) u44 44) u52 52),(R (R (R u36 (R Z1839 u34 34) 36) u44 44) u52 52)⟩,(R u121 Z3047 121),(R (R Z4768 u22 22) u26 26)⟩,⟨⟨Z864,Z5505,Z864,Z864⟩,⟨(R u121 Z2128 121),(R Z7283 u44 44),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3413,(R (R Z4927 u14 14) u22 22)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z5737 u112 112),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7686,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3737,(R (R Z5206 u22 22) u26 26)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5329 u26 26) u29 29),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5851 u112 112),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2853,(R Z4391 u29 29)⟩,⟨⟨Z632,(R Z5416 u26 26),Z632,Z632⟩,⟨Z1914,Z7016,Z1914,Z1914⟩,Z3107,(R Z4790 u26 26)⟩,⟨⟨Z907,(R Z5550 u29 29),Z907,Z907⟩,⟨Z2224,(R Z7413 u28 28),Z2224,Z2224⟩,Z3488,(R (R Z4947 u14 14) u26 26)⟩,⟨⟨(R u7 Z1143 7),Z5774,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2556,(R (R Z7755 u28 28) u44 44),Z2556,Z2556⟩,Z3789,(R (R (R Z5228 u22 22) u29 29) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5274 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1279 121),(R Z5798 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2652,(R Z7830 u52 52),Z2652,Z2652⟩,Z3854⟩,⟨⟨(R u65 Z430 65),(R Z5372 u26 26),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z6783 u28 28),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,(R u128 Z2922 128),(R Z4623 u112 112)⟩,⟨⟨(R u7 Z720 7),Z5468,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u103 (R u71 Z2019 71) 103),(R (R Z7130 u28 28) u74 74),(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,Z3256,Z4857⟩,⟨⟨(R u84 Z1001 84),(R Z5574 u29 29),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2306,(R Z7508 u44 44),Z2306,Z2306⟩,Z3620,(R (R Z5022 u14 14) u112 112)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z5291 u22 22),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1373,(R Z5818 u112 112),Z1373,Z1373⟩,Z2719,Z3885⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R Z5388 u26 26),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R (R u98 Z1760 98) u100 100),(R Z6847 u28 28),(R (R u98 Z1760 98) u100 100),(R (R u98 Z1760 98) u100 100)⟩,Z3018,Z4727⟩,⟨⟨(R u1 Z823 1),(R Z5489 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u57 Z2086 57),(R Z7211 u44 44),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3352,(R Z4888 u112 112)⟩,⟨⟨(R u84 Z1018 84),Z5722,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2405,(R (R Z7595 u28 28) u52 52),Z2405,Z2405⟩,Z3696,(R Z5050 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5313 u26 26) u29 29),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1428 84),(R Z5839 u112 112),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R Z2771 u125 125),(R Z4295 u26 26)⟩,⟨⟨Z590,(R Z5404 u26 26),Z590,Z590⟩,⟨Z1877,(R Z6978 u44 44),Z1877,Z1877⟩,(R u121 Z3057 121),(R Z4775 u22 22)⟩,⟨⟨(R u84 Z891 84),(R Z5533 u29 29),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),Z7340,(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58)⟩,Z3425,(R (R Z4932 u14 14) u22 22)⟩,⟨⟨Z1105,Z5748,Z1105,Z1105⟩,⟨(R u57 Z2512 57),(R Z7696 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3758,(R Z5212 u22 22)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R (R Z5333 u26 26) u29 29) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1553,Z5864,Z1553,Z1553⟩,(R u103 Z2863 103),(R Z4411 u29 29)⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5423 u29 29),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),Z7026,(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,Z3117,(R Z4794 u26 26)⟩,⟨⟨Z915,(R Z5554 u29 29),Z915,Z915⟩,⟨Z2237,(R Z7440 u44 44),Z2237,Z2237⟩,Z3498,(R (R Z4951 u14 14) u26 26)⟩,⟨⟨(R u7 Z1149 7),Z5780,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2584 u34 34) u52 52) u58 58),(R (R Z7763 u28 28) u44 44),(R (R (R Z2584 u34 34) u52 52) u58 58),(R (R (R Z2584 u34 34) u52 52) u58 58)⟩,Z3806,(R (R Z5232 u22 22) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5279 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),Z5804,(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨Z2663,(R Z7843 u44 44),Z2663,Z2663⟩,Z3861⟩,⟨⟨(R Z462 u14 14),(R Z5376 u26 26),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u65 Z1700 65),(R Z6802 u44 44),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2939 57),Z4647⟩,⟨⟨Z758,Z5473,Z758,Z758⟩,⟨(R u103 Z2024 103),(R (R Z7134 u28 28) u74 74),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u128 (R u126 Z3292 126) 128),Z4865⟩,⟨⟨(R u84 Z1006 84),(R Z5579 u29 29),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7530 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3653,(R Z5027 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5295 u22 22) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1384,(R Z5822 u112 112),Z1384,Z1384⟩,(R (R Z2740 u54 54) u61 61),(R Z4107 u14 14)⟩,⟨⟨Z546,(R Z5392 u26 26),Z546,Z546⟩,⟨Z1765,(R Z6880 u44 44),Z1765,Z1765⟩,(R u57 Z3022 57),(R Z4740 u14 14)⟩,⟨⟨(R u65 Z843 65),Z5494,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u121 Z2112 121),(R Z7244 u44 44),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3375,Z4893⟩,⟨⟨(R u84 Z1022 84),Z5728,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u103 Z2438 103),(R (R Z7628 u44 44) u52 52),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3712,(R (R Z5198 u22 22) u26 26)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z5319 u26 26),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u84 Z1435 84),(R Z5843 u112 112),(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2830,(R Z4307 u26 26)⟩,⟨⟨(R Z595 u74 74),(R Z5408 u26 26),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R Z1897 u39 39),(R Z6994 u28 28),(R Z1897 u39 39),(R Z1897 u39 39)⟩,Z3069,(R Z4780 u22 22)⟩,⟨⟨Z897,(R Z5537 u29 29),Z897,Z897⟩,⟨Z2204,Z7365,Z2204,Z2204⟩,Z3437,(R (R Z4937 u14 14) u26 26)⟩,⟨⟨(R (R Z1126 u94 94) u118 118),Z5752,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2538 121),(R Z7738 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3762,(R Z5216 u22 22)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R Z5337 u26 26) u29 29),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z5869,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,Z2878,(R Z4527 u112 112)⟩,⟨⟨Z680,(R Z5427 u29 29),Z680,Z680⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R Z7043 u28 28) u74 74),(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,(R (R Z3232 u61 61) u64 64),(R Z4798 u26 26)⟩,⟨⟨(R Z940 u20 20),(R Z5558 u29 29),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2241,(R Z7450 u28 28),Z2241,Z2241⟩,Z3505,(R Z4963 u14 14)⟩,⟨⟨(R u84 Z1221 84),Z5785,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u98 Z2596 98),(R Z7767 u28 28),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3825,(R Z5259 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5283 u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1341,Z5810,Z1341,Z1341⟩,⟨Z2694,(R (R Z7851 u44 44) u52 52),Z2694,Z2694⟩,Z3866⟩,⟨⟨Z515,(R Z5380 u26 26),Z515,Z515⟩,⟨(R u98 Z1743 98),(R Z6835 u44 44),(R u98 Z1743 98),(R u98 Z1743 98)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4663 u112 112)⟩,⟨⟨(R Z780 u14 14),Z5477,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z2044,(R Z7164 u74 74),Z2044,Z2044⟩,Z3323,Z4873⟩,⟨⟨(R u84 Z1010 84),(R Z5583 u29 29),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2339,(R Z7578 u28 28),Z2339,Z2339⟩,Z3663,(R (R Z5036 u14 14) u112 112)⟩⟩,⟨⟨⟨Z141,(R Z5300 u22 22),Z141,Z141⟩,⟨Z1389,Z5831,Z1389,Z1389⟩,Z2757,(R Z4235 u22 22)⟩,⟨⟨Z557,(R Z5396 u26 26),Z557,Z557⟩,⟨Z1805,Z6931,Z1805,Z1805⟩,(R u57 Z3032 57),(R Z4747 u14 14)⟩,⟨⟨(R u65 Z851 65),Z5499,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 Z2121 121),(R Z7254 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3385,Z4903⟩,⟨⟨Z1054,(R Z5732 u112 112),Z1054,Z1054⟩,⟨(R (R Z2450 u79 79) u112 112),Z7675,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,Z3719,(R (R Z5202 u22 22) u26 26)⟩⟩,⟨⟨⟨Z292,(R Z5323 u26 26),Z292,Z292⟩,⟨Z1484,(R Z5847 u112 112),Z1484,Z1484⟩,(R Z2848 u39 39),Z4355⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z5412 u26 26),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1903,(R Z6998 u28 28),Z1903,Z1903⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4784 u26 26)⟩,⟨⟨(R u84 Z903 84),(R Z5541 u29 29),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z2213 u44 44),Z7389,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3469,(R (R Z4943 u14 14) u26 26)⟩,⟨⟨(R u7 Z1135 7),Z5757,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2547 121),(R Z7751 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3778,(R (R Z5224 u22 22) u29 29)⟩⟩,⟨⟨⟨Z387,(R Z5364 u26 26),Z387,Z387⟩,⟨(R (R Z1605 u79 79) u87 87),(R (R Z6738 u28 28) u74 74),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,(R (R Z2902 u54 54) u64 64),Z4567⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z5458,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R u98 Z1963 98),(R (R Z7058 u28 28) u74 74),(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u128 Z3242 128),(R Z4817 u29 29)⟩,⟨⟨(R u84 Z947 84),(R Z5565 u29 29),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2284,(R Z7472 u52 52),Z2284,Z2284⟩,Z3546,(R (R Z4973 u14 14) u29 29)⟩,⟨⟨(R (R Z1256 u26 26) u29 29),Z5790,(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨Z2632,(R Z7789 u52 52),Z2632,Z2632⟩,Z3829,(R Z5266 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5271 u22 22),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u121 Z1274 121),Z5795,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2643,Z7826,Z2643,Z2643⟩,Z3837⟩,⟨⟨(R u65 Z424 65),(R Z5369 u26 26),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z6759,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,(R u128 Z2912 128),Z4607⟩,⟨⟨(R u7 Z714 7),Z5463,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u103 (R u71 Z2013 71) 103),(R (R Z7097 u28 28) u74 74),(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,(R u128 Z3247 128),(R Z4825 u29 29)⟩,⟨⟨(R u84 Z998 84),(R (R Z5571 u29 29) u112 112),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z2293 u100 100) u112 112),(R Z7485 u44 44),(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,Z3609,(R Z5008 u14 14)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5288 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1368,Z5815,Z1368,Z1368⟩,(R u84 Z2707 84),Z3882⟩,⟨⟨Z529,(R Z5385 u26 26),Z529,Z529⟩,⟨(R u98 Z1757 98),(R (R Z6844 u28 28) u44 44),(R u98 Z1757 98),(R u98 Z1757 98)⟩,(R u121 Z2962 121),Z4691⟩,⟨⟨(R u1 Z814 1),Z5486,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 Z2059 103),Z7197,(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z3337,Z4882⟩,⟨⟨(R u84 Z1015 84),(R Z5718 u112 112),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z2401,(R Z7592 u28 28),Z2401,Z2401⟩,Z3677,(R (R Z5041 u14 14) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5309 u22 22),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1422 84),Z5836,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R Z2767 u118 118) u125 125),(R Z4279 u26 26)⟩,⟨⟨Z579,(R (R Z5401 u26 26) u112 112),Z579,Z579⟩,⟨(R (R (R u36 (R Z1842 u34 34) 36) u44 44) u52 52),(R Z6972 u28 28),(R (R (R u36 (R Z1842 u34 34) 36) u44 44) u52 52),(R (R (R u36 (R Z1842 u34 34) 36) u44 44) u52 52)⟩,(R u121 Z3048 121),(R (R Z4770 u22 22) u29 29)⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z5506,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2131,(R (R Z7288 u44 44) u52 52),Z2131,Z2131⟩,Z3415,(R (R Z4928 u14 14) u22 22)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z5739,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7688 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3738,(R (R Z5207 u22 22) u26 26)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u39 39),(R (R Z5330 u26 26) u29 29),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5852 u112 112),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u103 Z2854 103),(R Z4399 u29 29)⟩,⟨⟨Z635,(R Z5417 u26 26),Z635,Z635⟩,⟨(R Z1922 u69 69),Z7022,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u128 Z3114 128),(R Z4791 u26 26)⟩,⟨⟨Z908,(R Z5551 u29 29),Z908,Z908⟩,⟨Z2225,(R Z7419 u44 44),Z2225,Z2225⟩,Z3489,(R (R Z4948 u14 14) u26 26)⟩,⟨⟨(R u7 Z1145 7),Z5775,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2560,(R (R Z7759 u28 28) u44 44),Z2560,Z2560⟩,Z3801,(R (R Z5229 u22 22) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5275 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1280 121),(R Z5799 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2660,Z7834,Z2660,Z2660⟩,Z3858⟩,⟨⟨(R u65 Z431 65),(R Z5373 u26 26),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z6788,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,Z2923,Z4627⟩,⟨⟨(R u7 Z722 7),Z5469,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u103 (R u71 Z2021 71) 103),(R (R Z7131 u28 28) u74 74),(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,Z3257,Z4862⟩,⟨⟨(R u84 Z1002 84),(R Z5575 u29 29),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2310,(R Z7518 u44 44),Z2310,Z2310⟩,Z3644,(R Z5023 u14 14)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5292 u22 22) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1377,(R Z5819 u112 112),Z1377,Z1377⟩,Z2731,(R (R Z4059 u14 14) u26 26)⟩,⟨⟨(R Z543 u67 67),(R Z5389 u26 26),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R (R u98 Z1761 98) u100 100),(R Z6854 u52 52),(R (R u98 Z1761 98) u100 100),(R (R u98 Z1761 98) u100 100)⟩,(R u57 Z3019 57),(R (R Z4734 u14 14) u22 22)⟩,⟨⟨(R u1 Z825 1),(R Z5490 u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u57 Z2089 57),(R Z7217 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3353,Z4889⟩,⟨⟨(R u84 Z1019 84),Z5723,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2407,(R Z7596 u28 28),Z2407,Z2407⟩,Z3707,(R (R Z5193 u22 22) u26 26)⟩⟩,⟨⟨⟨Z247,(R Z5316 u26 26),Z247,Z247⟩,⟨(R u84 Z1429 84),(R Z5840 u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2825,(R Z4297 u26 26)⟩,⟨⟨Z591,(R Z5405 u26 26),Z591,Z591⟩,⟨Z1879,Z6979,Z1879,Z1879⟩,(R u121 Z3058 121),(R Z4776 u22 22)⟩,⟨⟨(R u84 Z892 84),(R Z5534 u29 29),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u98 Z2164 98),(R Z7341 u52 52),(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3427,(R (R Z4933 u14 14) u22 22)⟩,⟨⟨Z1108,Z5749,Z1108,Z1108⟩,⟨(R u57 Z2515 57),(R Z7729 u44 44),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3759,(R Z5213 u22 22)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5334 u26 26) u29 29),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u32 Z1560 32),Z5866,(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R u103 Z2865 103),(R Z4419 u29 29)⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z5424 u29 29) u112 112),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R (R Z1947 u34 34) u54 54),Z7028,(R (R Z1947 u34 34) u54 54),(R (R Z1947 u34 34) u54 54)⟩,(R Z3121 u122 122),(R Z4795 u26 26)⟩,⟨⟨Z917,(R Z5555 u29 29),Z917,Z917⟩,⟨Z2238,(R Z7446 u28 28),Z2238,Z2238⟩,Z3500,(R (R Z4952 u14 14) u29 29)⟩,⟨⟨Z1182,Z5781,Z1182,Z1182⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z7764 u28 28) u44 44) u52 52),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,Z3808,(R (R Z5233 u22 22) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5280 u22 22),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1338 u74 74) u122 122),Z5805,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z2664,(R (R Z7844 u44 44) u52 52),Z2664,Z2664⟩,Z3862⟩,⟨⟨Z499,(R Z5377 u26 26),Z499,Z499⟩,⟨(R u65 Z1701 65),(R Z6808 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z2940 57),(R Z4649 u112 112)⟩,⟨⟨(R u32 Z768 32),(R Z5474 u112 112),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z2030,(R (R (R Z7135 u28 28) u52 52) u74 74),Z2030,Z2030⟩,(R u128 (R u126 Z3301 126) 128),Z4866⟩,⟨⟨(R u84 Z1007 84),(R Z5580 u29 29),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7562 u44 44) u52 52),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3656,(R Z5028 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5296 u22 22) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1386,Z5825,Z1386,Z1386⟩,(R (R Z2741 u54 54) u61 61),(R Z4111 u14 14)⟩,⟨⟨Z547,(R Z5393 u26 26),Z547,Z547⟩,⟨(R u36 Z1768 36),Z6911,(R u36 Z1768 36),(R u36 Z1768 36)⟩,(R u57 Z3029 57),(R Z4742 u14 14)⟩,⟨⟨(R u65 Z845 65),Z5495,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z2115 121),(R Z7250 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3378,Z4896⟩,⟨⟨Z1023,Z5729,Z1023,Z1023⟩,⟨Z2439,(R Z7629 u44 44),Z2439,Z2439⟩,Z3713,(R (R Z5199 u22 22) u26 26)⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u22 22),(R (R Z5320 u26 26) u112 112),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1436,(R Z5844 u112 112),Z1436,Z1436⟩,Z2832,(R Z4311 u26 26)⟩,⟨⟨(R Z596 u74 74),(R Z5409 u26 26),(R Z596 u74 74),(R Z596 u74 74)⟩,⟨(R u103 Z1899 103),(R Z6995 u28 28),(R u103 Z1899 103),(R u103 Z1899 103)⟩,Z3071,(R Z4781 u22 22)⟩,⟨⟨Z899,(R Z5538 u29 29),Z899,Z899⟩,⟨Z2207,Z7367,Z2207,Z2207⟩,Z3443,(R (R (R Z4938 u14 14) u26 26) u29 29)⟩,⟨⟨(R (R Z1127 u94 94) u118 118),Z5753,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2541 121),(R (R Z7739 u28 28) u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3763,(R Z5218 u22 22)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z5338 u26 26) u29 29),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5871,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,Z2888,Z4539⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z5429 u29 29),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R u98 Z1951 98),(R Z7048 u74 74),(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R (R Z3233 u61 61) u64 64),(R Z4799 u29 29)⟩,⟨⟨(R Z941 u20 20),(R Z5560 u29 29),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2271,(R (R Z7451 u28 28) u52 52),Z2271,Z2271⟩,Z3521,(R (R Z4969 u14 14) u29 29)⟩,⟨⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z5786,(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨(R u98 Z2602 98),(R (R Z7768 u28 28) u52 52),(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3826,(R Z5260 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5284 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1355,Z5811,Z1355,Z1355⟩,⟨(R u84 Z2696 84),(R Z7852 u52 52),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3868⟩,⟨⟨Z518,(R Z5381 u26 26),Z518,Z518⟩,⟨(R u98 Z1744 98),(R Z6839 u28 28),(R u98 Z1744 98),(R u98 Z1744 98)⟩,(R u121 Z2955 121),(R Z4665 u112 112)⟩,⟨⟨(R (R (R (R Z808 u72 72) u79 79) u96 96) u112 112),Z5478,(R (R (R (R Z808 u72 72) u79 79) u96 96) u112 112),(R (R (R (R Z808 u72 72) u79 79) u96 96) u112 112)⟩,⟨(R u36 Z2047 36),(R (R (R Z7168 u44 44) u52 52) u74 74),(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3326,Z4874⟩,⟨⟨(R u84 Z1011 84),(R Z5586 u29 29),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7584 u44 44),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3671,(R (R Z5037 u14 14) u112 112)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z5301 u22 22),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1390,Z5832,Z1390,Z1390⟩,Z2758,(R Z4239 u22 22)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z5397 u26 26) u112 112),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u103 Z1808 103),Z6940,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u57 Z3034 57),(R Z4748 u14 14)⟩,⟨⟨(R u65 Z854 65),Z5500,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 Z2123 121),(R (R Z7255 u28 28) u52 52),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3386,(R (R (R Z4921 u14 14) u22 22) u26 26)⟩,⟨⟨Z1056,(R Z5734 u112 112),Z1056,Z1056⟩,⟨Z2463,(R Z7676 u52 52),Z2463,Z2463⟩,Z3722,(R (R Z5203 u22 22) u26 26)⟩⟩,⟨⟨⟨Z293,(R Z5324 u26 26),Z293,Z293⟩,⟨Z1485,(R Z5848 u112 112),Z1485,Z1485⟩,(R Z2850 u39 39),Z4359⟩,⟨⟨(R Z621 u14 14),(R Z5413 u26 26),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1905,(R (R Z6999 u28 28) u52 52),Z1905,Z1905⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z4785 u26 26) u29 29)⟩,⟨⟨(R u84 Z904 84),(R Z5545 u29 29),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z2214 u44 44),(R Z7390 u52 52),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3470,(R (R Z4944 u14 14) u26 26)⟩,⟨⟨(R u7 Z1137 7),Z5758,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2548 121),(R (R Z7752 u28 28) u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3780,(R (R Z5225 u22 22) u29 29)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z5365 u26 26),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z6743 u74 74),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,(R (R Z2903 u52 52) u64 64),Z4579⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z5459,(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z7072 u28 28) u74 74),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u128 Z3243 128),(R Z4818 u29 29)⟩,⟨⟨(R u84 Z952 84),(R (R Z5566 u29 29) u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z2289 u100 100) u112 112),Z7474,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,Z3547,(R (R Z4974 u14 14) u29 29)⟩,⟨⟨(R u121 Z1265 121),Z5791,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2634 u52 52),Z7790,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3830,(R Z5267 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5272 u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 Z1276 121),(R Z5796 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2647,(R (R Z7828 u44 44) u52 52),Z2647,Z2647⟩,Z3839⟩,⟨⟨(R u65 Z427 65),(R Z5370 u26 26),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1672 1),(R Z6760 u44 44),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u128 Z2913 128),Z4611⟩,⟨⟨(R u7 Z716 7),Z5464,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u103 (R u71 Z2016 71) 103),(R Z7115 u74 74),(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,Z3254,(R Z4852 u112 112)⟩,⟨⟨(R u84 Z999 84),(R Z5572 u29 29),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z2294 u100 100) u112 112),(R Z7491 u28 28),(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,Z3613,(R Z5016 u14 14)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5289 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1369,Z5816,Z1369,Z1369⟩,(R u84 Z2710 84),Z3883⟩,⟨⟨Z535,(R Z5386 u26 26),Z535,Z535⟩,⟨(R u98 Z1758 98),(R Z6845 u28 28),(R u98 Z1758 98),(R u98 Z1758 98)⟩,(R u121 Z2963 121),Z4711⟩,⟨⟨(R u1 Z817 1),Z5487,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u112 112),(R Z7198 u44 44),(R (R (R Z2082 u72 72) u100 100) u112 112),(R (R (R Z2082 u72 72) u100 100) u112 112)⟩,Z3341,(R Z4886 u112 112)⟩,⟨⟨(R u84 Z1016 84),Z5719,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2402,(R (R Z7593 u28 28) u44 44),Z2402,Z2402⟩,Z3691,(R Z5042 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5311 u22 22),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1423,Z5837,Z1423,Z1423⟩,(R (R Z2769 u118 118) u125 125),(R Z4283 u26 26)⟩,⟨⟨Z581,(R (R Z5402 u26 26) u112 112),Z581,Z581⟩,⟨(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52),Z6975,(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52),(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52)⟩,(R u121 Z3055 121),(R Z4773 u22 22)⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z5508,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2136,(R Z7289 u44 44),Z2136,Z2136⟩,Z3422,(R (R (R Z4930 u14 14) u22 22) u112 112)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z5740,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2507,(R Z7692 u28 28),Z2507,Z2507⟩,Z3739,(R (R Z5208 u22 22) u29 29)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5331 u26 26) u29 29),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5856,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u103 Z2857 103),(R Z4403 u29 29)⟩,⟨⟨Z644,(R Z5421 u29 29),Z644,Z644⟩,⟨Z1924,Z7024,Z1924,Z1924⟩,(R u128 Z3115 128),(R (R Z4792 u26 26) u112 112)⟩,⟨⟨Z909,(R (R Z5552 u29 29) u112 112),Z909,Z909⟩,⟨Z2226,Z7435,Z2226,Z2226⟩,Z3491,(R (R Z4949 u14 14) u26 26)⟩,⟨⟨(R u7 Z1146 7),Z5778,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R Z7760 u28 28),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58)⟩,Z3803,(R (R Z5230 u22 22) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5276 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1282,(R Z5800 u112 112),Z1282,Z1282⟩,⟨Z2661,(R (R Z7838 u44 44) u52 52),Z2661,Z2661⟩,Z3859⟩,⟨⟨(R Z436 u74 74),(R Z5374 u26 26),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z6789 u44 44),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,(R u128 Z2924 128),Z4635⟩,⟨⟨(R u7 Z723 7),Z5470,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u103 (R u71 Z2022 71) 103),(R (R Z7132 u28 28) u74 74),(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,(R Z3263 u125 125),Z4863⟩,⟨⟨(R u84 Z1003 84),(R Z5576 u29 29),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7526 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3647,(R Z5024 u14 14)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z5293 u22 22) u112 112),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1379,(R Z5820 u112 112),Z1379,Z1379⟩,Z2735,(R (R Z4065 u14 14) u29 29)⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R (R Z5390 u26 26) u112 112),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R (R u98 Z1762 98) u100 100),Z6855,(R (R u98 Z1762 98) u100 100),(R (R u98 Z1762 98) u100 100)⟩,(R u57 Z3020 57),(R (R Z4735 u14 14) u26 26)⟩,⟨⟨(R u1 Z827 1),(R Z5491 u112 112),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u57 Z2093 57),(R Z7223 u44 44),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3357,Z4890⟩,⟨⟨(R u84 Z1020 84),Z5724,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2411,(R Z7601 u44 44),Z2411,Z2411⟩,Z3708,(R (R (R Z5194 u22 22) u26 26) u29 29)⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R Z5317 u26 26),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1430,(R Z5841 u112 112),Z1430,Z1430⟩,Z2826,(R Z4299 u26 26)⟩,⟨⟨(R Z593 u74 74),(R Z5406 u26 26),(R Z593 u74 74),(R Z593 u74 74)⟩,⟨(R Z1893 u39 39),Z6981,(R Z1893 u39 39),(R Z1893 u39 39)⟩,(R u121 Z3059 121),(R Z4778 u22 22)⟩,⟨⟨(R u84 Z894 84),(R (R Z5535 u29 29) u112 112),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),(R Z7357 u28 28),(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,Z3428,(R (R Z4934 u14 14) u22 22)⟩,⟨⟨(R Z1123 u94 94),Z5750,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2518 57),(R Z7736 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3760,(R Z5214 u22 22)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z5335 u26 26) u29 29),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1579 u29 29),Z5867,(R Z1579 u29 29),(R Z1579 u29 29)⟩,(R u103 Z2868 103),Z4523⟩,⟨⟨(R Z650 u69 69),(R Z5425 u29 29),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z7032 u44 44) u52 52),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3211,(R Z4796 u26 26)⟩,⟨⟨Z935,(R Z5556 u29 29),Z935,Z935⟩,⟨Z2239,(R Z7448 u28 28),Z2239,Z2239⟩,Z3501,(R Z4961 u14 14)⟩,⟨⟨(R u32 Z1191 32),Z5782,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R Z7765 u28 28) u44 44),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58)⟩,Z3823,(R (R Z5234 u22 22) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5281 u22 22),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),Z5806,(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,⟨Z2665,Z7847,Z2665,Z2665⟩,Z3863⟩,⟨⟨Z503,(R Z5378 u26 26),Z503,Z503⟩,⟨(R u65 Z1703 65),(R Z6825 u44 44),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2945 57),(R Z4659 u112 112)⟩,⟨⟨(R u32 Z777 32),Z5475,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u36 Z2041 36),(R (R Z7136 u28 28) u74 74),(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u128 (R (R Z3315 u96 96) u112 112) 128),Z4868⟩,⟨⟨(R u84 Z1008 84),(R Z5581 u29 29),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z2321 u61 61),(R Z7568 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3658,(R (R Z5029 u14 14) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5297 u22 22) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1387,Z5827,Z1387,Z1387⟩,(R (R Z2743 u54 54) u61 61),(R (R Z4191 u22 22) u26 26)⟩,⟨⟨Z548,(R Z5394 u26 26),Z548,Z548⟩,⟨(R u36 Z1773 36),Z6920,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u57 Z3030 57),(R Z4745 u14 14)⟩,⟨⟨(R u65 Z847 65),Z5496,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z2117 121),(R Z7252 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3382,Z4899⟩,⟨⟨(R (R Z1044 u22 22) u29 29),Z5730,(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u103 Z2441 103),(R Z7630 u52 52),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3716,(R (R Z5200 u22 22) u26 26)⟩⟩,⟨⟨⟨Z290,(R Z5321 u26 26),Z290,Z290⟩,⟨(R u84 Z1440 84),(R Z5845 u112 112),(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2836,Z4327⟩,⟨⟨(R Z598 u74 74),(R Z5410 u26 26),(R Z598 u74 74),(R Z598 u74 74)⟩,⟨(R u103 Z1900 103),(R Z6996 u28 28),(R u103 Z1900 103),(R u103 Z1900 103)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z4782 u22 22)⟩,⟨⟨(R u84 Z901 84),(R Z5539 u29 29),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z2210 u44 44),Z7383,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3445,(R (R Z4941 u14 14) u26 26)⟩,⟨⟨(R (R Z1128 u94 94) u118 118),Z5755,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2542 121),(R Z7740 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3775,(R Z5220 u22 22)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z5339 u26 26) u29 29),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z5872,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4543⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R Z5430 u29 29),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨Z1954,(R (R Z7049 u44 44) u74 74),Z1954,Z1954⟩,(R (R Z3234 u61 61) u64 64),Z4807⟩,⟨⟨(R Z942 u20 20),(R Z5562 u29 29),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2272,(R Z7452 u28 28),Z2272,Z2272⟩,Z3524,(R (R Z4970 u14 14) u29 29)⟩,⟨⟨Z1235,Z5787,Z1235,Z1235⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7780 u52 52),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3827,(R (R Z5261 u22 22) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5285 u22 22) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1358,Z5812,Z1358,Z1358⟩,(R u84 Z2699 84),Z3875⟩,⟨⟨Z519,(R Z5382 u26 26),Z519,Z519⟩,⟨(R u98 Z1746 98),(R Z6841 u28 28),(R u98 Z1746 98),(R u98 Z1746 98)⟩,(R u121 Z2956 121),(R Z4671 u112 112)⟩,⟨⟨(R (R (R (R Z809 u72 72) u79 79) u96 96) u112 112),Z5479,(R (R (R (R Z809 u72 72) u79 79) u96 96) u112 112),(R (R (R (R Z809 u72 72) u79 79) u96 96) u112 112)⟩,⟨(R u36 Z2048 36),Z7179,(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z3328,Z4875⟩,⟨⟨(R u84 Z1012 84),Z5711,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7588 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3672,(R (R Z5038 u14 14) u112 112)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5302 u22 22),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1391,Z5833,Z1391,Z1391⟩,Z2761,(R (R Z4259 u26 26) u29 29)⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z5398 u26 26) u112 112),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z6955 u44 44),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,(R u121 Z3045 121),(R Z4749 u14 14)⟩,⟨⟨(R u65 Z856 65),Z5502,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2125 121),(R Z7256 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3388,(R (R Z4922 u14 14) u22 22)⟩,⟨⟨Z1058,(R Z5735 u112 112),Z1058,Z1058⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7679,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3733,(R (R Z5204 u22 22) u26 26)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5325 u26 26),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1487,(R Z5849 u112 112),Z1487,Z1487⟩,(R Z2851 u39 39),(R Z4379 u29 29)⟩,⟨⟨(R Z625 u29 29),(R Z5414 u26 26),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u103 Z1909 103),(R Z7000 u28 28),(R u103 Z1909 103),(R u103 Z1909 103)⟩,(R u128 Z3102 128),(R Z4788 u26 26)⟩,⟨⟨(R u84 Z905 84),(R Z5547 u29 29),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2219,(R (R Z7393 u44 44) u52 52),Z2219,Z2219⟩,Z3471,(R (R (R Z4945 u14 14) u26 26) u112 112)⟩,⟨⟨(R u7 Z1139 7),Z5760,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2550 121),(R Z7753 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3782,(R (R Z5226 u22 22) u29 29)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R Z5366 u26 26) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R (R Z6744 u44 44) u74 74),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4587⟩,⟨⟨(R u7 Z707 7),Z5460,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u103 (R u71 Z2007 71) 103),(R (R Z7078 u44 44) u74 74),(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,(R u128 Z3244 128),(R Z4820 u29 29)⟩,⟨⟨Z958,(R (R Z5567 u29 29) u112 112),Z958,Z958⟩,⟨(R (R Z2290 u100 100) u112 112),(R Z7479 u44 44),(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,Z3560,(R (R Z4975 u14 14) u29 29)⟩,⟨⟨(R u121 Z1268 121),Z5792,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2635 u52 52),(R Z7793 u44 44),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3831,(R Z5268 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5273 u22 22),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u121 Z1277 121),(R Z5797 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2651,(R Z7829 u44 44),Z2651,Z2651⟩,Z3840⟩,⟨⟨(R u65 Z428 65),(R Z5371 u26 26),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z6762 u52 52),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,(R u128 Z2921 128),Z4619⟩,⟨⟨(R u7 Z719 7),Z5467,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u103 (R u71 Z2018 71) 103),(R (R Z7128 u28 28) u74 74),(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,Z3255,Z4856⟩,⟨⟨(R u84 Z1000 84),(R Z5573 u29 29),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2295,(R Z7497 u44 44),Z2295,Z2295⟩,Z3619,(R Z5018 u14 14)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5290 u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1370,(R Z5817 u112 112),Z1370,Z1370⟩,(R Z2713 u100 100),Z3884⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z5387 u26 26),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R (R u98 Z1759 98) u100 100),(R (R Z6846 u28 28) u52 52),(R (R u98 Z1759 98) u100 100),(R (R u98 Z1759 98) u100 100)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4719⟩,⟨⟨(R u1 Z821 1),(R Z5488 u112 112),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z2083,(R Z7200 u52 52),Z2083,Z2083⟩,Z3351,(R Z4887 u112 112)⟩,⟨⟨(R u84 Z1017 84),Z5721,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2404,(R Z7594 u28 28),Z2404,Z2404⟩,Z3692,(R Z5046 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5312 u22 22),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1424,(R Z5838 u112 112),Z1424,Z1424⟩,(R (R Z2770 u118 118) u125 125),(R Z4291 u26 26)⟩,⟨⟨Z582,(R Z5403 u26 26),Z582,Z582⟩,⟨Z1871,Z6976,Z1871,Z1871⟩,(R u121 Z3056 121),(R Z4774 u22 22)⟩,⟨⟨(R (R (R Z890 u20 20) u22 22) u26 26),(R Z5532 u29 29),(R (R (R Z890 u20 20) u22 22) u26 26),(R (R (R Z890 u20 20) u22 22) u26 26)⟩,⟨(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R Z7322 u28 28),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58)⟩,Z3424,(R (R Z4931 u14 14) u22 22)⟩,⟨⟨Z1103,Z5742,Z1103,Z1103⟩,⟨(R u57 Z2509 57),(R (R Z7693 u28 28) u44 44),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3756,(R Z5211 u22 22)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5332 u26 26) u29 29),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5857,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2862,(R Z4407 u29 29)⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5422 u29 29),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1928,(R Z7025 u52 52),Z1928,Z1928⟩,(R u128 Z3116 128),(R Z4793 u26 26)⟩,⟨⟨Z910,(R Z5553 u29 29),Z910,Z910⟩,⟨Z2236,Z7437,Z2236,Z2236⟩,Z3495,(R (R Z4950 u14 14) u26 26)⟩,⟨⟨(R u7 Z1148 7),Z5779,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z7761 u28 28) u52 52),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3805,(R (R Z5231 u22 22) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5277 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1336 u94 94) u122 122),Z5803,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2662,(R Z7840 u52 52),Z2662,Z2662⟩,Z3860⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R Z5375 u26 26) u112 112),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R u65 Z1698 65),(R Z6791 u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2927 u118 118),Z4639⟩,⟨⟨(R u7 Z725 7),Z5472,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u103 (R u71 Z2023 71) 103),(R (R (R Z7133 u28 28) u44 44) u74 74),(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,(R u128 (R u126 Z3291 126) 128),Z4864⟩,⟨⟨(R u84 Z1005 84),(R Z5577 u29 29),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7527 u28 28) u44 44),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3651,(R Z5026 u14 14)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z5294 u22 22) u112 112),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1381,(R Z5821 u112 112),Z1381,Z1381⟩,Z2738,(R (R Z4067 u14 14) u29 29)⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5391 u26 26),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R (R u98 Z1764 98) u100 100),(R (R Z6879 u44 44) u52 52),(R (R u98 Z1764 98) u100 100),(R (R u98 Z1764 98) u100 100)⟩,(R u57 Z3021 57),(R (R Z4737 u14 14) u29 29)⟩,⟨⟨(R u65 Z840 65),(R Z5492 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z2095 57),(R Z7238 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3373,Z4892⟩,⟨⟨(R u84 Z1021 84),(R Z5725 u112 112),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z2413,Z7624,Z2413,Z2413⟩,Z3710,(R (R Z5197 u22 22) u26 26)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z5318 u26 26),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u84 Z1434 84),(R Z5842 u112 112),(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2827,(R Z4303 u26 26)⟩,⟨⟨(R Z594 u74 74),(R Z5407 u26 26),(R Z594 u74 74),(R Z594 u74 74)⟩,⟨(R Z1894 u39 39),(R Z6982 u28 28),(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u121 Z3060 121),(R Z4779 u22 22)⟩,⟨⟨Z895,(R Z5536 u29 29),Z895,Z895⟩,⟨Z2189,(R (R Z7358 u28 28) u44 44),Z2189,Z2189⟩,Z3430,(R (R Z4935 u14 14) u22 22)⟩,⟨⟨(R (R Z1124 u94 94) u118 118),Z5751,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2535 121),(R (R Z7737 u28 28) u44 44),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3761,(R (R Z5215 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z5336 u26 26) u29 29),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1592,Z5868,Z1592,Z1592⟩,(R Z2873 u87 87),(R Z4525 u112 112)⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5426 u29 29),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),Z7035,(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,Z3231,(R Z4797 u26 26)⟩,⟨⟨(R Z938 u20 20),(R Z5557 u29 29),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2240,(R (R Z7449 u28 28) u44 44),Z2240,Z2240⟩,Z3503,(R Z4962 u14 14)⟩,⟨⟨(R (R Z1205 u20 20) u22 22),Z5783,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R u98 Z2589 98),(R (R Z7766 u28 28) u52 52),(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3824,(R Z5258 u22 22)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5282 u22 22),Z35,Z35⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),Z5807,(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,⟨Z2693,(R (R Z7849 u44 44) u52 52),Z2693,Z2693⟩,Z3864⟩,⟨⟨Z514,(R Z5379 u26 26),Z514,Z514⟩,⟨(R u65 Z1704 65),(R Z6829 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z2947 57),(R Z4661 u112 112)⟩,⟨⟨(R u32 Z778 32),Z5476,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u36 Z2042 36),(R Z7160 u74 74),(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3319,(R Z4869 u112 112)⟩,⟨⟨(R u84 Z1009 84),(R Z5582 u29 29),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z2334,(R Z7574 u44 44),Z2334,Z2334⟩,Z3661,(R Z5034 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5298 u22 22),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1388,Z5828,Z1388,Z1388⟩,(R (R Z2744 u54 54) u61 61),(R Z4213 u22 22)⟩,⟨⟨Z551,(R Z5395 u26 26),Z551,Z551⟩,⟨(R Z1791 u39 39),Z6926,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u57 Z3031 57),(R Z4746 u14 14)⟩,⟨⟨(R u65 Z849 65),Z5498,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z2119 121),(R (R Z7253 u28 28) u44 44),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3384,Z4901⟩,⟨⟨(R Z1049 u29 29),Z5731,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u103 Z2444 103),(R (R Z7650 u28 28) u52 52),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3718,(R (R (R Z5201 u22 22) u26 26) u112 112)⟩⟩,⟨⟨⟨Z291,(R Z5322 u26 26),Z291,Z291⟩,⟨(R Z1443 u96 96),(R Z5846 u112 112),(R Z1443 u96 96),(R Z1443 u96 96)⟩,Z2838,(R Z4343 u112 112)⟩,⟨⟨Z599,(R Z5411 u26 26),Z599,Z599⟩,⟨Z1902,(R (R Z6997 u28 28) u44 44),Z1902,Z1902⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4783 u22 22)⟩,⟨⟨(R u84 Z902 84),(R Z5540 u29 29),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z2212 u44 44),Z7385,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3447,(R (R Z4942 u14 14) u26 26)⟩,⟨⟨(R u7 Z1132 7),Z5756,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2544 121),(R (R Z7750 u28 28) u44 44),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3776,(R Z5221 u22 22)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z5363 u26 26),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R Z6721 u28 28),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4551⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5456,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u98 Z1957 98),(R (R Z7051 u52 52) u74 74),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R (R Z3235 u61 61) u64 64),Z4810⟩,⟨⟨(R u84 Z945 84),(R Z5564 u29 29),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2278,(R Z7470 u44 44),Z2278,Z2278⟩,Z3545,(R (R (R Z4972 u14 14) u29 29) u112 112)⟩,⟨⟨(R u57 Z1250 57),(R Z5789 u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2613,Z7781,Z2613,Z2613⟩,Z3828,(R Z5265 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5286 u22 22),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1363 u28 28),Z5813,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u84 Z2701 84),Z3880⟩,⟨⟨Z522,(R (R Z5383 u26 26) u112 112),Z522,Z522⟩,⟨(R u98 Z1755 98),(R Z6842 u28 28),(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R u121 Z2957 121),Z4679⟩,⟨⟨(R (R (R Z810 u72 72) u96 96) u112 112),Z5480,(R (R (R Z810 u72 72) u96 96) u112 112),(R (R (R Z810 u72 72) u96 96) u112 112)⟩,⟨Z2050,Z7185,Z2050,Z2050⟩,Z3333,(R Z4876 u112 112)⟩,⟨⟨(R u84 Z1013 84),Z5713,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7590 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3674,(R (R Z5039 u14 14) u112 112)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5305 u22 22),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1392,Z5834,Z1392,Z1392⟩,Z2764,(R Z4271 u26 26)⟩,⟨⟨Z577,(R (R Z5399 u26 26) u112 112),Z577,Z577⟩,⟨(R u36 Z1825 36),Z6959,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u121 Z3046 121),(R Z4750 u14 14)⟩,⟨⟨Z859,Z5503,Z859,Z859⟩,⟨(R u121 Z2126 121),Z7262,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3390,(R (R (R Z4923 u14 14) u22 22) u29 29)⟩,⟨⟨Z1067,(R Z5736 u112 112),Z1067,Z1067⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7685 u52 52),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3735,(R (R Z5205 u22 22) u26 26)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5326 u26 26),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1490,(R Z5850 u112 112),Z1490,Z1490⟩,Z2852,(R Z4387 u29 29)⟩,⟨⟨Z631,(R Z5415 u26 26),Z631,Z631⟩,⟨(R u103 Z1911 103),Z7003,(R u103 Z1911 103),(R u103 Z1911 103)⟩,(R u128 Z3103 128),(R Z4789 u26 26)⟩,⟨⟨(R u84 Z906 84),(R Z5549 u29 29),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2222,(R Z7407 u44 44),Z2222,Z2222⟩,Z3472,(R (R Z4946 u14 14) u26 26)⟩,⟨⟨(R u7 Z1141 7),(R Z5770 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2551 121),(R Z7754 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3787,(R (R Z5227 u22 22) u29 29)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z5367 u26 26),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1614 32),(R (R Z6746 u52 52) u74 74),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u128 Z2909 128),(R Z4595 u112 112)⟩,⟨⟨(R u7 Z710 7),Z5461,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u103 (R u71 Z2010 71) 103),(R (R Z7080 u52 52) u74 74),(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,(R u128 Z3245 128),(R Z4822 u29 29)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5568 u29 29) u112 112),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R Z2291 u112 112),(R Z7481 u52 52),(R Z2291 u112 112),(R Z2291 u112 112)⟩,Z3572,(R (R Z4977 u14 14) u29 29)⟩,⟨⟨(R u121 Z1270 121),Z5793,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2637 u52 52),(R Z7796 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3833,(R Z5269 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25649 ok25649)
