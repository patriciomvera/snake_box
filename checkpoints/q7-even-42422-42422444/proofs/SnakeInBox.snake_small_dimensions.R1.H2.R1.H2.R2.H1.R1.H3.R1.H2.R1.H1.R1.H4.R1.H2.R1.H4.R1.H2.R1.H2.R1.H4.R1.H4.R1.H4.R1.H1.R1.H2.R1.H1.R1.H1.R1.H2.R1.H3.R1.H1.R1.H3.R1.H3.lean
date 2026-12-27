import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s16032 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 1035930175722520634) (lf 1138821) (lf 1138821)) (node (lf 105565935583390) (lf 891794099475218444) (lf 105565935583390) (lf 105565935583390)) (lf 2048220) (lf 864776897073512476)) (node (node (lf 12013756563) (lf 8855446073854818779212) (lf 12013756563) (lf 12013756563)) (node (lf 14966989007) (lf 936857587298205764) (lf 14966989007) (lf 14966989007)) (lf 3252619) (lf 954855485617012776)) (node (node (lf 53328528777241) (lf 16845684872) (lf 53328528777241) (lf 53328528777241)) (lf 1745049) (lf 131950724382820) (lf 7527136367765052981292)) (node (node (lf 96768634470564) (lf 1130525564072607792) (lf 96768634470564) (lf 96768634470564)) (lf 15503777959) (lf 1080947480969412632) (lf 963869282075738164))) (node (node (node (lf 11074117765) (lf 8265096213702441074752) (lf 11074117765) (lf 11074117765)) (node (lf 15235342531) (lf 108861046652940) (lf 15235342531) (lf 15235342531)) (lf 3227941) (lf 1053928081826021404)) (node (node (lf 117110136283269) (lf 1080980466318475348) (lf 117110136283269) (lf 117110136283269)) (lf 132506252353741) (lf 756690508633669660) (lf 8486457129393218813992)) (node (node (lf 55528894308389) (lf 1130500272888872972) (lf 55528894308389) (lf 55528894308389)) (lf 14832853149) (lf 7527028270378879615000) (lf 8633995055385167888428)) (node (node (lf 1080969475564830864) (lf 738667313829806092) (lf 1080969475564830864) (lf 1080969475564830864)) (lf 1126029114627145898) (lf 8855419023669752184856) (lf 954862083760619572))) (node (node (node (lf 112709673787525) (lf 1008911876358930496) (lf 112709673787525) (lf 112709673787525)) (node (lf 126457663250626) (lf 891802896105242644) (lf 126457663250626) (lf 126457663250626)) (lf 3408201) (lf 8855211866882985787432)) (node (node (lf 10268893321) (lf 8855473100950141190230) (lf 10268893321) (lf 10268893321)) (lf 14430134467) (lf 963862688562855976) (lf 8855446054063609479208)) (node (node (lf 15503515811) (lf 137999044313114) (lf 15503515811) (lf 15503515811)) (lf 1008928926708973774) (lf 8486276976612030644248) (lf 8855419034664868462636)) (node (node (lf 12148162724) (lf 13288784008) (lf 12148162724) (lf 12148162724)) (lf 1648379043718709350) (lf 7822176177757792567324) (lf 981883683269722164))) (node (node (node (lf 1695883) (lf 117654455763016) (lf 1695883) (lf 1695883)) (node (lf 129207314800843) (lf 6272631660065350516762) (lf 129207314800843) (lf 129207314800843)) (lf 3440987) (lf 837761894499958824)) (node (node (lf 15944730714125) (lf 8855491120846208843872) (lf 15944730714125) (lf 15944730714125)) (lf 990909030104334484) (lf 128655343566906) (lf 8486313016404165951532)) (node (node (lf 163834346438699) (lf 137999850700836) (lf 163834346438699) (lf 163834346438699)) (lf 7181492323) (lf 7084387477402337886232) (lf 7822257255745224917044)) (node (node (lf 4362412057) (lf 792727002032767018) (lf 4362412057) (lf 4362412057)) (lf 679987) (lf 810733699665920028) (lf 7896071256936496496698)))) (node (node (node (node (lf 1204363) (lf 918839882200711232) (lf 1204363) (lf 1204363)) (node (lf 4362477601) (lf 8781316788803793485836) (lf 4362477601) (lf 4362477601)) (lf 1720444884563509310) (lf 918820092602056732)) (node (node (lf 46731190542357) (lf 112158642569292) (lf 46731190542357) (lf 46731190542357)) (lf 16040714443) (lf 3416479) (lf 92365688209448)) (node (node (lf 11208532131) (lf 138001863737412) (lf 11208532131) (lf 11208532131)) (lf 1558297154224275530) (lf 6346382606463792283672) (lf 864785693166534700)) (node (node (lf 1450033) (lf 1130525565012131902) (lf 1450033) (lf 1450033)) (lf 1974503) (lf 8855355973274968883224) (lf 1035926877187407924))) (node (node (node (lf 756688309946753156) (lf 8855392024062220468288) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 46734412161093) (lf 936857583540109324) (lf 46734412161093) (lf 46734412161093)) (lf 3178801) (lf 1080949680932519964)) (node (node (lf 7822230220957683957892) (lf 1035944470984310868) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1080987069898670284) (lf 954848892238331932) (lf 8043744278822639026216)) (node (node (lf 99517145063587) (lf 137998776827924) (lf 99517145063587) (lf 99517145063587)) (lf 14832803997) (lf 8264898033328603856920) (lf 954857685714108460)) (node (node (lf 12550840499) (lf 909804099670196236) (lf 12550840499) (lf 12550840499)) (lf 876589) (lf 8855446045267516456984) (lf 954862085505450036))) (node (node (node (lf 95118293049477) (lf 1035933474257403968) (lf 95118293049477) (lf 95118293049477)) (node (lf 180325276262468) (lf 7674728321559367811092) (lf 180325276262468) (lf 180325276262468)) (lf 3391829) (lf 810740296735686696)) (node (node (lf 50031738724379) (lf 8634085152666482901082) (lf 50031738724379) (lf 50031738724379)) (lf 8043744303020015894674) (lf 92368305684520) (lf 92367433269288)) (node (node (lf 97318121824421) (lf 1130500273828397082) (lf 97318121824421) (lf 97318121824421)) (lf 1008928926440472734) (lf 7084360455804573614104) (lf 8855446056262632734764)) (node (node (lf 12819259559) (lf 13288669216) (lf 12819259559) (lf 12819259559)) (lf 131957436235982) (lf 6641602571436743295004) (lf 1008905281033994292))) (node (node (node (lf 11879456909) (lf 126450683117640) (lf 11879456909) (lf 11879456909)) (node (lf 1679437) (lf 111061815083040) (lf 1679437) (lf 1679437)) (lf 3440993) (lf 864783492264230952)) (node (node (lf 86321998758028) (lf 126452293746788) (lf 86321998758028) (lf 86321998758028)) (lf 14967038163) (lf 819272) (lf 7084387488397454164012)) (node (node (lf 1053944578930204810) (lf 16845947046) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 15772442819) (lf 7822284261949826400280) (lf 864790089333997620)) (node (node (lf 1414164371814629402) (lf 909834885995774020) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 2056371) (lf 8264952078723155656732) (lf 8633941019886220738618)))) (node (node (node (node (lf 1597587) (lf 1053947873035092032) (lf 1597587) (lf 1597587)) (node (lf 12953567408) (lf 882787999732498444) (lf 12953567408) (lf 12953567408)) (lf 3383707) (lf 8855392004271011168284)) (node (node (lf 99516339626131) (lf 963886875201421396) (lf 99516339626131) (lf 99516339626131)) (lf 8781650092566125297862) (lf 3441023) (lf 7822338313941447966760)) (node (node (lf 11476983971) (lf 138003608567902) (lf 11476983971) (lf 11476983971)) (lf 9224371956933029675210) (lf 702645111464624152) (lf 864785694911365164)) (node (node (lf 97318390276241) (lf 1130517869235929162) (lf 97318390276241) (lf 97318390276241)) (lf 16108011688) (lf 8855392002071987912728) (lf 7822338320538517733428))) (node (node (node (lf 92369178460297) (lf 963875880085143616) (lf 92369178460297) (lf 92369178460297)) (node (lf 117111747289283) (lf 891797398547021844) (lf 117111747289283) (lf 117111747289283)) (lf 3506485) (lf 7527046293573482151976)) (node (node (lf 14429659287) (lf 981902373222563926) (lf 14429659287) (lf 14429659287)) (lf 1728595) (lf 1080949681804935196) (lf 8634040089182418419752)) (node (node (lf 99517145063557) (lf 16845553696) (lf 99517145063557) (lf 99517145063557)) (lf 53332690034775) (lf 8855193843688383250456) (lf 954857687458938924)) (node (node (lf 1466531) (lf 81372987523092) (lf 1466531) (lf 1466531)) (lf 827469) (lf 1080947480969642008) (lf 8486466143189543338036))) (node (node (node (lf 7526974222789667537028) (lf 8634112159970596012096) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 58829979623499) (lf 792723704437407780) (lf 58829979623499) (lf 58829979623499)) (lf 3539285) (lf 8043591156435308150824)) (node (node (lf 120409073868947) (lf 1080983764853358682) (lf 120409073868947) (lf 120409073868947)) (lf 186922681647124) (lf 105564659515436) (lf 7084360466799689891884)) (node (node (lf 11879653543) (lf 1130525562596212762) (lf 11879653543) (lf 11879653543)) (lf 193520556818464) (lf 7896017195049270280216) (lf 1080958476085919788)) (node (node (lf 12752142502) (lf 792723703497883684) (lf 12752142502) (lf 12752142502)) (lf 62129856716849) (lf 7895981168451274506268) (lf 98964503035956))) (node (node (node (lf 14027202705) (lf 131949851967560) (lf 14027202705) (lf 14027202705)) (node (lf 44535388872717) (lf 7231916400593078714404) (lf 44535388872717) (lf 44535388872717)) (lf 3457381) (lf 8043645199630836695080)) (node (node (lf 120956816359564) (lf 1080990362862747750) (lf 120956816359564) (lf 120956816359564)) (lf 14430036119) (lf 1053954472319729740) (lf 8043618180232095678508)) (node (node (lf 26941055131661) (lf 1130507971483648042) (lf 26941055131661) (lf 26941055131661)) (lf 1603336999258325028) (lf 864774698050256920) (lf 8043645206227906461748)) (node (node (lf 1126004372998078634) (lf 1071971069651173456) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 137454121795762) (lf 7527109337371195686940) (lf 8855392020763685584954)))) (node (node (node (node (lf 10000343173) (lf 918839883811356736) (lf 10000343173) (lf 10000343173)) (node (lf 14161584323) (lf 747682209934295052) (lf 14161584323) (lf 14161584323)) (lf 3440925) (lf 1008892085149630492)) (node (node (lf 99516071190661) (lf 1008922871475208276) (lf 99516071190661) (lf 99516071190661)) (lf 62128917192781) (lf 756688309610414104) (lf 7896161319033439420456)) (node (node (lf 15235113123) (lf 1130488178260787212) (lf 15235113123) (lf 15235113123)) (lf 9224371956382669815962) (lf 6641584554839210524696) (lf 1080958476085690412)) (node (node (lf 132504104607913) (lf 1130534363252768862) (lf 132504104607913) (lf 132504104607913)) (lf 61030076604459) (lf 8855401009271242670104) (lf 8855355988668131672116))) (node (node (node (lf 1663115) (lf 8265123235300205346880) (lf 1663115) (lf 1663115)) (node (lf 116561454579844) (lf 999880487445200916) (lf 116561454579844) (lf 116561454579844)) (lf 3359035) (lf 8264916056523206393896)) (node (node (lf 1253401) (lf 1035945568885309526) (lf 1253401) (lf 1253401)) (lf 14698586323) (lf 837761898996252712) (lf 8855419032465845207080)) (node (node (lf 810740302977712260) (lf 138001461198910) (lf 810740302977712260) (lf 810740302977712260)) (lf 123710025195727) (lf 774702703623634968) (lf 8855401020266358947884)) (node (node (lf 3557187605) (lf 999880490264281108) (lf 3557187605) (lf 3557187605)) (lf 62129856929895) (lf 1080947481909264408) (lf 8265123228703135580212))) (node (node (node (lf 1187979) (lf 112156897542216) (lf 1187979) (lf 1187979)) (node (lf 129206509478091) (lf 936859783234453578) (lf 129206509478091) (lf 129206509478091)) (lf 3473751) (lf 8633886966795087544360)) (node (node (lf 8043618171440365453450) (lf 1053965465221365856) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 14295916693) (lf 954862086377865268) (lf 7896017206044386557996)) (node (node (lf 11342749833) (lf 138001460477984) (lf 11342749833) (lf 11342749833)) (lf 15101305041) (lf 8486313005409049673752) (lf 8855491092258906521644)) (node (node (lf 104465551376534) (lf 13288915080) (lf 104465551376534) (lf 104465551376534)) (lf 16174948529) (lf 8633850931400998748188) (lf 1053941277307781172))) (node (node (node (lf 14161191059) (lf 8855401037858544992332) (lf 14161191059) (lf 14161191059)) (node (lf 990904631520952460) (lf 999907979934023716) (lf 990904631520952460) (lf 990904631520952460)) (lf 3162479) (lf 8633941009990616088616)) (node (node (lf 12819095703) (lf 16845553800) (lf 12819095703) (lf 12819095703)) (lf 1843415) (lf 123154631262304) (lf 8633913990591875072044)) (node (node (lf 97318390292645) (lf 1130525563669954602) (lf 97318390292645) (lf 97318390292645)) (lf 15504007367) (lf 864774699795087384) (lf 8633941016587685855284)) (node (node (lf 69823350956091) (lf 747678911399362572) (lf 69823350956091) (lf 69823350956091)) (lf 2056427) (lf 864776895194464284) (lf 981886981804605498))))) (node (node (node (node (node (lf 1204357) (lf 1080966172667314234) (lf 1204357) (lf 1204357)) (node (lf 1581121) (lf 7453151215494289850380) (lf 1581121) (lf 1581121)) (lf 69826438225983) (lf 8633941003393546321948)) (node (node (lf 14161240211) (lf 1035940071327170636) (lf 14161240211) (lf 14161240211)) (node (lf 16040730831) (lf 936859786455679050) (lf 16040730831) (lf 16040730831)) (lf 3449251) (lf 963862685005971496)) (node (node (lf 53330676293661) (lf 138000118906922) (lf 53330676293661) (lf 53330676293661)) (lf 1843353) (lf 9329164388) (lf 7822284272944942678060)) (node (node (lf 96768634470540) (lf 138001998397502) (lf 96768634470540) (lf 96768634470540)) (lf 127008828350631) (lf 8265060162915189489688) (lf 981883680853655604))) (node (node (node (lf 13221601413) (lf 954868680830386240) (lf 13221601413) (lf 13221601413)) (node (lf 14161633475) (lf 7231862344203410636812) (lf 14161633475) (lf 14161633475)) (lf 3162411) (lf 1080949679992897564)) (node (node (lf 7822122132367603810436) (lf 116556689080404) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 123709085556881) (lf 774704907143184412) (lf 8634031081983163662376)) (node (node (lf 55528894341157) (lf 1130507969470382092) (lf 55528894341157) (lf 55528894341157)) (lf 15101305037) (lf 7822176175558769311768) (lf 8855355984270085161004)) (node (node (lf 1466419) (lf 765688911594078220) (lf 1466419) (lf 1466419)) (lf 925803) (lf 981868290106933272) (lf 8486457135990288580660))) (node (node (node (lf 95118293082253) (lf 8486511185782886891584) (lf 95118293082253) (lf 95118293082253)) (node (lf 126458200121538) (lf 909818394126663700) (lf 126458200121538) (lf 126458200121538)) (lf 3457353) (lf 774711503340535848)) (node (node (lf 10268876937) (lf 8855491115348650704982) (lf 10268876937) (lf 10268876937)) (lf 14430134419) (lf 981877087072370728) (lf 1035920280117870632)) (node (node (lf 126455112851618) (lf 1130493676758532122) (lf 126455112851618) (lf 126455112851618)) (lf 8265145767599913156766) (lf 8633850929201975492632) (lf 981879285223211052)) (node (node (lf 12148162708) (lf 122055858126942) (lf 12148162708) (lf 12148162708)) (lf 131407411994831) (lf 8264898035527627112476) (lf 1008905279289163828))) (node (node (node (lf 1695903) (lf 1035945568885194824) (lf 1695903) (lf 1695903)) (node (lf 8043708269824413548682) (lf 6493992588950267789338) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3318163) (lf 7822257249148155150376)) (node (node (lf 18143888187405) (lf 1080987064327864416) (lf 18143888187405) (lf 18143888187405)) (lf 1540295950055694418) (lf 12885721152) (lf 8633886968994110799916)) (node (node (lf 129205167038635) (lf 1130496975964553252) (lf 129205167038635) (lf 129205167038635)) (lf 15772475619) (lf 8855274908481676066840) (lf 7896044232040197341236)) (node (node (lf 171528109326360) (lf 936842190108885034) (lf 171528109326360) (lf 171528109326360)) (lf 1666396739890462770) (lf 7822230220953321111580) (lf 8043645209526441345082)))) (node (node (node (node (lf 1335435) (lf 963875879145504832) (lf 1335435) (lf 1335435)) (node (lf 12953567408) (lf 738672811656380428) (lf 12953567408) (lf 12953567408)) (lf 1720444884026638398) (lf 8633995046589074866204)) (node (node (lf 46732801155093) (lf 8855473095452583051340) (lf 46732801155093) (lf 46732801155093)) (lf 14966972615) (lf 3359103) (lf 1035920280117641256)) (node (node (lf 11476967587) (lf 16845947016) (lf 11476967587) (lf 11476967587)) (lf 1558297154224275482) (lf 6641530511643681980440) (lf 8486367059599694495788)) (node (node (lf 62125695672361) (lf 1130534361105285182) (lf 62125695672361) (lf 62125695672361)) (lf 16175128745) (lf 8043735262827291246616) (lf 1053941275965325364))) (node (node (node (lf 83572548509828) (lf 954868682575216704) (lf 83572548509828) (lf 83572548509828)) (node (lf 55530505183301) (lf 999881590581215252) (lf 55530505183301) (lf 55530505183301)) (lf 3211569) (lf 6641602578033813061672)) (node (node (lf 7822230220957885309060) (lf 8855491114249139077204) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1080978823360118928) (lf 981870490002604060) (lf 8265105207707556298792)) (node (node (lf 99517413499043) (lf 1130488178797658132) (lf 99517413499043) (lf 99517413499043)) (lf 14832738461) (lf 756688306993168408) (lf 8486457131592242069548)) (node (node (lf 12148170915) (lf 936825697434468364) (lf 12148170915) (lf 12148170915)) (lf 925797) (lf 1008889887871205400) (lf 8043744285419708792884))) (node (node (node (lf 112710479093893) (lf 1053947873035321408) (lf 112710479093893) (lf 112710479093893)) (node (lf 22012305476) (lf 7674755343157132083220) (lf 22012305476) (lf 22012305476)) (lf 3424597) (lf 7527082322370501181480)) (node (node (lf 120407194837147) (lf 8855446081551400173658) (lf 120407194837147) (lf 120407194837147)) (lf 1744981) (lf 1035920282600914984) (lf 8855491090059883266088)) (node (node (lf 92919941079177) (lf 1130507970409906202) (lf 92919941079177) (lf 92919941079177)) (lf 1004422578034032798) (lf 810731500642664472) (lf 1008900882987483180)) (node (node (lf 12819259543) (lf 122054918258720) (lf 12819259543) (lf 12819259543)) (lf 131407344877774) (lf 7084324429206577840156) (lf 1035926877187637300))) (node (node (node (lf 14026940557) (lf 131948912345160) (lf 14026940557) (lf 14026940557)) (node (lf 44535388921925) (lf 909818395200405540) (lf 44535388921925) (lf 44535388921925)) (lf 3490145) (lf 7527136365566029725736)) (node (node (lf 120956816408724) (lf 1080992560946430052) (lf 120956816408724) (lf 120956816408724)) (lf 14430134471) (lf 9328951368) (lf 837764093523214380)) (node (node (lf 1053944578863022218) (lf 138002266636362) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 15772442787) (lf 7896071238244798824472) (lf 7527136372163099492404)) (node (node (lf 105015911276715) (lf 936856483760046148) (lf 105015911276715) (lf 105015911276715)) (lf 1859795) (lf 810733701544968220) (lf 8855301948771138011194)))) (node (node (node (node (lf 1597603) (lf 1080969471201968192) (lf 1597603) (lf 1597603)) (node (lf 1581232) (lf 909809597496770572) (lf 1581232) (lf 1581232)) (lf 3195149) (lf 963856088875843612)) (node (node (lf 117110136283283) (lf 8486466160781729382484) (lf 117110136283283) (lf 117110136283283)) (lf 1712209) (lf 3473791) (lf 918826689671823400)) (node (node (lf 12013854883) (lf 138004682309742) (lf 12013854883) (lf 12013854883)) (lf 9224371956933029675162) (lf 8633778871607937433624) (lf 918828887084433452)) (node (node (lf 106114751766673) (lf 1130525565817438282) (lf 106114751766673) (lf 106114751766673)) (lf 1925227) (lf 8043744270026546003992) (lf 7896125296833490157620))) (node (node (node (lf 1155211) (lf 8486466149786613104704) (lf 1155211) (lf 1155211)) (node (lf 117111747289221) (lf 738671705165398036) (lf 117111747289221) (lf 117111747289221)) (lf 3522869) (lf 7822194198753371848744)) (node (node (lf 14429642899) (lf 8855419057754612645974) (lf 14429642899) (lf 14429642899)) (lf 5839167571) (lf 85771236130844) (lf 8855401018067335692328)) (node (node (lf 99517413499013) (lf 137999716368420) (lf 99517413499013) (lf 99517413499013)) (lf 69825498701915) (lf 756688308737998872) (lf 8043744281021662281772)) (node (node (lf 1466515) (lf 738671711876317204) (lf 1466515) (lf 1466515)) (lf 827437) (lf 83571340247064) (lf 8634040095779488186420))) (node (node (node (lf 7527046280383705464964) (lf 8855473088855513284672) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 181426532745291) (lf 792727002972291114) (lf 181426532745291) (lf 181426532745291)) (lf 3359063) (lf 8264952085320225423400)) (node (node (lf 6862900449933387776138) (lf 119855223963738) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1531270608053633044) (lf 981879286095626284) (lf 810742495758942252)) (node (node (lf 11342766217) (lf 1130534358689366042) (lf 11342766217) (lf 11342766217)) (lf 1585320401457250336) (lf 8043591147639215128600) (lf 94566456524844)) (node (node (lf 12752142486) (lf 882795696045457444) (lf 12752142486) (lf 12752142486)) (lf 16175194321) (lf 8264916049926136627228) (lf 8634112153373526245428))) (node (node (node (lf 10134659219) (lf 954875277900152908) (lf 10134659219) (lf 10134659219)) (node (lf 990906280989769924) (lf 7453277329477995986980) (lf 990906280989769924) (lf 990906280989769924)) (lf 3506533) (lf 8265006128515753967656)) (node (node (lf 10671579287) (lf 1080992561886003306) (lf 10671579287) (lf 10671579287)) (lf 122609976533143) (lf 116557561495636) (lf 8264979109117012951084)) (node (node (lf 24741897609229) (lf 138001998233642) (lf 24741897609229) (lf 24741897609229)) (lf 1892455) (lf 8486367048604578218008) (lf 8265006135112823734324)) (node (node (lf 1126004372998078618) (lf 675621317361434636) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 8523800679) (lf 8043618171436002656284) (lf 8265105217603160948794)))) (node (node (node (node (lf 11074084997) (lf 8855355995265201438784) (lf 11074084997) (lf 11074084997)) (node (lf 15235326147) (lf 891797398010150924) (lf 15235326147) (lf 15235326147)) (lf 3522845) (lf 8634085118581622439964)) (node (node (lf 117110136316053) (lf 8855446078252865290324) (lf 117110136316053) (lf 117110136316053)) (lf 62128917192777) (lf 810731505138958360) (lf 8043735271623384268840)) (node (node (lf 1351717) (lf 137998104789004) (lf 1351717) (lf 1351717)) (lf 15101305051) (lf 6862945483724127797272) (lf 7822338316140471222316)) (node (node (lf 132504104607889) (lf 666609719791747084) (lf 132504104607889) (lf 132504104607889)) (lf 1126030764498763978) (lf 963853891597418520) (lf 7896161325630509187124))) (node (node (node (lf 1155085) (lf 981890278594658368) (lf 1155085) (lf 1155085)) (node (lf 116561924366468) (lf 1071938082556870676) (lf 116561924366468) (lf 116561924366468)) (lf 3391803) (lf 774711501595705384)) (node (node (lf 2214797333) (lf 1053959967663226966) (lf 2214797333) (lf 2214797333)) (lf 14295916739) (lf 864783496760524840) (lf 1008898682219397160)) (node (node (lf 810742502202318980) (lf 16845947030) (lf 810742502202318980) (lf 810742502202318980)) (lf 123710025195679) (lf 7527046284777389129752) (lf 963864886713696300)) (node (node (lf 3557072917) (lf 10067443744) (lf 3557072917) (lf 3557072917)) (lf 69826572574827) (lf 6346436651858344083484) (lf 981883681524891700))) (node (node (node (lf 1302673) (lf 1080976068271767624) (lf 1302673) (lf 1302673)) (node (lf 120410282221763) (lf 738675003700281370) (lf 120410282221763) (lf 120410282221763)) (lf 3490135) (lf 8855247895680004816936)) (node (node (lf 8043618172539877081226) (lf 1080987063388242016) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 14832804037) (lf 98965375451188) (lf 8043591158634331406380)) (node (node (lf 11879653513) (lf 138002265882656) (lf 11879653513) (lf 11879653513)) (lf 123709958095056) (lf 8633886957998994522136) (lf 1053936879261270060)) (node (node (lf 4362510377) (lf 111061815590986) (lf 4362510377) (lf 4362510377)) (lf 132507124760752) (lf 8855211860285916020764) (lf 1080962875072053300))) (node (node (node (lf 10403111059) (lf 981896875664425036) (lf 10403111059) (lf 10403111059)) (node (lf 990906280989720716) (lf 909820594357878826) (lf 990906280989720716) (lf 990906280989720716)) (lf 3482023) (lf 8855301938875533361192)) (node (node (lf 14966579351) (lf 137999045165082) (lf 14966579351) (lf 14966579351)) (lf 15101255833) (lf 126453166162020) (lf 8855274919476792344620)) (node (node (lf 95119232770189) (lf 1130534359763107882) (lf 95119232770189) (lf 95119232770189)) (lf 15504007335) (lf 918817891968155672) (lf 8855301945472603127860)) (node (node (lf 12953575611) (lf 6493920523659648335884) (lf 12953575611) (lf 12953575611)) (lf 2056411) (lf 7822284264148849655836) (lf 1008908577824047162))))) (node (node (node (node (node (lf 1335429) (lf 102263037919290) (lf 1335429) (lf 1335429)) (node (lf 4362592289) (lf 7674512144379207122956) (lf 4362592289) (lf 4362592289)) (lf 1720444884563640414) (lf 85768618442780)) (node (node (lf 1220629) (lf 1053954470105088076) (lf 1220629) (lf 1220629)) (lf 13893198023) (lf 3187075) (lf 981877083783888936)) (node (node (lf 53330676293657) (lf 138000521560112) (lf 53330676293657) (lf 53330676293657)) (lf 123159665344664) (lf 1080992562758418538) (lf 7896071249239915102252)) (node (node (lf 95119165653132) (lf 1130514569895690302) (lf 95119165653132) (lf 95119165653132)) (lf 131407143297191) (lf 918817893578801176) (lf 1008905279020531764))) (node (node (node (lf 11074183301) (lf 8486457142587358347328) (lf 11074183301) (lf 11074183301)) (node (lf 8338874188302428700867) (lf 7453223273088327909388) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 3244331) (lf 85770363502620)) (node (node (lf 7822230220957885309074) (lf 8634112170965712289876) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 132505178579089) (lf 810733704162213916) (lf 8855392010868080934952)) (node (node (lf 1315079681447624741) (lf 1130514566540247052) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 15101304989) (lf 7895963151853741735960) (lf 7896161321232462676012)) (node (node (lf 3959857203) (lf 792710509358350348) (lf 3959857203) (lf 3959857203)) (lf 876645) (lf 1008889886126374936) (lf 8634031088580233429044))) (node (node (node (lf 112710479126669) (lf 8634085138372831739968) (lf 112710479126669) (lf 112710479126669)) (node (lf 126458200178887) (lf 6494019607249497178132) (lf 126458200178887) (lf 126458200178887)) (lf 3195211) (lf 6862999535715749363752)) (node (node (lf 84122707067016) (lf 1080981566769725526) (lf 84122707067016) (lf 84122707067016)) (lf 14698569923) (lf 1008898684836642856) (lf 1053934678895788072)) (node (node (lf 1384489) (lf 137999850618906) (lf 1384489) (lf 1384489)) (lf 1008928926708973726) (lf 8855211858086892765208) (lf 1008900881242652716)) (node (node (lf 99517749035156) (lf 84671522406426) (lf 99517749035156) (lf 99517749035156)) (lf 131957436268774) (lf 756690506016423964) (lf 8634085131775761973300))) (node (node (node (lf 113260302041226) (lf 1080981565829988424) (lf 113260302041226) (lf 113260302041226)) (node (lf 8634058124478226456714) (lf 909818394529316890) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3375457) (lf 8633913988392851816488)) (node (node (lf 1279039888305635348) (lf 1053968763756265572) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 1540295950055694418) (lf 105562445217856) (lf 8855247897879028072492)) (node (node (lf 129205167022243) (lf 1130525563267301412) (lf 129205167022243) (lf 129205167022243)) (lf 15504007363) (lf 864774696171208728) (lf 8633913994989921583156)) (node (node (lf 171528109228056) (lf 108863463424048) (lf 171528109228056) (lf 171528109228056)) (lf 2056419) (lf 7896017197248293535772) (lf 8265006138411358617658)))) (node (node (node (node (lf 1597579) (lf 1008911876090298432) (lf 1597579) (lf 1597579)) (node (lf 12953567408) (lf 765694409420652556) (lf 12953567408) (lf 12953567408)) (lf 3187075) (lf 8043735265026314502172)) (node (node (lf 46732801187861) (lf 8855491109851092566092) (lf 46732801187861) (lf 46732801187861)) (lf 16040714439) (lf 3383707) (lf 1080956277062434856)) (node (node (lf 12013838499) (lf 138002266390602) (lf 12013838499) (lf 12013838499)) (lf 122610245066907) (lf 7084252369413516525592) (lf 8633941012189639344172)) (node (node (lf 1369129474381414440) (lf 138002266898506) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 1892521) (lf 954846690597830680) (lf 1080962874132201524))) (node (node (node (lf 92368641532036) (lf 8043744292016778559552) (lf 92368641532036) (lf 92368641532036)) (node (lf 55531042054213) (lf 6051225691885624573972) (lf 55531042054213) (lf 55531042054213)) (lf 3309873) (lf 7084324435803647606824)) (node (node (lf 10268893331) (lf 1053958869493825620) (lf 10268893331) (lf 10268893331)) (lf 1080987069898670224) (lf 128653330300956) (lf 963862685945610280)) (node (node (lf 99517413531813) (lf 137998641659924) (lf 99517413531813) (lf 99517413531813)) (lf 8265136760400524181660) (lf 8486258962213521129496) (lf 8634031084182186917932)) (node (node (lf 12148170899) (lf 82473305309204) (lf 12148170899) (lf 12148170899)) (lf 925773) (lf 1035911484024848408) (lf 8265105214304626065460))) (node (node (node (lf 112711552966797) (lf 1080969471202197568) (lf 112711552966797) (lf 112711552966797)) (node (lf 180325276262468) (lf 122055857782816) (lf 180325276262468) (lf 180325276262468)) (lf 3473749) (lf 7822230227550390878248)) (node (node (lf 102814874558611) (lf 1035947767908565082) (lf 102814874558611) (lf 102814874558611)) (lf 46734814781461) (lf 1080956278874701864) (lf 1053934680238014504)) (node (node (lf 11342766245) (lf 1130514567479771162) (lf 11342766245) (lf 11342766245)) (lf 53332689952801) (lf 7527082313574408159256) (lf 1035922479141126188)) (node (node (lf 12013854871) (lf 91270472073252) (lf 12013854871) (lf 12013854871)) (lf 1974385) (lf 774704902646890524) (lf 1053941275965554740))) (node (node (node (lf 11879456905) (lf 8456536136) (lf 11879456905) (lf 11879456905)) (node (lf 44535388921869) (lf 7231889378995314442276) (lf 44535388921869) (lf 44535388921869)) (lf 3514795) (lf 7822284270745919422504)) (node (node (lf 120956816408716) (lf 128651317035108) (lf 120956816408716) (lf 120956816408716)) (lf 14430134423) (lf 1008918476045942860) (lf 7822257251347178405932)) (node (node (lf 1417261) (lf 138004682555502) (lf 1417261) (lf 1417261)) (lf 1053968771877191842) (lf 8043645190834743672856) (lf 7822284277342989189172)) (node (node (lf 105015911276699) (lf 122059079352414) (lf 105015911276699) (lf 105015911276699)) (lf 1859763) (lf 8633886960198017777692) (lf 864793391492759610)))) (node (node (node (node (lf 873787397950750852) (lf 105561572573248) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 13356277955) (lf 936831195261042700) (lf 13356277955) (lf 13356277955)) (lf 3293453) (lf 8855401011470265925660)) (node (node (lf 86321931657349) (lf 8855401042256591503444) (lf 86321931657349) (lf 86321931657349)) (lf 53331750395977) (lf 3506559) (lf 8633995053186144632872)) (node (node (lf 15235080355) (lf 1130484879725854732) (lf 15235080355) (lf 15235080355)) (lf 9224371956933029609626) (lf 8855139800492854706200) (lf 954857684640268332)) (node (node (lf 132504104607917) (lf 1130534361910591562) (lf 132504104607917) (lf 132504104607917)) (lf 7449960523) (lf 8265105198911463276568) (lf 918833286741590068))) (node (node (node (lf 1269899) (lf 8855401031261475225664) (lf 1269899) (lf 1269899)) (node (lf 116561924366530) (lf 91269397479444) (lf 116561924366530) (lf 116561924366530)) (lf 3178809) (lf 7895981175048344272936)) (node (node (lf 14429708439) (lf 1008923970986836054) (lf 14429708439) (lf 14429708439)) (lf 6107603027) (lf 774711504212951080) (lf 981877084455125032)) (node (node (lf 810742502202319010) (lf 138000119021610) (lf 810742502202319010) (lf 810742502202319010)) (lf 69825498701911) (lf 6641602569237720039448) (lf 8265105209906579554348)) (node (node (lf 1482805) (lf 792714907404861460) (lf 1482805) (lf 1482805)) (lf 630829) (lf 8855473066865280729112) (lf 8855401024664405458996))) (node (node (node (lf 7527046286980976582794) (lf 8855491103254022799424) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 113813212455107) (lf 909834886935298116) (lf 113813212455107) (lf 113813212455107)) (lf 3408215) (lf 810740298614734888)) (node (node (lf 8043492070650799079562) (lf 1080983765792981082) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 186922681532436) (lf 94567328940076) (lf 7527082324569524437036)) (node (node (lf 97318121808009) (lf 138000118136864) (lf 97318121808009) (lf 97318121808009)) (lf 193520556703776) (lf 8264952076524132401176) (lf 8634112148975479734316)) (node (node (lf 11946737814) (lf 999889286357303332) (lf 11946737814) (lf 11946737814)) (lf 16175194289) (lf 774704904525938716) (lf 8855473082258443518004))) (node (node (node (lf 10403094675) (lf 8855392030659290234956) (lf 10403094675) (lf 10403094675)) (node (lf 936861435992506508) (lf 8191147092427720228900) (lf 936861435992506508) (lf 936861435992506508)) (lf 3359079) (lf 864783494143279144)) (node (node (lf 12819095707) (lf 137998105640972) (lf 12819095707) (lf 12819095707)) (lf 999917328870719638) (lf 117657073123414) (lf 837764095402262572)) (node (node (lf 3020251173) (lf 1130514568553513002) (lf 3020251173) (lf 3020251173)) (lf 1612353545167495266) (lf 8633941001194523066392) (lf 864790091213045812)) (node (node (lf 1126002723126591642) (lf 5682263784414951669772) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 8523800663) (lf 8264979100320919928860) (lf 8855401027962940342330)))) (node (node (node (node (lf 13221568645) (lf 7896161332227578953792) (lf 13221568645) (lf 13221568645)) (node (lf 13624729795) (lf 738667307118886924) (lf 13624729795) (lf 13624729795)) (lf 3211553) (lf 8855446047466539712540)) (node (node (lf 99516339626117) (lf 1035944469373681748) (lf 99516339626117) (lf 99516339626117)) (lf 123709085573325) (lf 954846693215076376) (lf 8265096200508301541416)) (node (node (lf 29140078370853) (lf 1130493675819008012) (lf 29140078370853) (lf 29140078370853)) (lf 14832853205) (lf 7084306412609045069848) (lf 8265060173910305767468)) (node (node (lf 864788446778294416) (lf 693631317556019212) (lf 864788446778294416) (lf 864788446778294416)) (lf 1126030764498763946) (lf 8265123213309972791320) (lf 8043735278220454035508))) (node (node (node (lf 42334217805837) (lf 8855419045659984740416) (lf 42334217805837) (lf 42334217805837)) (node (lf 127008023044291) (lf 6272631656766815633428) (lf 127008023044291) (lf 127008023044291)) (lf 3547567) (lf 8486276985408123666472)) (node (node (lf 84122774184073) (lf 1080981565830103126) (lf 84122774184073) (lf 84122774184073)) (lf 14295916691) (lf 92368305455144) (lf 8486511172588747358248)) (node (node (lf 11342766243) (lf 138002266505290) (lf 11342766243) (lf 11342766243)) (lf 123710025162959) (lf 7822194189957278826520) (lf 981879283478380588)) (node (node (lf 1387137825643986964) (lf 90170020921380) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 69826572574823) (lf 6641584557038233780252) (lf 8634058110177997701172))) (node (node (node (lf 1695889) (lf 116554944118856) (lf 1695889) (lf 1695889)) (node (lf 129206375243971) (lf 91269800132634) (lf 129206375243971) (lf 129206375243971)) (lf 3359067) (lf 810740300359565352)) (node (node (lf 18143888236565) (lf 123153758847072) (lf 18143888236565) (lf 18143888236565)) (lf 14832803989) (lf 1080962875944468532) (lf 8264952087519248678956)) (node (node (lf 792726454291169416) (lf 138003608223776) (lf 792726454291169416) (lf 792726454291169416)) (lf 1859683) (lf 8855247886883911794712) (lf 7084387492795500675124)) (node (node (lf 4362510361) (lf 114360350474320) (lf 4362510361) (lf 4362510361)) (lf 974947) (lf 774704906270769180) (lf 864793387868880954))) (node (node (node (lf 12013723795) (lf 8855419052257054507084) (lf 12013723795) (lf 12013723795)) (node (lf 14027448523) (lf 909823892892762160) (lf 14027448523) (lf 14027448523)) (lf 3391859) (lf 864783495888109608)) (node (node (lf 14966841503) (lf 16845439008) (lf 14966841503) (lf 14966841503)) (lf 1761433) (lf 128652189450340) (lf 837764097147093036)) (node (node (lf 97318390243469) (lf 1130507971886301232) (lf 97318390243469) (lf 97318390243469)) (lf 16040911047) (lf 1008889885857742872) (lf 864790092957876276)) (node (node (lf 12953575583) (lf 7010429357724455305228) (lf 12953575583) (lf 12953575583)) (lf 2056379) (lf 7896071240443822080028) (lf 8855446063959214129210))))) (node (node (node (node (node (lf 1597573) (lf 1080966173606936634) (lf 1597573) (lf 1597573)) (node (lf 35738356162593) (lf 8191020978444014092300) (lf 35738356162593) (lf 35738356162593)) (lf 1720444884563640382) (lf 8265060165114212745244)) (node (node (lf 29139004497941) (lf 1080976068271964236) (lf 29139004497941) (lf 29139004497941)) (lf 14966972619) (lf 3219847) (lf 1008898681950765096)) (node (node (lf 1297071879269613592) (lf 138001461084222) (lf 1297071879269613592) (lf 1297071879269613592)) (lf 52232909840411) (lf 6198808653873847435288) (lf 8265006130714777223212)) (node (node (lf 96768634421388) (lf 1130517868430622782) (lf 96768634421388) (lf 96768634421388)) (lf 1071983720075411622) (lf 8633995044390051610648) (lf 98962757976116))) (node (node (node (lf 13221666949) (lf 8634031095177303195712) (lf 13221666949) (lf 13221666949)) (node (lf 1613893) (lf 909818393589792780) (lf 1613893) (lf 1613893)) (lf 3309867) (lf 1053928083168247836)) (node (node (lf 7822230218758660702340) (lf 8855473099850629562452) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 132506252353681) (lf 837755301926486044) (lf 954855488435683368)) (node (node (lf 95119098552483) (lf 1130525561656688652) (lf 95119098552483) (lf 95119098552483)) (lf 14832804045) (lf 8043537104443686584344) (lf 8265096202707324796972)) (node (node (lf 1482931) (lf 882782501905924108) (lf 1482931) (lf 1482931)) (lf 876621) (lf 8634085116382599184408) (lf 8855392017465150701620))) (node (node (node (lf 112711552868493) (lf 8855446067257749012544) (lf 112711552868493) (lf 112711552868493)) (node (lf 1035945575865442498) (lf 7453367392674450538516) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 3375445) (lf 7084360464600666636328)) (node (node (lf 1269787) (lf 1008926170010091610) (lf 1269787) (lf 1269787)) (lf 14698569875) (lf 11275108392) (lf 1080956277062664232)) (node (node (lf 3288670245) (lf 1130496975293464602) (lf 3288670245) (lf 3288670245)) (lf 1008928926708908190) (lf 6862999526919656341528) (lf 8634085127377715462188)) (node (node (lf 12148048020) (lf 11141185568) (lf 12148048020) (lf 12148048020)) (lf 131957436268750) (lf 8855193845887406506012) (lf 8855446060660679245876))) (node (node (node (lf 9731940489) (lf 1080987063388209224) (lf 9731940489) (lf 9731940489)) (node (lf 8634058124478159274122) (lf 91270471254048) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3408225) (lf 8855274917277769089064)) (node (node (lf 121506572181645) (lf 1080990361923141732) (lf 121506572181645) (lf 121506572181645)) (lf 188024407908434) (lf 126456722931776) (lf 810742499382820908)) (node (node (lf 837764100167843978) (lf 138000119152682) (lf 837764100167843978) (lf 837764100167843978)) (lf 15504007331) (lf 7527136356769936703512) (lf 8855274923874838855732)) (node (node (lf 34638576050203) (lf 999895883427070000) (lf 34638576050203) (lf 34638576050203)) (lf 2056403) (lf 8043591149838238384156) (lf 8486367067296275890234)))) (node (node (node (node (lf 1335443) (lf 105559827742784) (lf 1335443) (lf 1335443)) (node (lf 1581246) (lf 792716007184924684) (lf 1581246) (lf 1581246)) (lf 3318163) (lf 954848889621086236)) (node (node (lf 99516071190675) (lf 1080976069211586636) (lf 99516071190675) (lf 99516071190675)) (lf 16040845519) (lf 3408255) (lf 92367433039912)) (node (node (lf 15235063971) (lf 138002669043792) (lf 15235063971) (lf 15235063971)) (lf 122610245001371) (lf 8043483061248158040088) (lf 8855301941074556616748)) (node (node (lf 106114751766697) (lf 138004682817646) (lf 106114751766697) (lf 106114751766697)) (lf 1974441) (lf 8634031073187070640152) (lf 98964502806580))) (node (node (node (lf 92369178402948) (lf 8265105220901695832128) (lf 92369178402948) (lf 92369178402948)) (node (lf 55531042086981) (lf 747682210471165972) (lf 55531042086981) (lf 55531042086981)) (lf 3391797) (lf 774711499716657192)) (node (node (lf 10671562903) (lf 1080980467258097748) (lf 10671562903) (lf 10671562903)) (lf 1080987069898653840) (lf 1053928084040663068) (lf 8486466136592473571368)) (node (node (lf 95119098552453) (lf 137999045279770) (lf 95119098552453) (lf 95119098552453)) (lf 1826911) (lf 8633832914803465977880) (lf 8855392013067104190508)) (node (node (lf 1532083) (lf 693635715602530324) (lf 1532083) (lf 1532083)) (lf 925741) (lf 1053925882802765848) (lf 963869283015376948))) (node (node (node (lf 6346382602072256233604) (lf 105561572802624) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1663051) (lf 765702106673135652) (lf 1663051) (lf 1663051)) (lf 3490133) (lf 7896017203845363302440)) (node (node (lf 120409073885339) (lf 1053962166686482522) (lf 120409073885339) (lf 120409073885339)) (lf 186922681647172) (lf 92368305897512) (lf 1080956278002286632)) (node (node (lf 97318121824393) (lf 1130517866014703642) (lf 97318121824393) (lf 97318121824393)) (lf 193520556818512) (lf 7822230218754297856024) (lf 1053936877919043628)) (node (node (lf 12819161239) (lf 765702105733611556) (lf 12819161239) (lf 12819161239)) (lf 7584211025) (lf 7822194192156302082076) (lf 1080962874132430900))) (node (node (node (lf 14026940553) (lf 1080990361923141704) (lf 14026940553) (lf 14026940553)) (node (lf 42336231399437) (lf 7453250307880231714852) (lf 42336231399437) (lf 42336231399437)) (lf 3391845) (lf 7896071247040891846696)) (node (node (lf 990878240020267148) (lf 131949851967588) (lf 990878240020267148) (lf 990878240020267148)) (lf 14967038103) (lf 112159514984524) (lf 7896044227642150830124)) (node (node (lf 26941055131685) (lf 1130500274902138922) (lf 26941055131685) (lf 26941055131685)) (lf 6778560549) (lf 8265006119719660945432) (lf 7896071253637961613364)) (node (node (lf 105015911211163) (lf 936859782294929482) (lf 105015911211163) (lf 105015911211163)) (lf 1728691) (lf 8855247889082935050268) (lf 8265060181606887161914)))) (node (node (node (node (lf 9463472261) (lf 7822338327135587500096) (lf 9463472261) (lf 9463472261)) (node (lf 13624713411) (lf 6051225687487578062860) (lf 13624713411) (lf 13624713411)) (lf 3391773) (lf 8634058096983858167836)) (node (node (lf 99516339658901) (lf 8855419056655101018196) (lf 99516339658901) (lf 99516339658901)) (lf 62127843418185) (lf 702645114081869848) (lf 8855355982071061905448)) (node (node (lf 12013887651) (lf 137998776762380) (lf 12013887651) (lf 12013887651)) (lf 9224362949183415074970) (lf 6346436649659320827928) (lf 963864884029227052)) (node (node (lf 106114751733905) (lf 1130534362313244752) (lf 106114751733905) (lf 106114751733905)) (lf 7181262891) (lf 963853889852588056) (lf 8633995059783214399540))) (node (node (node (lf 1400971) (lf 963875881829974080) (lf 1400971) (lf 1400971)) (node (lf 112163408068740) (lf 108861583523860) (lf 112163408068740) (lf 112163408068740)) (lf 3211577) (lf 8043555127638289121320)) (node (node (lf 963857191877664914) (lf 8855446079352376918102) (lf 963857191877664914) (lf 963857191877664914)) (lf 6107619411) (lf 810740301231980584) (lf 8634058103580927934504)) (node (node (lf 774711505958748292) (lf 138000521674800) (lf 774711505958748292) (lf 774711505958748292)) (lf 69825364451415) (lf 7084324427007554584600) (lf 963864884968865836)) (node (node (lf 3557187621) (lf 108861584375828) (lf 3557187621) (lf 3557187621)) (lf 1957999) (lf 8855491081263790243864) (lf 963869284760207412))) (node (node (node (lf 7527046286980775231620) (lf 1080969472141819968) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 120410416455883) (lf 936856484699570244) (lf 120410416455883) (lf 120410416455883)) (lf 3424599) (lf 8486313014205142695976)) (node (node (lf 8043618172539944263818) (lf 1035951066443448416) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 14832804051) (lf 1053936880133685292) (lf 7822230229749414133804)) (node (node (lf 11879653541) (lf 138000520839200) (lf 11879653541) (lf 11879653541)) (lf 15101321425) (lf 810731502521712664) (lf 8855473077860397006892)) (node (node (lf 12752044182) (lf 96768164429872) (lf 12752044182) (lf 12752044182)) (lf 132507191877809) (lf 8486276978811053899804) (lf 8855491096656953032756))) (node (node (node (lf 12013707411) (lf 963882477154910284) (lf 12013707411) (lf 12013707411)) (node (lf 990906280989769868) (lf 8191237164420267802660) (lf 990906280989769868) (lf 990906280989769868)) (lf 3457383) (lf 8486367057400671240232)) (node (node (lf 14966579355) (lf 137998642511892) (lf 14966579355) (lf 14966579355)) (lf 1761493) (lf 128657491050586) (lf 8486340038001930223660)) (node (node (lf 26941055082509) (lf 1130517867088445482) (lf 26941055082509) (lf 26941055082509)) (lf 196820501061730) (lf 8855301930079440338968) (lf 8486367063997741006900)) (node (node (lf 1564735) (lf 6051198665889813790732) (lf 1564735) (lf 1564735)) (lf 7986798679) (lf 8633913981795782049820) (lf 8265123232001670463546)))) (node (node (node (node (lf 10000375941) (lf 8043735284817523802176) (lf 10000375941) (lf 10000375941)) (node (lf 14161600707) (lf 91268860608524) (lf 14161600707) (lf 14161600707)) (lf 3293473) (lf 1035913683048103964)) (node (node (lf 117110136348821) (lf 1053958868151599188) (lf 117110136348821) (lf 117110136348821)) (lf 132505178595533) (lf 83572212662296) (lf 954855486690852904)) (node (node (lf 55528357437477) (lf 1130496974353940492) (lf 55528357437477) (lf 55528357437477)) (lf 14832853197) (lf 756688305114120216) (lf 918828888695078956)) (node (node (lf 1080961228892078224) (lf 76974941011980) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 1126030764498567338) (lf 981868288362102808) (lf 8265096207105371308084))) (node (node (node (lf 147337511141389) (lf 981890280339488832) (lf 147337511141389) (lf 147337511141389)) (node (lf 117661570228418) (lf 6493992585651732906004) (lf 117661570228418) (lf 117661570228418)) (lf 3375433) (lf 8633850937998068514856)) (node (node (lf 10268893333) (lf 117656200708182) (lf 10268893333) (lf 10268893333)) (lf 14698602707) (lf 954855489308098600) (lf 8634085125178692206632)) (node (node (lf 15503532199) (lf 138004682424430) (lf 15503532199) (lf 15503532199)) (lf 122610245099727) (lf 774702705502683160) (lf 8486484153190006341676)) (node (node (lf 99517816152213) (lf 107762206965828) (lf 99517816152213) (lf 99517816152213)) (lf 69826438324327) (lf 7084306414808068325404) (lf 8855419039062914973748))) (node (node (node (lf 1302667) (lf 1080980466318344264) (lf 1302667) (lf 1302667)) (node (lf 129207314784459) (lf 108861986177050) (lf 129207314784459) (lf 129207314784459)) (lf 3391835) (lf 7084387486198430908456)) (node (node (lf 18143888236557) (lf 8855473106447699329120) (lf 18143888236557) (lf 18143888236557)) (lf 14295802005) (lf 981886982677020730) (lf 810742497637990444)) (node (node (lf 58827831877675) (lf 138004682096672) (lf 58827831877675) (lf 58827831877675)) (lf 6913040483) (lf 810731504266543128) (lf 837768491569725492)) (node (node (lf 3557105689) (lf 122056931868766) (lf 3557105689) (lf 3557105689)) (lf 811091) (lf 7084360458003596869660) (lf 7822284280641524072506))) (node (node (node (lf 14161207443) (lf 1008918473428697164) (lf 14161207443) (lf 14161207443)) (node (lf 14027448519) (lf 999913477626380368) (lf 14027448519) (lf 14027448519)) (lf 3506547) (lf 918826688061177896)) (node (node (lf 35736342732825) (lf 137999716253732) (lf 35736342732825) (lf 35736342732825)) (lf 1843413) (lf 16107044964) (lf 864785691287486508)) (node (node (lf 792728653582860428) (lf 1130514568956166192) (lf 792728653582860428) (lf 792728653582860428)) (lf 16040911015) (lf 1053925882802536472) (lf 918833285130944564)) (node (node (lf 12819325087) (lf 7231790286609372577804) (lf 12819325087) (lf 12819325087)) (lf 2056413) (lf 8043645193033766928412) (lf 1008908579568877626))))))
set_option maxRecDepth 524288 in
private def p16032 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x24be1fd83fd03ce121c3fb834d12bd02f605e802892570f540d040db81b607521ebc28307ad1fe610387e2890f0fec1fe81e708061fe21ebc3f907ad1116243844484cb00e4132492987f60fe4133c03904cd249610387e88c2f0a3c30b47ff927e262a3adc99107fe0ff41ad895b069a1ffa37cc92503061ac60b886b0831305bc0c446e99276254a1c2c3f907091ac610381e70dd1185e1fc861688fb122423e83e28ccb0f640d04385870a0f2a313c3f906fe0f2a30bc3d5078d135e01b8af688c7016c0ce442795ba01d4078411591f6109c26b892b022a051449b442789ae24ac06188fa882b109c231841489af135c042811507fe0fe433281db01d6185c109860306020234413461787fe021426b866501d606ec4a183fb07f20bf4181834112a2172c48e86270c2e0ccc30d45cb806601a40be85ca8ccb02141f481c309ae0fec1fc87bd0fb20bf418187b306820cdc4a844d7810a135c33281bb128624d447d466587f2156c05d894089af0fa40e1445f83ee083a1ebc3d7078d10ee185848f027f122422f411587f20ff408a86650d9a04fc0fb81f909ad04fe09f894101b624c209fc93907f20454494852f07fa19941f486f9091e122421d845f0d6202140e1813f0cb11ac61fd83f9022a1adc366875b01621ac415b8337061524a649c8115017202ec3ad80db125623ec00c896300511d6e497892d12511d5622d846d0929112624484488df30fe436682fd06061ac457786be89af083c33c413f834a07a208ac11515b204fa0aac3f907fa05aa09fc115027e05544a2894b09ae0fe41fe8af70eaa1be43ad81f9041a1c323aac14d0301135e1fc80370066060c26b442387d2074208ac13f084604544a4413f82aa0fa41fc83fd12662aac56f80db01ea08040ea818f033204fc3ac83c515521d5256fc15112892aae49983e907f20ff43ad818f040203e40a881d492670fa4570442387fa03d456f415587d20ff4211815501b603d40ea820104260ff407a813f0402036c1fc814903320f1449f8af3155624cc09188e5077a23aa579c3f9075e23ca0aac16d1542251c0ba815495df0fd419a840882ab108c0aa894295c705340ea4423927207dc2118ad902da0fe41fe8169128d108e0fb842315c60fa40a681d095c70fa44a1816f12922b860a881d08847036c0fb842295b3036c211c3e903a5055647d83e907fa052c0aa84229273252c49c80db81e6036a555c3fd01ea080407a80db125a0fa41fc82130332070c0ea813f0fae0f143e98aa9877a24fa4b0c28307a60f1a0c4c3f9022a062431f83a50c7524ee4a38399129906260c4893b081a04540a389611202006c571496380b62b8249dc18907fa24ec56f4345868a23ea49dc3f900c603e41e5837f15b1045608a818907d20ff4211c1d501f22b7a08ac1890846084c09f8114926f006401744d180ce1342496c07515d5247648e892d122a037448c492d81c6037c495491d925a2504070891a89172474245891e926b006c555491d82ee05c44b1491787f60fe44868aa9121510e62468438891705bc48e4413890e104a208c411091610222e5c021009d10b621684d085e70a2c17944d18066005c027442d87fe2bbc215c3ff002e00640774423884603e45794423881a2b62179c3fb05e60d2a06dc03501b510362068af11542108c0e789348847103457883ff07fa108c1098201039e03d4076891702e224c4497820901be172a214c03f031a104c243842a8847073c49b440d89a224fc57c8af301f20534211803315ee04240108937026e05b449882090819108e0108145005a23e2207c40f085910361fd83f9031a10a420689351276108c5548161073224f2268c3fd15be03e449980f9126e00cc57b8afb01f206040b78213126208242684afb81f224d257cc3fd00b62b7a57bc3fd07f204440b54af5831e00b2579c3fd15bd2bc61fe83f90306061c01b810b02d52b861fe8ae0927f24fc0e7896c894f0ffc1fe83f9006600d407684af02be129a577c0eb017a00aa576c0170059035e01a80d695d703d456e4aa187fa0fe40b4c03702d104ee01c8aa081b70ff41fd80da826b04d4002813a95d300d406dc07b01b52b9e0ab821295cb04240a14ae387fa00b402d8ae180da2b7e109820095bb0ff41fd8adb806a036a56cc3e903a904561fe83f90796018c1004113822604541f84aaf86562aba56bc0b103a92b5606480e4885f12242174ad3812e2b3a568c3f705c52b3e0d381c2959b03f41004acb83b61b7a564cabf06a12b1e0818350958b112c1684ac38352070a560c34f157f11242448466957b0ad41684abb863e100255cc2a507b5106620c844b8906112a55bc44708bb123422e4ab585c6111c229c48d08a52ace0cd80649563003c008836c955f011407642af863e097c13942a9855201741574aad85660b3a555c159005d2aa601c8285043a099a0fac3fd03e92a9e0d481c0954b018400a410d821a043c1f84aa3850a08fa550c28704cd2a7e1478064953b0c8c13b4a9b8022086410d80a9037e0fc21a9c33306a52a6603980a2952f0c8c13d4a9585020ab2549c06d02aa00b2548c08f025600521a2c90d060e24421a0c34500c60d02547c32b08012a36088816688df12242374a8b86461002544c3ef01e603d40e94a87891a122a542c08301a90af615d82bd0029) (q (ReplayFast.packedGroup 6 0x276a092c327080100fe01f8a7b024a289c532816114d104960928145007e01b4576412594ca29ec5348125144e00fc0b0c40f01be0582092c03f14f605b44b58175024a29aa0bac01700da172c0be8a8f00a5049620f81750249107e0618a42883b03f454f4415814602ac03b81c088270d8c1ca440f829e29aa0b6c06d02d900fe01f8a7c8433086411c421b851e0f220f3c1cb07e105860b98160807f299401f8a7a831b043409b416d802e00aa01fca6902da00fc4ed4107885a0e7a01fc145028e29ac00d803f017224d201fc20900ce289c06f8107083a104c0b8803e80cf019c016416d93b629a40b68a2701be08240b8842882c300fc20a816082db081c05c80c314d2082400b806714860374083841f081e06340b684d103ce014a10cc21b04320fc2092c1bb02c20494210842488db110c1a7446b803600aa22dc0271535115e04c8a90889f120c22b44178912105a210c481084110f62428478886710f4219441b887a106a221c46d08d510b6236845a885711b4227442388f611da1f1c47b08850f5e23d84708743123423a439f88fe0f8a1cec067002e00a2131c03904c5015e019805680a700cc029439b87f20e720b5c03702d5059e01b8166872f00dc54641f387fa07ca189c3fb06250e561fc83a0862b0fec18a431787f60c5a188c3fb062101460198050809f00cc0274055806601521c2c3f9073d0c661fc839a83e30ff40f842fb806a2a1206ac03501a9034e01a80d281b300d406c42f387f60c6205ec24f0179094610e8aa2840f005c033802a83cf0cac075415f86d2005206dc34706920afc18b40bd87d2036c05e4155866a1cca05ec06f07d20ff40ea80f90402240403680bd006e2a840aa818f000a17d205ec90107d207540f3815f02b60ffc076806d07f202f448e84ac83cf0fa40ea842d00de03e4036801707fa2bd4100415f80de057c30b893f0732259a0afc3ff00de03b4480806d07fa0fa40ea80f90402079c4a08951128e1ba448c83d704ee253c1ad834d04da1fbc303815f123a1c740c780bc83cf0ffc03780ed120201b41fe83e903aa03e410083fb07f2094403081e712ba25541838399095625b448e83c7033202f20f3c3ff01da01b41fd83fd03ce0c1c25584df01be247448f80bd02be063c26941e780c20fe44bc81e7040e249a128c06f07d2075407c890100da01944b3839912da0a344b440bd803202f2103c3c701be065425384a280df2b6403741e7923625e20a7c01b152501be21184d71262108c26b83f9029e079c483898512fa25c410387ff0732094403782f3005a006400d801708560604245891d0bb10bce0a9890684a3079c4c2842309ae25c40a782070ffe0e644ac897d04220fe41ed898707a2082442a420787f2258426b89710c4e0a3c4c48307072e23220f3c14f0422108c26b83f907fa0944486897f12b625d4358820703ce005c03387ed0fd21bc4179899507760efc3f586f90fcd0946211814f04220e1427082fb072a079c128815300de00b2243c109026d0e56037821109ae25bc4bd8955040e121c4aa83ff07f203b43f2891e85f7108c0a78211070a054c211814f04220e1426b84e1072a079c12884f7005a0fec02d805d06960d1c17d802e872b0f6c1fc896f12f625544bb820707a20e5442a44f7907224bc0f3898112ba081c3f1425187fe0fec1fc83fd0032005c215801d123a09e42f985f704a217c2270c423029e08441c284d70c4e017414785ff090f005c0a9802c870b135c48287f90fc20bce1478626829f108c179890709ee0bcc4c2842309ae25c424387ff0732241c036814f12b22bb430542f3870a138449e82f3131913de1ec875a89c3108c1c2848709ee01b43fb81e709c20a2c4998381000e0902270c3f907fa13841cc898e8fef053c26b897312721fce1c081428eb701b40a7820f034113de26b83f907fa244c481839903ce1382243c617070b108c26b83fb07f2121c4c2897113120c1c1c287ff073213da1c2c385130517d60608028890f108c26b83fd090e256c4c9897503ce17d44ca8403041e08143f645f5921a01b40a7899312b60ffc1fd83fd07ce0f5c1c2835b13221d6c1a687f7066e1fcc17a80c10052006400b842b123a17d2243c42309ae2484107848712ba25e40f382050fc5121e183883f03ce121c3f1820512bd20fe1fd897b12aa100c102883e9243108c26b83d7124201b40a7820f12550e1614683849243240c0f3893a85e703ec17947e387f60fe41fe87e30fd20c1c48dc39913311f9606f83950c051f861fc83fd1226240c47e839903ce249237cc38b00591bc61fd83fd0fc61fb44868993066e0ccc3f089230fc91ac64ba897f07fa1be22ffc3ff07fa060c07685ff03ce2484378830712ba1ac449346f187f60ff43f186f1040e05c448d492187f60ff44ab89211302037c18385f28bff0fec4b7891f12aa25e406f8207060e17fa3fcc3fb07fa240c48288fd068a079c3fc492385f600aa216c067085920e61ff835b07f625bc4aa897912ee081c183834d1071182e4c3898507fe0fe4491827701da09b406f860a925f0c1c243892e92770ffc1ad83fb07fa0d14488890f11fa0d343fb493980da0014499c15b005924c64a68947072e0452464c98912b20ffc1fd83f906b6261c1a688c8925f26641ff835b125e265a374c6e90229) (ReplayFast.packedGroup 6 0x9f613e82648947128c5564aaf84520a54560895695570cd44c6486387e6218a554c22915592a9615a830a8fcf0ad43f34aa3850e0d2254dc0b703ad2a4e14c829b0efd1f0654887c106621eda548c33506661eaa4c1c069033d03be01a803301dd23ae15a89828eb307ec107474f8eb20ebc1d5874e8eb323ac1d9875891630ccc4584a8d8246048431c436786ce0fc2542c01f00d2013a4d8c329124107d60d789b100ea07d253ec1210c7918de091863694f70cdc45a4a6b87da07c2534c123024218b2532c08b05a1298e11682ce94430e945104a6187661b8a4d8c1af03ea26c406a49f793ee11ca52fc1210c85295e19a840486c30d841df83748e5b0e94396442d885a0fd4159833505c50f861f081bc8a6f077c29b4a4383b618ea513cab3042528861d487088e431c8450dc6e307661f32390c3a50e41285608180ff0aa91c861d486de874f0e9c3904885835e07ec0f94721910a0ecc1d88720910b1d3c1da888494230c6c20043a7874e0e941d4871e93ff09f41ad49f788560b524edc7cd138b0ec43cb49b1835e26be0ff81f0935709f4156499f820603fc2d2497992f21802289c1030a2522c619a88b0933b004400380a6919b0efc4664999858200524cbc29312912656195892093270c8c150835a932310ac239498f83a62466079807b01a90f861f082d0891b123448c498d87e60ef4202498b831e084a452c8ab077a22924c4c3fd035e0fc24c3c3bb077e229a48cc2b51231261616183f09307246455b82ce93030234045850c92ff117423248a9909a076c36343b9877222a24bec1f90fe917de08185f692ab08b4556460b811a040c4aa860a880f0ef4203497b87561f1a4bcc1010ae125de1d2882692eb0414285435582060d5420b80e4822304440b5497387460e9431144df863e137a4b8c3a3074a236a4b7c3a3074a22823ebc7d70f9a0e8c3e747d787560e943eb492b864a24aa486c3f31219246e18f891a819f0c84067495381ee254a4a4c32b129125861fd83fd01b200441fc80d700c6099c07a806e80cf0dec4b04017802e019a17dc0f705f5033e0678314925f0fbc0ea406b80d6015207ec0fd068d2236497888d075a0eac442488d925e23ac1d8888c925f0e8c497496d8f0e2174046860492d70234225467f845e08b433f410b821604da4b4c2b90625259e1b380148b7b16f44b385c9024217524b3c11d023e17aa2dec5bb0b8a048c2de496187ca0fac0a8895f8226050a4aec023009d24ce036893292b70cac0784959864e0b824abc2b5059d2556224846706a9254e18780d486b30d642004951863e09da486c3bd06e9240e08183548313062448140bd817a24324a7c9ef04de26aa1eec3dd06e925364a68a5f01c228824a6c0e301ba286a4a5c25f06312526026827a928f02a40624945928a26c44cd80df135d25164a2899f01c227124a2c0e301ba26724a1c1bb06e125061598ad0927b0b7420046178c2e1192236c40908da125249dc31d0801041e1fb810715a124e61598ad1069e24d622984649267056c0184241954a0902498c05d07950cfe18f8257067d24be1d383a5110d24ae076842900ea2b6a445c88b0762239a0f4c0c703d1249e493892b0a22022c307492b810e02342c649278aae17ac04487a0924b02dc00480649247050c005806492430ff4200491f864a0d6a48ec0ed01d6007c029491b84be09e248cc3330611241e0268182882700e401b8412919304b40bf483f907e28541358a10907f09b41378a568fd70c8c3f54839873e10ac16747ff865609da3fcc23705c112a6019803509511fde51980df13ed1fbe3f7811d024613223f7c4b7023e136a3f5c03900660a8413b44a9864a03b2252c039006a0c743f5449b894a12a424d808d093912a6044808709b1129624b84a5011612a2219c43308a11fb60198037006a285c530817114c51fae15c83168fd300cc01b8195030514163f483ab074a14123f4c4fd074614020a7c14f04251f9e199830a8fcb00e401a82bf062d1f8e08881428293052424347e1821205240a146818d3e1a44115868087bb0f741ef82e2822f045c08c83f0880f0fcc203475b82f2042c0b3473380221ba415e80a28df309b413589fe8de3009405346e986ca0fc2358c05d02860014016423b850a08ea332c06900a5189e195804d01e1185e54384048c170acc168444b8566112a303c2b3066a2b2416845ff866a17de57785f586a2110e221849488972bbc168844b092102ae03a80d2814b02ac00180a4882f105c23345f388be2bba2f8c3fb0642100211dc21d048108d611a800704751766199835089ef06a40fa44e18566112416744df87f61002269c3f9080102c605882f4895b069c05881d28957058c0fa44a7863e097c18844a388920cd4233834e891b0ad4230cac508c106660cc8212891704b4207448985260d3a242c195042508460ca82108907058c1cd448182c607c223fc18f041911ee1958aaf00ca11e601980ec88ef0c7c18b447584ca099c10b8a9688e30d8c18c4429864a03c219fc33f057e0c42186c0f300f6034a17dc30d05f50076036801d1265109609a81370356070a041c0d301ae020c188415f86d6057a110c3290801087e110821f07e110861918272883f0a34120440f834e07020bac0710cc905b6192840082c30cac139403f807e))) (q (ReplayFast.packedGroup 6 0x24b607680f1125a10021eec3f708a60e841ee431181a6036407b831084db27ac13689e88d0320fc52a467f8cfe1a043494999804e267411c403b807605bc527817714a52456002800f01451a06340867f04521a2246ac09d01220d920b8c17702e229b233fc67f0d01233e0118218919b01e44cc4367834e1ba41b340d580ea035210fc21f0485185e19986169197004c0b3487d801e000c09b460d803600ba0c2c1630309179e46988cd119d100e52f87ba87a308cc4ac43c59686103a1c1c1a715ad05260d3840f159e08340e88025029102261c18089011617ba1c1c611010e1e9a1b5c3270c1a021c3ce43278112022c2f342f390fa0ec446842ab86622312146c8cb15ea2352145c3ef03a50a260e881d3041a019c3a5828484ff05441064247867e0f220b2c1630729054e00a836b02ca01de12f839480a304cc05081c4803f07040e38077003e039c02883270145044e176811281670f141e48289072901ee12c84708063266c4f98a01018201ec01882f1016d01fe20082ab06460ab203dc9f300f627e203ec1f302d501ee500807b13ea073c4fe807d00fe24541f880b30022003c1c18143051a08741238a09140609fc1458a05140e0bcc1e8830708060e3c46a4031806227e208bc11702d500c60a989f3133602bc02d803082a7054c4cd428d851a091a1e8c3d102a227ea507c07d162d282e02180f09093070456786f9804a028a2d6c8490f9607742d645cf8a7e17261da85848a770ec429d42eb8d4e07e4331417385d60fc20b7c5c902e605bc50745c9941605c452845098a121be42e7808b0b911be604380890dad142629e8509011a14d22e1c6f9149116fe2df8a4b04de28122dfc27104d6280a283c5bf0a0d118615a8461061116fe2e18105020216fa2e1c67301fe170a283c5290a3a040c28340818102034a37fc3b30dfd26ee3238a690ce9218e1fa8862935b26b44dd4a2d86060bf41a040ef813e0ca40774a1f8826141250ec033006e06124f0c0b703a5036e1fd806100be00e401a80da93a305cc0b88a3e8fef1fdc51640e1943a296c0708a32934b018402f84a505fe0bdc1a149a381c2287a4a6c94d146126864d189d1134205bc4d249d182e205cc4e849cf807200dc1ca44f7806e00d427b49a39346273c0bb89e088ef0044162847716920c425afc04d032a2bc454743878fc6019c1cd4251870e094418c4b5d87661ce25adc3b30c552a361d8854c90ef194c3e1811f0db904765468745023a1aea2d5c3ab0b21166e1d583ad10ed16562ca859b0b552d661b1839a96af0c9c2694b558322061a5a9c38703920fc25a8c3ab0b51033e12f80ce95fb0fec49d4a3787ea2bf42044a35955a0acc55a4353957a2afc1a942e186520b82210c2a10841286607180dd1431091613f824492fb20d44be88c4946328c45004a2f945e27e2518ca3701be28c2517ca2f01be28d25a7c0f503de020a5a6c11702cd2d2e47b8400969303dc06949ad817626b25a3c1cf04152c9e0368212850b01ec593421d850a08741234b45826a121c5a1c1a7004a070a5a0c25f08ed2cfe1988350963b022416a4a73834e29cc58e4b3d813e2b3a249c1fd041505a62118492823305a40b38119063125a618e8968967711242204b39811a0b5259bc3ed03a92cd6241816314d52cce567813896130134584492987fa24a2399c0130e652cc609681c0861703241854b2f825a2a9a20cc2b501120b4420c8ad4965b05ac0c24b2b87360e5c1c34479806a11e2594c0b303a902b605681d48de303c407680750de12bae01380a694e7042456b4a2581e203b40488a248dd3069c3744a6f865e1022512c035002924165128a7302e229ba1a4c03915d50626482806f031223fa140c2810691067602c819c884f100421380ec81b7036c18a4b2781e602da592c0f515b52c8e07680f1006a24a403a892d004e01bc575c217002906261fc8169031124a6009800f07f62b6c5758063125201ba590c3ef03852c7e0ea81d101f202da151c05b05452c760a18ad695472a8c18b4b1b834e074258cc1a707e12c3e58783f0962f01fc1f84b1580b60802589c16707292c460488014835b06ac0d68014961f06c4587474b85da0fc23a1c74b0e860cc439d4b0f83660052065c0cb01d50b0e16181b307e12bce15b833715a11ffe02687fe8b470ccc328459d83ba19722cacaf30b3a0cdc2ca459b8b460cc42cd46a9866a0ccc3544b0d80ee01e41f84b0b836607422bcc1db03be15e2584c32b04f12c1e1fc8a8e88eb07e42034255953a11d412a813a842b085412148b3856a0acc4594b0585661aa2581c2b5056620b2202c3f515fa1012151c05d06950a76151829d00c92c061d986d692cf0fc41b2c36512cd0d9e1b3801495ff0ecc36e4afd8eaa0b9252fc3b30db5288616086e88e0f0ecc383470d87662884386472d87661cb242dc12314bd08be117822d10b52bee0ed86ba88770fd415b833708761022025c04b12b52be622a82e48c6f048431b45f58bea102252fca5f0dcd2bde01284868e9f1d3c1d183a9074a1d4230bc61706a12bd6199833511650556199815495e70ccc19a8592907720ec0ee859e95db213c0ee85b295c3077428b4adf932a0e9a56ec11f0a312b660ee85b09593004c1644ac581d603b400f80a6958301741a44265850e099255bc2c107e1) (q (ReplayFast.packedGroup 6 0x180614d887e825b2854096415d82ba267c4bc8840835b0fbc0d6433b86360cea1e8c19507a1144e1508a9684b70c7c12d41eb87fe144a08bc1eb022d17a60d3884887a3055c5a2438782a20e1a103caa1169905763008511020a1862096c9750bd10446597818f0221011e0238b54822304b40c08111166204b40ae8207022e23220d6c1ab04ee0f440d645fd8bfa20724d1c2b708f90086010866582fa1992472c3a311c922c645888c6826328bc50c89a314b904a651481310252286a514c1c1038e02740d64a1b835a1d440e14a178382070c37cc87d0df125460d58950942706b413b81c29423255c3df431786360c5a507c1a5021128361f4816c941308a444340f1961a028a010c021004a03c21adc3ed13e9016e02d819e86770cec1ad42a583fa02ba14fc2a5053e019201ec5110b0a00f429f4a0783f217d2502c2b3066a28da501c20506a128060098007026d27f6001805285170a2c4af48c78f9a231a08cc119070927de1d2863e93b718dc328498f80b62b02467c1b50cb90fc61fd82b907e10af615e8b0e89c3138424740af815e075a0e6c3ef039a0bd21bac00706e921de0ea81a7016e01cc0e142778142276a0f9c1af10ee07ca139c273119e09da442c1af03f6263c44249db812600524e8c337056e07440fb8a36815b06cc05646e381920ccc371496783f20cd42fa41bd856602340de82d088af069c567845703810b061608966938b0ecc31749a987f6284248cc3f9151507c61e1806483b306bc11081f103e62bf43f1891903b1269e0ef85648a9707840ed854a92ff077428f494f83c2152a3c3c1db0f0d14e60cd8ab884e30ecc29c4197832e0192136c09b159d09ae136894f04d609c44d4495d92ba19220bfc1a102fd2576091862e92a324540e248eb80d2015243bc28503a501ae035805500d20f6a41fc25f0629020e04183148fef0ec44044719856a022c0de8a6484670ecc369413b800e04ea117c363165507be1d583b30e31054e0078ac881a308c4119815280832d0406884a704be07bc1178385083a0a9402089508fb3058c53581648047008c157421b843607bc5a0421b84be01dc1c283630435033e25380cf07d608de18f825f00ee2d3c18a4153846e2d0406881528f93057c1f847b9957e2b1a021c0430fb11d4604e8b10896701cc05b42e1941e02da136c26d134d027e04f8b2105c112c61af89f706e112be4a583eb094d04763a883b5110d038e08e887681bb03743fb40e187561e9a06ec0e101c6037450b42c78f821f243dc414b83fa083a084cb39011a06f200dc14b0036183408480c3166509be5148a8304de2a0206ac03515120b1c06a43bb895e12c41dd84b289ef017c27b82008d03069c0e945fd856e207a163c3fb07e20b1616382c50029088e11186e88bf720fc3408a1304e229622fcc3010bf617e430085fd045a0f8e22683e3049522262168495155517f62fd82fd0bf225542fe42a7854e0f6a42dc8db117a0cd447748458f9e2b6442647d982c6060a0f6c037153d03d607a81ed01011f4e1af812106e11f263e483370f591f3653d88dc8f8b06d432e87bd823e048437347b381121454046855c8f4b2744018446386360ce418a40f981f2083c231479781d203c41908b2480e301c4156478b84ee25741394779955a2cec1244775856e0cc4083476587e60ccc2044733820210622eccabf0bb11b8e552897f158d162e019817e825f0eb41d588888153004400380a8824f049c097801486d70dac2c5808d0aa51a5e1d587988c371a4c1d586968b1f16341d2858e8ab7180c1d585578aae156a301c6030cf61dec0ef85768c07180c29881dd0cb5180e0ed81e10ab917b62f685b1074a16da2f6c3ab074616ba2d3c58506130eac2c440ff8612211430d80ff0b4d10ce16a843313f515c60fc8a6e837b10cc0de45578aae19540ee852a8aaf07840ed85568ab71dd42b881df0ce9045e1f483ef022d0c5e188831688ef0fd452b425b84b611da289c3fd164511b61fc816c81e703cc5744375801a1cca0dac1b510b506261fe818881970c8406543098612040408286028613144c2ba42e3869e0c24149824f02c1084619a846c822b276c10887a50fae0c0408a42118f161f34108832b06ea1f1411683b30dc601342f887bd0fb2255c47583330892093c233848904ed08463eb82e3022b156c08a877903c20842171c5ed05fa1ecc1c487d307ee1ecc1ba87c5022a1de43ec8335158e11a4227879705c60adc3de4659832e084a08ac7d7022a1f32108c38f0cb1045608a81fb042104561c487d3022a0fcc3ec4115938a1e2c3b283750f8a04543d2822d1402156c17e87b3146a0cd43ec411593fa04540924a0186ea1f144fe85ed0202045420c8abb0f7927f650d8b5f13b51e5e1fd87cd07622aec3cb4211842229824b0c303016d0dd63eb89db06ea0a84191891f080204562f683fd07f6258408a876501921ef21bac2f907121ecc17f87a505661e2c19787d315a2115422489550f990c661af837481cb02340724023846a08e40118a9c82df0f2418c403b807605bc50649fb834a06f24fcc3fd051306bc0fd8289110927d64af81d4882f2b5420b8b3e86170cdc18549f394e6103a4f5cacf081e026424349e98c6a0e3c39c499d85fa15a24cdc1f915dd08be0af8394845708bc42f822b10e9) (ReplayFast.packedGroup 6 0xc4e1d683ab10310c461d783ab0c7508c615a8b04835306a4118427987561a92118c6c7075a1a4a10cc051038204ac50941a98762186a094c31104f20c4c1958479025208641fe81a9046108661898311071e122c10c874e81df09ac077431384f20bf4207831305ee09e2104c9e5041227221a5c3ab067b0ecc397427984f2069c5698acf081e02441ca4279959e0d2c13c833c86972b3c1cd834b06090e6e0d38093013609e458f434b85fe0c0c1a54399929a14421cac14d163d0a5e14b860086f30e3c08e434b8626103a19ec1a7145d0c4e0d3899f15c50c461c7848b02390b6e1f583690ff1037e46d83b11101007e06f801e84f305342074069809e01a413c42d9929a125a114c229045a1822057c2a30696107405742c187560ecc3ab4219865611e410c42a7854e0eac1d986fa854f1bd41d7880281df236c1d7874480ff01fc077429d853a0ebc1d9884c853b1c3c1d5870884f70ec41d9871c84f324c4153423b87620ecc38041c7867e097c0b7400785be001a0cac23b032a004c0e34007800e009a135c3b307561d22133c953062101fe03f83ab0a7d09761d583b30bb5094e4d5827884632cc456f8369156d082e105898711490866094815786d2232c0ab420b915e0ee445641cb83960ec41d9871a825f04bc47741cb8e520ed443941c786d22c4a0dfc3b30b9106b61d585b88357169c1d689ba833309ec1d34195883e08ec08c418d86fe0e6a0bec3af075614fc37a87290e7a1d1439985d482f3059c059415784ba0e520a7caa30625047608e83af075a0eac38f411d823a0ec41d9872281df01fc2a240a181661d3a03fc3af076616c200cc019029e103a00cc01901de103c1e2807f09520c94109820f03fa109c034866500ca0a7419e891e80ff103c03f821301420f4448040a1881e0064077807f04260f140ab83ff07220284095817d144a02f611e890a81430fec1fc805d1402121c13380bc80ff01fc242807f159e00640d383c5081e0e3c0c6407f803203bc59e81a7078a05e42458219032a00e402c8061161201fc1c88413034e028401c803303320dec3a585fb13de13c20ccc061007200cc01b81d505de09ac4f689c9078e13b4278834d046106560d3801901de05e4245811714420e420bcc3c5034e0064567840f02f206360c6848707d606063a581d482f32b9c207403f84a600fa0a4c4850721045e514812b0266286a088ca09114103be00c80ef07d2070c0e082fd05ee24544cf81d303aa0534235814281df006417e82f7081e2b3c1e281a701dd0436209809e80e3017403840f183961b12077c0f1133e07540a6837b15c903162d8822d0b21017602e819e81430de40b9409f87f20d8c04bc98505820052010c5bf0b86291a00cc0190042053c0e340198042006404b809d126e196401540218032031401080a1013e0c14088821301de05f40348157033d03be00c8021065624b4107409f81de06b404f40218032043408b8213064a071c0108428822f006404e810d041e084c19281110cca24b2088ca0d0381043600c80a102172cf418240c5803202841c48199142a083a050c0970189007e2c0857b053215f200cc0190602007c05086590555037e06f85a9052e160a00fc01f00322b3c16e84d2803f042c0e083e90032049400f83a68217042c1c7810b0712007c5008243003e00644858111000a043416c842482230c040a4410b803e1d3a06cc059033d007e00c80d9038206ac5538b2d003e060408b820a803f07041f483010326007c20040d9890a036400c830102220e4206cc0d900322b3c12782dd122e100206fc2950536162206cc2130032036416f82db13c503662e58019060204440bc812b15fa06541808acf10ee07d404982dd05b2019c3f9837f01b2100411288fb11fa23d4489827701be0eea00cc40f15ce006415583990033042c37c895113e20064242821303822a9c1ea8167037d1be608589f10032121410983d50df22b0c0e1875b037f0fb41cd410b803227c408581c1154e0fb40d58213090a0f540b3839a8217084c062848507aa0094047810b02b102ce059839a82b30e6c1c2803902bd006600c840e804f009c11c4019959e00640cc8159037e121450b40c5818a083a0acc019071e05620c6c025031905660ac840e882b09d41d341599462121400cca33143200640ac841494670e6450c4019943200640a78a1992f227c650c89f10721161e2d783b10b0d27c64f881a710ee11ac0e94a31959e069c5a28a2f817e075250cc391159e069c05f81d507022702003c011000e028a4f8c1a7133d21de0d381d103fa069c43b4019838e0064593802c8733053c1cc49ef874a13ba4f1c1c307d210024ddc3b10b6111ae1bd81cf159e17a447c8b0c83970e8c4dd40c58386072c0624415838e006420a43998186071a118c9f113de0e644f140a188d600ac05081c6835b0b7c11881ac855724dc30681c6851b0aac1464a15881e069c0fe8ae510ed0a3645b88e3066e0a32155caf505560a324ddc3a50d8d267e0e081c3004a2a624bcc98b0e9d05260d383c5081e052409b81fd029a21da4bac62301922342464c037006601640d08182830f0eac42a401d802e00740c34849875620a22fecb030bf906b60d681c28d8b1b141d586ca869325241a487fe8f6729a44dd811f0da102263d980890b21)))) (q (q (ReplayFast.packedGroup 6 0x18c1e4811904c6004c1b4817881c32c2c54d40d187d62cdc142814e818b03441c780c50252061c0ee87d681b70a1424b82ae81a30e3c01385ed018b0e3c06882f9025203141c682f701c20eac06d41b78536093206dc34b01b61e340ee881281b70ae41af83a107e608b41d880db0ef61e6408281b70f7e176424541b7857e0cec2538767065e281a06dc3f903ba0f7c0d6881b08ce20f415f825f038e0c7c25383ed065e122413940c5871e034417c802702520e3417b8319075616ac1af85810b7215742bb80c507e60f7c03f81ab091e06b42d082bf01b6129c2b88562835b0ad40db40d1871e009c09480d1035a0e3419c831b07560d7c1d083f305a61ed4159878d045a0fcc1af82cb07f20ec43cc8323107228d43bc81a3066e0a4c3df825f04e50b4e0ee808b102620d411682b3042e0b4a18dc31b06730c641d5835f0596160406285b90aba16641f982b3076216241918839034a24842b141ad81a20e3c1c681ac836f20e44ab81b7089a0f5c1b841ad804e04a40d6831b07560e8419c834b8f8e0774423433986720774409830910690ce63c687b5061308b40f442b990a607743ea41ad863206b41d582cb0b0203142d481e90b3103461c780270252034417f82b881a30e341c783f9061203441c58129071e0ce41a583ab108d0ce60948027071e0ce41c5835f068210bc1d5828d08c620f441a839f0ef5118e0ee81050f7e1ed459f8439926a2bca217c3ab07431f6c0ee8856871704a4013838f06720d042ca8b5106be0e3c0138129035a0e2c1d5855d0b320e7e3ba81a3036e087c4e8814d14f10e2e1d585a0869707744bd433986320c6e18d83ab10a50c6e0ee83ab0fa90c661d585b48613009c09482b98b56038607081dd10910346013838f025203441d8850f0612077421240d1857201dc2538b4107da263c1428a9503a6034456642c18716287a140c31b067227fc231402786060e3c01341ef811a27ea013c2fd004e262c1808129071a0d2c13583ab058207bc116831903d22d72124c4e108ed009e1c7802684172ab42238449150e119c1db40cb835e1202013c2fd07560e340138129019608b4437886510ce204c3c6887106be0fdc1b781b90377119c24783b6819710bc065838d004e089c18088291136225410588af08ca0cd4563834f132e1842065c301004e0eac19e822d03dd009e17e83ab004e0e3409480cb116e237c1cf87c6819704a41808027085e0e341d0848306be0e9418c83f301961e3443282b30491032e1af81e90f6a230c0dd837108e610ac5318b3905aa0ac44598615010a097c25380cb05021ffa0ddc1e911860fcc1af81b7037620e406d88b283d30fcc19a8a3483770fcc1af83df037606dc22a82d5107215f422382b11166230c4be87f5087207a45a0431986be1f6c18c88c489072304429857b088e11245438467076e23c221fc31f107d0ede19a8a0315dd0e8617e83ab025205141d98257058227a41cfc35f06330acc1fb8249955a085e226842b07ae0e7a013c42f06020e341a583ab1052226c17e88af10be22541058335087e11941248ac7052618444a487ff042e009a105c8a7115e0fcc1d08a87112a0c644cd8aef076e082c24187f0873f0dc40db839e885f0c042178582852b0a54251458381be0eac1d8830110ea04a4212841f071a222c1ef84550afa0bf443c457d85660cd4568457b91822ab445342af863a15ea0f6c1a5055d01de253894b00ee2d044c780f703d915ee15c814e8a77048c56e453984b20462297c3a50a5d01ce0ea8073163d11be09489ea87bf11bc22482cf05aa0f7c4a142c587f60b1227bc68d045a1a92217c3ab045510360d3800900be13dc4f04079834e17a44cf807903aa074c1bf838106f62d4c1fe840d162a06821f0c3f9044611c21a4c139143907060d381c1133e0b3657281d481ff23f41d280fe83f702441a441f383f607ca09cc00b000204e20c3c3a5030d06e6224842f08de0dc41f081b9059a11f2278c0370b1504f600781b1027a2c7a025c35f0756222a013c239004e012a03ac04d0656189c03a80ec80f707c403d407580ea2baa04ac095009513b61a680e289bb13b42788ada87b70ecc316433b87560ecc26e80410dc90abe1af877481a30ae406882ae81b70c7c06d804084af0eac1d986e48047097c011416585420cec3f583230a720f6c3c582571565010612f81650fb20fac0204511874a0452287c3ab1035120e0fb8b3481bf0eac06f42ab884a0aaa17dc3b307621b52155c7cf075a1e52133c1a50379086e17d826683b304a415540d587de0352067c3fd03b10106020821b019d08461fa821088d7002c0198b2c884b0ec434b441f87620eac44741638652134a059c163090626bc0f880b287cb0484372436b884a107a0dfc5cf037e14ea193c2d512ae0c9c1b5850e86b70fac1f2835a87e30ae418e846b07e113c64fe892a89db0c9448e449781f625a2245ca110f4d11ae040814e851f097c4a5831f02ca05bc1478063010501ae151899280ab0154498806a884b0ec41d98630883f18ec1da869282ab05543a1441d87f21f221e8c03301d10f1e09489f2878b1d1c1d2874487770ecc4fb436783aa02fc56742c5858a0d9a0bfc037006601640bf436d801600341b643b992e61882128c36304a10e6e047809900290e5606f83ad10fd) (q (ReplayFast.packedGroup 6 0xfd43d842898d5217d213fc3f307ea1aba117c22f04f715e42af81e10ef908be117867c84d7147c33481dd0c9108de013826b046d09ce2d481df0f8d09ae12b81df0fae2d5c212425783562d5c2f6425382960134213423783522d5c078422f8b3a14ca0e3c52d03ba195a091c57303be1dda01dca7d0dc1007e01d801f034e11bc1b3401f803e048c01d81b307120bf4013822f038e1c1c0ed8afe838f071c37f81db0465071e11b81db0766071c373423787661c0c385871106121c12117c273138a08bc11683b3046e190a117c3b30c6506ce013822f036508ee3c681db102508be14e81db04ad048e180803a823f047c1f28640823f047c091865a837f276c31b811f0db506d60d3809d036a071443e810f95ca2c7a04ec1a7081e2b3c04e8091090e2c7a01dc22f004e00ec18281a7142e069c2078acf1402183404e8751090e043c0ea89010e9500ee01d825304d608ec0f081bf074a0ecc5ab85428477007c3868b57047509ce1d9863884d70e24013826b074a0ecc1b5862f0c66145c31e863f045a0d7c1fc8371151e11cc2dd842b163909ae01383a507660dac5ab863e84c70eac360425d875619ea129c01f004e06cc14e81e100fd08be00f822f0766093612681e103b614d2126c5370da108be01383db07662b84315420d841a08bc0f081db0aa908be3b981df0add0836294865303ba19ca0e9c1d303c2076c28541d38a1a077c2ef41cb8a96269c3b4403b8236103c00f80270f6600ec0ee81e116b506d648a8155828601ca071c2530551007e013801f05fa0c0400c813503a6038c2f88155076609ec58383c482ab0d041d983b1039605544b28a8f046a1c4c1168a7681f31d3c583811c81c7007c0e9801906020bf401380e3036a0e243e283b306de072c11b812101f22c1c17d41cb8e5a2c1c0e541ef87e60fd444941d3804e007c0e9875900320c0417e820d03de0ecc36e87350ba61c9c13386f283df0e243ac8027003204d418082fd076608bc0f785dd0dce1cec37e82670e6108be38b85cd0da61c5413386ea83df0ecc00c82fd045e08b40f786d903d21b820f7c22d07be11540f786ef141e17420f7c42d0afa10c42eb81ef0ded08de31e81e90c6908be1d9801906020bf439687250e56072c36b86ed07f2065419a835f034a29e40838a2d131e0ac418f825f0f162d341e98384841b00640ebc3ab0766095c12e82a70e5e099c39c41d380320c0417e80e3036a0e240e988cf07660dbc31a863d03d218ca0dac1b50365074e07187bd023e04840e3c6e10da61b5c18486d8836b048412b41b387560ecc320401f8032007a0d8c135060a0d0411088fd121e23fc2768910828f038c3de811f028e048436d833313cd066608a81230c7d05e61d58530803f007c01383bb0322007c1d283b30a85044e14581d681f723fc17780fb13aa27741a68a6681f7044c0a14007871224cc013813505ee001c07c88ff0332077c0bc88ff00c6036c07d82c713a9066649988ff05ee24ec1a0859513a903e60908720800f24cc0138135000e23fc29780f902f324f44d640f9804e24cc09a800711fe0bdc1c480f900c5001e17b83d9071224cc01d8179135a0b745428007033105e601d80e30b7a040447e806301b603ec4ed8179139506460ef851082f3038c1638333036905de01380a5026a03345a389ad07660eac2a2417181a20dec1f84163846a19fc53881711445057e052816300621e940bb8a44803f0fe4144801f0712065410983d512660e1c4ec412783fa02d40eb40fd828e26d2066c0cd1399007e1fc8027026a007c58382a9018a0d8c07e82f7024e084c499820f030a26f411a80e3137e19fc11589dd02422a4a093c0c507020fe4144837f045d03f61fc801f04420c12066c14713ad00ee29d8178803f0fe4062836302be064406283f906c6033401d815f05ee0294144802700b6034c499807100ba059c0938b5906fa083c0c2892f05ea03f45a0801e807703141b183f902be00ec0c8c1b10282060201dc15f05ee02941fc80c506c603341448027026a08340fe816701a6049c5ac83c306fa061449782f501fa2d04154801f073a061c520803b0a11061e09885bc803f26b400f418585da079a0bcc517024214d20b1c9a10a11007e00f89dc82bf0c145ab811c824f0d8c0c640cd801e000c00882c3057a0c12062c027072101260008009014e0124236849a816705340a884f080930164000802b136d009e013838f0a0a009c1c78061071a00e401b83c90709010e0d784ab009202cc0c8804280930da4066815f024e01240c24027871e03144c5802701ef1d3c48c8378804f0e3c013898b0189009e3a7838f018a009c583898b06f102065a084a7061a03dc04081d2804f03144c58026809706cc5944027804e0de418f84d2804f012c01380c513161d6403f826b04ba04041d583b300fe0974153833d08321d0205dc25f063e129c18a83eb07de0a1411b81d2816f0aa40bc40ab945602ec526406385c22ac405b404b809603141c789788097031401383f905122d5c0b183f9004e031417b838f071a018c0fe80ab009604a41c7818706820eac1d8888b01be107c21282f3073e21e20c3c3ab051902ae18e83f1055e02ac069800305b505e600f8a7e829f02ec4dc40d1863a03441f8406384fe0bdc1c7838d01c2075c06d81fd08fe) (ReplayFast.packedGroup 6 0x6bc0bc85f912d60e940fb84811021020e3ee83a5076206944088809037a0fe406f40418102032c06480c500a20bf400f838901b604cc3db876f01060ff40d780410bca17c454787c10f562abc3c9404182060e941d881150f26010424081f70515020e3d883f30ec607e41d283b1022a1e4c1fc8a8f0bca040c2fa828b065e097c18f84a7062a2a240414133845a04361f1895481b708b417e838903b6036c419883706be0fcc3e981ad08e620b42158b390be217e206fca8f0bf1036e11681db12aa11341eb87d309cd020606580c9018a014404f82fd01b60e2406f81ef066a02043d1876d07621e440868921132a0c7c2f1879d08722b1a086c76d0ec207e41d285f5022a040c1fc8a8f0bc5020617e80db01be0cd41c480270242076c41283b1102e02041fe81af1242087c18f8a2d103e29e457289d081030d7c3ef83a5034a209c08383f9056217f45478081159a129a065c0c5090a007a064c0c500a20bf41c4809f003e009c24280c90196192434786830cd21a2c431810583760d7c0dc836f07bd032e00f8051013e03141c482fd090a0324013822d0196193c32e81e90cad032e11683df0882092a064c0270cda1a6435083b107ee1a4401386a7066a0e9435183f9151e170408185f503ee032c17540c580a20bf404f8027018a032413183ab026503260648105075607ac11d81e3021907ae41a81db0f69078e159895507ea0cd455a41c78f02076c4054179951e1fda082c0c90756041206fc7a903b620aa06dc79b03b62072064c0270192036c1d584f70cf6082c35940c9804e09e2062c0c506e6027c02880270eb203241318109075622dc3e387fd074a04840d288e1037a0fe406f8a8f0c3904261d5889a81931d6405c817901920eac08487db118a201c09083a5034a23cc20f81bd160e18a2084c20302121ed43c681e3045a0e9421a8249087a0f02084c121038e21943fa822d034a0e9408488c30c2a0ec45838878838f10b424a85f281931d641d58895115e1fc41d283b1115621d426f8b07112e1844064845f087505e610180b9004e079421a843d07561b3c35284f70d6609241d283c08267211c0ed87c682371e7c0ed8820821b1f6c0ed8856820b1e9c0ed8828813f0c040284077906a112c42b4051820a009c00f805100ee2b3c207812b003204cc08d8085034e0c14466809f07120704048841d02f2071c0f0810d074a08b42588850838f07640e3810d874a04320e3c3a5045a161c547804d03d624220bcc58f03c225da04fc01f00ee01440828305018a103c0958133034e027c00c812d87560e942db81e110a9043640881e10afd0416013801f00a201dc082840f025604cc56781a7074a1afc18288cd021a107404881c0820b009c03b801f159e103c09580190266069c0288305119a04b41c481c10be2024420e81790a5e071c1d88105074a1b32082c105010a0e9435b869506a60a4c0fd41c7874a19e20bcc66d0a461a9c350869b0d4604141f983bf0c2d04b600f8077004e0144182801904ba2b3c2078133025623340ec839100f223540bc8b19020a23f2091c1c70ced03fe2cc856304ce145203bc051004e01dc1828123041a07fc10c80ff024601dc1c4801f00a20c14013820d03fe086406780e5045a04b40f083b10ed60e9408a83f909be08dc54787710eba0c9c0d78481088e07dc5438765045d08de1fc84df151e1dc439985de825b048c03b8051060a009c10681ff043203941178549045a08dc4908a8d132a0c7c09683270bb2154a11bc5490a8e0e941d881150a9a0fe426f8a8f0aa61b8c28542198712077c0ed8565133a15cc11687d308e610ac16a8957130217c42b641ff8712009c0ff86490cae08bc32685190c8e0ec43258105045a0864490864d132a0c7c19385d90ca108661f986470c8a0ec40fc864b0bea137c2d141ff8712009c10c81ed03fe08ba10cc97f0cd107fe11683b103fe077433b866b06be0fcc26f81ad0ce107fe296852106be0fcc26f81ad0a4d07b633681dd0a45048e00f848500ef009c03b855a81ff253c3b440e58eda07842a7407780a2009c4fc807701ca0eac13940e5804e27e403b80e513f20eac3d3855d0ece0e9408a842509be2c1c3df87330bdd03960ef8121075616442c08563045a10cc2f68089160e06aa03bc26300ee0eac32d40db87561b3a03bc17907561a9427b866701160e9416a86cb0352114458384df0836171c35c810101920392028c01f004e01dc0d38acf0432004c02881a705ee0e240aa405180ee2cf400c801f03b2069c028821905762b3c049841d004e0e4407f8374819f048c0f0855880ef007c013823705ee0e2403b83fd035e033c49081ff05ae27d414284ab00c501de0f68027090a08bc106838905ee01dc1448afd01b50a262a881e10edd036e1fa80db03c2048c3b8835f15e61164211837681b715242ac85470aa6266c3aa8af280ef009c117820d03be076c2b585730ac20ec419a83a506be06942b38575020e1dd4158856d00ee036c1ad41ed804e1214117820d07120bdc13f81ed019e26c457e81f70a0e0a220f6c02705ee0e24242822f04fe08340f685190c8e193c322810512cd07b601382f7071209fc1538afd03d90a9e29281dd0cdd07b615381dd0cee197c0f68670854f1474296851b0a4e06ec1af81a513450a2e54885f507e6))) (q (ReplayFast.packedGroup 6 0x16e3e186bb03be1692028c6c906661ad2020c5b300821632024c399128a077c2f54041891a167a01dc14f147100d645882c70b2a18940438625100a237446985b3117e040420b402780b6124a00fc2271235001e013801f001600040038035034e02241c4814303aa02fc59981c4806b007c02c80010016009c09c803b006a01041c4802d0286033450e819c806b007c00382fd004e130400f803b004e12ec0038303098a00d425f84b700820e242658081099d010601d8027003e04e40bf81b2807700d4013801f0272016401c8033001a00240008037001600b411c803b00821fa41c48143019a0f541ec81590829010600f80270692007c01380d9042500ee1d98349096900d61808007803e009c003803b00120004005840f026e2b3c0518019034e00e4019803708f223241ff8183071200d41ea87e1070a2c6c0ea836d030900ee17b803580321032003c01f004e0004030805f0066003400480350082001c17c896105fe08fc11c80a700a200ec0e5822d00920e241ad89cf032203a416c404982720164000802902fe09343f789d28077007c020800705fe014417c805f0012258401c800b004e27e425480490fd20e2401d8143125e0c5a024c01f000e0bfc17c8061001a08fc0248504800f0104013801f00b200040148033001200d400380a701760f444a281d28177007c00080070082009c09c8059005200e4019800d006e002c11c80bb0fd20e240a180cd07aa0f641c28414817702ec0038041003e016401380010052032c3f28321069203640bb40cb803e009c1c889f90272032c209846a8197007c01c80010176016403080270722010409c802900be03640c480cd06f60e041a38147039a1d2c4de40bb800e0c12028c49d03be1362003c2f7004e007c252800700a2010402c80010052018402f8039001600d44928343068a02ec1c4814306b6044c4978989040102ee09c8059007200cc01b817f0c06068412687ef0fda062c482830714e9001e0208027003e04e402c80010052018402f800900160bdc49280890fd20e240a1835b163e03344e783e90442001a044c01f004e287c1c84041803e009c0308033001a00d402082f909520bfc25080a5047e2532020c01f004e12dc24c81dd097627e425c84c5008212fc04584bd045a0f7c21984410fde06dc25a87e9099901062628059000200a4030805f094a269417b84c30982249419889c28047096c05d83570045007e00f89a9003e0bfc17c8303004e02241c480c90082032c01d80cf090a072a067c0f1045a0b3c226844707ae114c242805104f6036c1448af3019d036e0ef81db0fa615ca01dc30305f2009c17f8389019203c401d80df045a036c3c140df859e11341eb83b308061f4c39f403b807608cc06dc1df04e100ee11682cf089a111c1eb8453076600ec1b8835f0a82077c370403b8f8a048401d8af30db1032e013801f06060be417f80890712032402080e5090a2c040ef83b30a7903260d381b5159e0554095840e8083007c17c802701120e24020823106060324028826b024608bc116835f04fe0b3c0d684470c9e114c57940c9860627e424282f907120bfc09a80cb074a032419282131266134c200819911fd032e4ae86850a3e192433081a50e3103261168327089a111c1eb845301920d7c1b883b30f8a18d457981be81930ecc31e404185fe0be4181802700821a6c32686990d4227e415b835f0cc6069408383370d4d022600f8303004e0e44064808900322b3c06d846d0259022600f80c901960bfc17c8303004e037c1d5860313f202240a58213125605b4499804d046a08ac484408981e20224168844708ba03fc08187be81ff077c09080fe82071ed43ed8767061617ba078c2b505661eac0ef859281bf007c17f83030756037a065c02705fe0be418180f1034e032a078c303004e03c4041855a81cb03940ef81db0ad103c601383030ab6009c17f82f9060627e41d5811f03ad037e2c881df0f4d032600f80270722032456780db08da03c206dc01905fe0c0c03c40cb813a285a064c01f05fe0be401383ab0cb61a9435c84f70d661b3c45983df07ea0cdc57c4083860627e40a58213130624aa03bc14b02e10146028807703be076c2b640778ee207842a940518a4e19c40ee8650808307b4326401f803e009c0288041159e103c0648077159e103c064845700260264047826d05fa02fc340808303ee0b1406583ab11c5032e08483ab116e219c146895507ea104422340c98712031203bc01f00820144207845700262b3c04c808f010a09b4569802705fa02fc0618681010607dc162807701920eac45788b305a211242338629051a2b1a064c0190756215a03bc2fd003209b45698a2d00ee0eac57a89110dd20ac4064809f05a21ee430a40c98c2217dc44a4077875601dc41440c5817e020a04fc44b040a181a041c1a7059902061f981048083014400f8027013e03141c482fd00821214040808301921e140ed880c819308b4064810d0f59032611681db108620bc3e9899112a9020e35e86ab0ca61a1c1af83f70566255411682168103046c34e4041818a014417e801f0712032406580810082071c15980830f1e1da43c4886303760d7c1d8847d074a1dfc0d1811507f22a3c2f081030bfe07dc0fc84810ebd020e17e81c70242076c40a808307fa) (q (ReplayFast.packedGroup 6 0x239202ac29b066a022410884e303f22002024c007002200f41c68049117a22843e7862311ce0acc04683f705a2111c22982e68093001c001804900a721b446e8625117e1f4442788a30536182a024c049009e0114018404f92e22362024c049116a20c444887af0c26218445c808d05360d5404480c7065e10fc4584049808a1f0c30c889911ae023415983bd05a21134223842307ba2434458835d051d0116022880f10ba25b404f4045866a0a6c04484e3113a187c30587ca807b0c0400b4031874622ea011c8ef074623b200bc0070022005c011402f800e008e42283ad00a5005e00b813d05fe000c1918921004611b402686f11659008e0088007002e0c8c490838d00ce001c03682ff01460acc49382d1088e2a1c2d68845131a0e8c19b8041004617b43eb81dd1095005e00b802f060a0ca4269888c805f001c0018017004e00fc036884500ce0cd41c685ad005e0ef405182b3080900be00385ad000e01b401f8067066a21140018017009a0224149895b05be2522013c32b009a063c5788400802f0044003815d000e01b4033803f066a21141a88465150e2aac1c685ac8023262c001c02705f2000c0138095000a0e2408e8389004e0bfc18180110426020c0a5805d07f60d640cf847b123e01141878429133209d2008c027000e0c0c17f8927014a0c0c191821312662d2a001c027012a000c002c0070606155a001c09507220044013830313f2000c109814b0be2066c26e4003804e0bfc1818007124e02940018055006200f40a58213126623dc03189ac8007052c013830313f2065417f8007014a000c55983d5126623ac05d80d70091000e01382ff0606001c49380a5017227e409a800301a62584027802f002e00143d2814302ce061c51e404f935a02042954003826a003c001814302ce00bc02b80cd02be058a008c0950722009c191830313f2004410980af029617c449980b71381004601382ff060627e41508323002224644c9821b009e0a8c12a878b027601a2027c16505020f2a008c003002208e4289842100d2013c12f806a81831a7c3d081df0b1902e631d86df03be14fa057c21d048a08540b040a38b1a208c0ee87a0812b0e3c07b802680ff05a41b0407186620ad41fb8ad108aa113c51a813f08d2089c17140518f42076c411403b8d121e1c407402780fe009c00380a9004e025401d807f00e2001c056838905fa028427180a3076a021c0ed869309be0142043c7d10f421f2c21680870af9014636486550d861a4c35a80510d3e08c413f81bb15e628d404f813f089e089c046846905c61712056c8a90f9d02a63e18afb1081028e52186de812b001c013807f012902863d7883103b61ab204ac3cd053a0c441d78aca81130d3c221898c80ff00ec17e8027071e01c4077838f000e0e3403f88e7117a23bc426885b114210b44a08087892a113c23483b680ff001c1d787530e521d34444873680e30c0401d404190761eea01dc007004e010401d406d8f5e20c40ee859680cf2bb43e840538b0a1e540ee88188083001c1c78556807f1f0c42081dd0b4900ee14e807f03ba019a013c03f0eb2001c01d8389071a009c17e874f023a014c12884df078602bc0f8821300e201b4020403f800e00ec1c4838d007e01fc0ef80678dbe0ebc3e7405386c60e5c0c6403f86221b1a01dc03b026a2b9c01dc00700760e3c01f806705fa0c043ac8213041e066c1ec83d50be228b40448053015a010400b80c30f2d014e0a18087000a24a41ff805301d9022617e8a8f160e025449f802d0bce243c47e8911069a1f32033c03f029600ec1c7800713f2016c1098a2707b20f5449985f103620bdc03383a7070e046414389c713ba0d344ef4067951e0cac4808143001e24a4562403f80760e3c003803f05fa0c043ac80b9041e084c0fe83d907aa2acc47580670186030435881d501ea061c04480dd0c31019e00380a30176019c05080ad01a62514054824313b102ee1308118814728b405140b98076001c01f83010eb20bf41c7820f042607f41ec83d5156614e403384df145a035c05184d101861ac409840a3800e0104050c143039e001400789468083271c4ee89df069a231a01fc03b071e001c4fc820f00b600fc0528305124e010410983d9126623ac018803d135a073c186818701f5010601d8007007e249c18280a5071e083c0fe805b13f20a7c1098a2707aa24cc19f85390082271c03381010a7e0ea42d740678baa0ea43104041926623dc00381c9039e019c4af8173135a0ba4148824f008100fe01d838f041e07f4003805b13f200fc10988eb15fa035c1d3893309a6065416e80498092028a01fc2f7041e07f4092829f07f60d041098933121e24441a688fc80770e4407c80a10076084c0a882a50eb202b40698197028a080c05c81e5086e111418082fd06f21d3c134815704b20e4c1648207007d028626f8378807703e44fc821301420544093819702b60bdc003803b067e0de201dc927014a01fc4d682ef007603bc0be88ef06662342050c9f9027a084c0a8815b02ce03e405040b781e612cc07540a1841e07f418289f901a2083c0fe830513f2001c1a08035016e2cdc05040b79222018c2598b571396053c05b40a3929a1712043c087028502260c380dd0c1e182431286050c2608a414a408782a6257a040c0fd1365) (ReplayFast.packedGroup 6 0x280070006018402f8059001a000417e802d047e00241c48a1e8013248c4ec4007800e0b0400140078006018402c80390066003400480010016001c1818301071e13e4275824104721404156829b04ea09bc27740058006001c24f800f09ca0014008801909b500460ef838d0991003e0ee81e109b604a426440058032001c001849f00c2016401c8033001a002400084db03be13241c7800505f20bdc15684f3014e08e413a808b004213ba002c00300020164003849f03be1324015838f0a0213ec030805f09ea24941fb800501c22cdc0fb89cf0a0613f403f8406800b00cc01b80b3029a05444d084d48007000c0d3800f002200541f383fd0386001400c84ad07060504566839b047a02c2002c003002a103c00781a7038600940088129002600141c482f700f2005c05e8116802f0054008838907f21d3a00ac00f0006069c0088a21003a005c012801b0256005404b837b0095006e00181290022003c0d38017003a009443e848706ca0602009c0290036258c0e84011801e000c0d3812900220ff4207800515ca07540e880b5040100460078003078e003c00181a70252005c49b801103aa0bc44ec40118006003c094801705ee1f8c00884010382103c07387e103050046001812915ee0072007c0110712000c0078017034e28bc00780110006005c0478099003e115c00982c506ca0014207800706062b4c04d8013013202140d3837f07c2009c1fe898903ea116c11182b101aa05ec03e81f7004624841968275052600bc168844708922a1c23380310c4a240c46e403191620d3c20483f5116900be44888a304222262013c40f0702006c0038303013604a405f868103ee2c540d082090047213c4188823140a210200fc003001e005c0d38a2f000611bc007c0110006069c00f8acf00e602442078129013a04ac01282c5022e235459e8005004611b41c0802707ce0ff4007802f046a089413e8265123d00be09481fb02ea241a013c02302da007a011c0030216007e0018129000a004400b80790022000c0d380730282001c002827705fe0dd40ae81d911f900762078002802f2b3c0014011800600440948acf018a103a008c1a7025203245678093021e103a002c0190007005c181801705f20014001400f87d2135c0b5800f163d001600b8011000e0e24020803f000e0bfc00f800513f226a401a801d064a05b4109814b126602dc47c401d866e03041fa82b3124e0b4423083ad088e093c0138a870646100420481f700dd000e0088003000e05242ab4017803a0044003803d003a005c0088003000e0bf40a483890082008c1d680278b0a1a4c0ef879480470cac129401d804e005c0088003000e00c42ab80a107120c04056801d00460acc054803b015a0a6c026832b005e0cd4251834f044e119c4a4844901c60b440428a0a8063009c00b80030062001c1c4814b041e07dc0218395008a166c45e4045825e2bbc108848f008a112444388a1155221aa021c04d0656109a018c0170652000c013838909a600c444640418d8e1f3c0ef85b080630ca412940278022001c01380a90aae028418084e3010e076c26340278022052400140178022001c00b80310aae0e2418082fd01420074054802f09c6021c0ed80268063005c2428002802f00440038017006200f617e8556805f1b2401787d08063005c008803105fa137c15581ab03be06a2018c0070022005c02080310079010617e805a807b001c44282fd124e030401a8abd088e117401f87e7007a25d4401403f8d921f440ef85b2806b00d43dd403d86662af42238449150e119c107834f03ee0f3c20540358d6a077c2cf403185ee005a017c1db109d009e33a85c5011a027a011c1a90626076c155401f8d5a1ebc0ef8596802f001c0088017015202b401d829b0142155c1808053003a0cd41fa82b3069e11a422782e4803b014434f40178022000c1c8801709be2234109820f032607f40f8806504c211c200bc017060200441c88003000e007c269801d0659007e027820f03ee007c01183b90fae25ac01888bc803f25bc44f401d8426083c0c981fd00f6019200bc0110722000c0f9830500ee001c0f98305002e0d0401a8257111a0e441fc84d306c60b5c16e820f03ce02aa00bc12515fa0f9c1a08035122224dc306801d12b100461c7801705f2004400f801705fa00ba00fc0110006005c17b82fd000e007c195804d00ea1bc44a4804701c5007e052892700ce057401f838d108a16b41de83f31476185c1238040802f0e3c00f8303002d007e00f8007007a0124013803d003e010c2cd8007072a0e34003886d052e0eb42f8888310e621ec19889388087007c2cd8007003e0e541c68335000e007c0228003004e262c021808910d1009e01e801f000e009c024c8db117a21ac443811111420a544774027807a007c003801100a6001c1c68026808b0a5c14c8858804f0e54022859a803f005c181800709fe01240018007071a007c45a88bf10c222e414d8089065e22c41d188bb094e097c25783eb0ffe0a0c0b7401f8006012400b802706020e34003801f11ba226446b8841056601544ca87fa80ab0fd423a8491089e0b9a00fc0030092001c00b802706020e34026805510da0a6c47488a3074601c44768779003e234a02ac00709d2010e19a800700060a6c04480550086)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16032 : (runProg 6 (evenMask 217) (s16032,get4 s16032 0) p16032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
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
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  intro h3 h23 h28 h46 h54 h64 h80 h87 h91 h94 h100 h114 h124 h127 h128
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u5 := (R u7 (R u3 Z307 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u39 := (R u7 (R u3 Z313 3) 7)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u124 (R u121 (R u91 Z3048 91) 121) 124)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u116 := (R (R u124 (R (R (R Z3119 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3120 u92 92) u122 122) u123 123) 124) u128 128)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have good : Claims4 f s16032 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5572 u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z6894 u35 35),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R Z4985 u114 114)⟩,⟨⟨(R u65 Z430 65),Z5735,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z2012 71),(R Z7798 u35 35),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3854,(R Z5128 u100 100)⟩,⟨⟨Z771,(R (R Z5980 u4 4) u19 19),Z771,Z771⟩,(R u124 (R u108 Z2284 108) 124),(R Z4684 u114 114),Z5236⟩,⟨⟨(R (R Z1124 u94 94) u118 118),Z6524,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R u116 Z2649 116),(R Z4846 u100 100),(R Z5354 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5610,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z1701 65),(R (R Z6939 u35 35) u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3491,(R Z5043 u114 114)⟩,⟨⟨Z486,(R Z5776 u114 114),Z486,Z486⟩,Z2070,Z4052,Z5152⟩,⟨⟨Z879,Z6060,Z879,Z879⟩,(R u126 Z2384 126),Z4757,Z5264⟩,⟨⟨(R Z1233 u87 87),(R Z6717 u4 4),(R Z1233 u87 87),(R Z1233 u87 87)⟩,(R Z2770 u118 118),Z4880,(R Z5376 u114 114)⟩⟩,⟨⟨⟨Z286,(R Z5632 u114 114),Z286,Z286⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z7088 u35 35),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,Z3653,Z5070⟩,⟨⟨(R u108 Z581 108),Z5808,(R u108 Z581 108),(R u108 Z581 108)⟩,(R u121 Z2123 121),Z4156,Z5175⟩,⟨⟨(R u91 Z958 91),(R Z6236 u80 80),(R u91 Z958 91),(R u91 Z958 91)⟩,(R Z2448 u127 127),Z4779,Z5289⟩,⟨⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z6757 u4 4) u11 11) u35 35),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,(R (R Z2848 u23 23) u39 39),Z4911,(R Z5396 u127 127)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R (R Z5674 u100 100) u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1911,Z7308,Z1911,Z1911⟩,Z3737,(R Z5103 u100 100)⟩,⟨⟨Z657,Z5847,Z657,Z657⟩,(R Z2187 u122 122),(R u3 Z4405 3),Z5203⟩,⟨⟨(R (R (R Z1046 u5 5) u17 17) u23 23),(R Z6352 u19 19),(R (R (R Z1046 u5 5) u17 17) u23 23),(R (R (R Z1046 u5 5) u17 17) u23 23)⟩,(R u57 Z2518 57),Z4813,Z5330⟩,⟨⟨(R u28 Z1411 28),(R Z6818 u4 4),(R u28 Z1411 28),(R u28 Z1411 28)⟩,(R u57 Z2947 57),(R Z4940 u100 100),Z5512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5587 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u28 Z1623 28),Z6900,(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R (R Z3234 u61 61) u64 64),(R Z5006 u114 114)⟩,⟨⟨Z453,(R (R Z5742 u114 114) u127 127),Z453,Z453⟩,(R u71 Z2019 71),Z3875,(R (R Z5132 u100 100) u114 114)⟩,⟨⟨(R u65 Z840 65),(R Z6000 u4 4),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z2316 u46 46) u61 61),Z4734,(R Z5241 u114 114)⟩,⟨⟨Z1182,Z6592,Z1182,Z1182⟩,(R u124 (R u116 Z2697 116) 124),Z4856,(R Z5358 u100 100)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5614,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1723,(R Z7017 u35 35),Z1723,Z1723⟩,Z3545,(R Z5055 u127 127)⟩,⟨⟨Z491,(R Z5782 u127 127),Z491,Z491⟩,(R Z2077 u100 100),Z4084,Z5157⟩,⟨⟨Z892,(R Z6104 u11 11),Z892,Z892⟩,(R u126 Z2393 126),Z4761,(R Z5271 u114 114)⟩,⟨⟨(R u121 Z1268 121),(R Z6725 u4 4),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u62 (R u54 Z2781 54) 62),Z4886,(R Z5381 u127 127)⟩⟩,⟨⟨⟨Z290,(R Z5638 u114 114),Z290,Z290⟩,⟨(R (R (R Z1839 u35 35) u44 44) u52 52),Z7147,(R (R (R Z1839 u35 35) u44 44) u52 52),(R (R (R Z1839 u35 35) u44 44) u52 52)⟩,Z3708,(R Z5076 u100 100)⟩,⟨⟨Z609,Z5819,Z609,Z609⟩,Z2131,(R Z4168 u114 114),(R (R Z5182 u114 114) u127 127)⟩,⟨⟨Z997,Z6252,Z997,Z997⟩,(R Z2452 u127 127),Z4786,Z5295⟩,⟨⟨(R u91 Z1378 91),(R (R (R Z6786 u4 4) u35 35) u80 80),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R (R Z2876 u87 87) u127 127),Z4921,(R Z5402 u127 127)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R (R Z5693 u100 100) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1924,(R (R Z7417 u19 19) u80 80),Z1924,Z1924⟩,Z3760,(R Z5115 u100 100)⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5856 u114 114) u127 127),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,(R u108 Z2216 108),(R (R (R u3 Z4489 3) u100 100) u114 114),Z5222⟩,⟨⟨(R Z1073 u87 87),(R (R Z6424 u19 19) u35 35),(R Z1073 u87 87),(R Z1073 u87 87)⟩,(R u121 Z2550 121),Z4828,(R Z5340 u100 100)⟩,⟨⟨(R (R Z1470 u30 30) u61 61),(R Z6857 u4 4),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u121 Z2960 121),Z4945,Z5517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5594 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z6909 u11 11),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,Z3341,Z5018⟩,⟨⟨Z472,(R Z5755 u114 114),Z472,Z472⟩,Z2024,Z3883,Z5138⟩,⟨⟨(R u65 Z849 65),(R Z6020 u4 4),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2342,(R Z4745 u114 114),(R Z5246 u127 127)⟩,⟨⟨Z1220,Z6656,Z1220,Z1220⟩,(R u116 (R (R Z2715 u100 100) u114 114) 116),Z4865,Z5363⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),(R Z5619 u114 114),(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨Z1743,(R Z7061 u35 35),Z1743,Z1743⟩,Z3569,Z5062⟩,⟨⟨(R u91 Z529 91),(R Z5790 u114 114),(R u91 Z529 91),(R u91 Z529 91)⟩,Z2083,Z4112,Z5161⟩,⟨⟨Z904,(R (R Z6176 u11 11) u80 80),Z904,Z904⟩,Z2402,Z4765,(R Z5276 u127 127)⟩,⟨⟨(R u121 (R u91 Z1276 91) 121),(R (R Z6733 u4 4) u80 80),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R u62 (R u54 Z2789 54) 62),(R Z4891 u114 114),Z5385⟩⟩,⟨⟨⟨Z295,Z5643,Z295,Z295⟩,⟨Z1879,(R Z7204 u11 11),Z1879,Z1879⟩,Z3715,Z5080⟩,⟨⟨Z644,(R Z5825 u114 114),Z644,Z644⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),(R u3 Z4201 3),Z5195⟩,⟨⟨(R u116 Z1003 116),Z6284,(R u116 Z1003 116),(R u116 Z1003 116)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z4790,(R Z5300 u114 114)⟩,⟨⟨(R (R (R u91 Z1389 91) u92 92) u123 123),(R Z6795 u4 4),(R (R (R u91 Z1389 91) u92 92) u123 123),(R (R (R u91 Z1389 91) u92 92) u123 123)⟩,Z2888,Z4928,(R (R Z5407 u114 114) u127 127)⟩⟩,⟨⟨⟨(R u71 Z370 71),(R (R Z5706 u100 100) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1937,Z7514,Z1937,Z1937⟩,Z3780,Z5119⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5867 u127 127),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,(R u108 Z2224 108),Z4540,Z5227⟩,⟨⟨Z1079,Z6460,Z1079,Z1079⟩,(R (R Z2584 u52 52) u58 58),(R Z4832 u114 114),Z5344⟩,⟨⟨(R Z1495 u94 94),(R Z6877 u4 4),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R (R (R u121 Z2964 121) u122 122) u123 123),Z4968,Z5548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z5602 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z1694 65),(R Z6919 u19 19),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z3454,(R Z5036 u114 114)⟩,⟨⟨Z480,(R Z5768 u114 114),Z480,Z480⟩,Z2044,Z3980,Z5148⟩,⟨⟨(R u65 Z856 65),Z6040,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2347,Z4752,(R Z5255 u100 100)⟩,⟨⟨Z1226,Z6708,Z1226,Z1226⟩,Z2735,Z4873,Z5370⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5625,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z7079 u80 80),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z3589,Z5066⟩,⟨⟨Z546,(R Z5802 u114 114),Z546,Z546⟩,(R u121 Z2115 121),Z4136,Z5169⟩,⟨⟨(R Z914 u114 114),(R Z6200 u11 11),(R Z914 u114 114),(R Z914 u114 114)⟩,Z2429,(R Z4772 u100 100),Z5282⟩,⟨⟨(R u28 Z1291 28),(R Z6745 u4 4),(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2826,(R Z4902 u127 127),Z5390⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z5657 u100 100) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1900,(R Z7278 u11 11),Z1900,Z1900⟩,Z3721,Z5084⟩,⟨⟨Z650,(R Z5839 u114 114),Z650,Z650⟩,(R u108 Z2166 108),Z4276,Z5199⟩,⟨⟨(R u116 Z1012 116),(R Z6316 u80 80),(R u116 Z1012 116),(R u116 Z1012 116)⟩,(R u108 Z2491 108),Z4794,Z5307⟩,⟨⟨(R (R u91 Z1393 91) u123 123),(R (R (R Z6811 u4 4) u19 19) u35 35),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,(R u116 Z2923 116),Z4933,(R Z5414 u127 127)⟩⟩,⟨⟨⟨(R u65 Z422 65),Z5722,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1975 u118 118),(R Z7549 u35 35),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3818,Z5123⟩,⟨⟨(R u71 Z748 71),(R (R Z5964 u4 4) u11 11),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u124 (R u108 Z2274 108) 124),(R Z4652 u114 114),Z5231⟩,⟨⟨Z1103,Z6484,Z1103,Z1103⟩,(R u116 Z2642 116),(R Z4837 u127 127),Z5348⟩,⟨⟨Z1557,(R Z6888 u19 19),Z1557,Z1557⟩,(R u126 (R u121 Z3155 121) 126),(R Z4979 u100 100),(R Z5565 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5574 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1606,Z6895,Z1606,Z1606⟩,Z3231,Z4987⟩,⟨⟨(R u65 Z431 65),(R Z5738 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z2013 71),(R Z7818 u35 35),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3861,(R Z5129 u100 100)⟩,⟨⟨Z774,(R Z5984 u4 4),Z774,Z774⟩,(R u124 (R u108 Z2287 108) 124),(R (R Z4692 u114 114) u127 127),Z5237⟩,⟨⟨(R (R Z1126 u94 94) u118 118),(R Z6576 u35 35),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2655,Z4852,(R Z5355 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5611 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z1703 65),Z6951,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z3517,(R Z5044 u114 114)⟩,⟨⟨Z488,(R (R Z5778 u114 114) u127 127),Z488,Z488⟩,Z2071,Z4056,Z5153⟩,⟨⟨Z882,Z6068,Z882,Z882⟩,(R u126 Z2388 126),Z4758,Z5265⟩,⟨⟨Z1235,(R Z6719 u4 4),Z1235,Z1235⟩,(R u62 (R u54 Z2774 54) 62),(R Z4882 u127 127),Z5377⟩⟩,⟨⟨⟨Z287,Z5633,Z287,Z287⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z7101 u19 19),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,Z3656,(R Z5072 u127 127)⟩,⟨⟨(R u108 Z587 108),Z5811,(R u108 Z587 108),(R u108 Z587 108)⟩,(R u121 Z2125 121),Z4160,(R Z5178 u114 114)⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z6240,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,Z2449,Z4780,(R Z5291 u127 127)⟩,⟨⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z6761 u4 4) u11 11),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,Z2863,Z4914,(R Z5397 u114 114)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5675 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1919,Z7309,Z1919,Z1919⟩,Z3756,Z5105⟩,⟨⟨Z663,(R Z5851 u127 127),Z663,Z663⟩,(R (R Z2210 u35 35) u44 44),(R (R u3 Z4445 3) u114 114),Z5204⟩,⟨⟨Z1058,Z6356,Z1058,Z1058⟩,(R u121 Z2544 121),Z4823,Z5331⟩,⟨⟨(R (R u28 (R Z1417 u27 27) 28) u60 60),(R Z6824 u4 4),(R (R u28 (R Z1417 u27 27) 28) u60 60),(R (R u28 (R Z1417 u27 27) 28) u60 60)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4942,Z5513⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5589 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z6903 u11 11),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,(R (R Z3235 u61 61) u64 64),Z5008⟩,⟨⟨Z456,Z5744,Z456,Z456⟩,(R u71 Z2021 71),Z3880,(R Z5133 u100 100)⟩,⟨⟨(R u65 Z843 65),(R (R Z6004 u4 4) u35 35),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z2318 u46 46) u61 61),Z4735,Z5242⟩,⟨⟨Z1195,Z6600,Z1195,Z1195⟩,(R u116 Z2699 116),Z4860,(R Z5359 u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R Z5616 u127 127),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨Z1724,(R Z7050 u11 11),Z1724,Z1724⟩,Z3546,Z5057⟩,⟨⟨Z492,Z5783,Z492,Z492⟩,(R Z2079 u100 100),Z4092,Z5158⟩,⟨⟨Z895,Z6108,Z895,Z895⟩,(R u126 Z2394 126),(R Z4762 u114 114),Z5272⟩,⟨⟨(R u121 Z1270 121),(R Z6726 u4 4),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u62 (R u54 Z2783 54) 62),(R Z4888 u127 127),Z5382⟩⟩,⟨⟨⟨Z291,(R Z5639 u114 114),Z291,Z291⟩,⟨(R (R (R (R Z1842 u4 4) u35 35) u44 44) u52 52),Z7158,(R (R (R (R Z1842 u4 4) u35 35) u44 44) u52 52),(R (R (R (R Z1842 u4 4) u35 35) u44 44) u52 52)⟩,Z3710,Z5077⟩,⟨⟨Z629,Z5820,Z629,Z629⟩,Z2136,Z4172,Z5187⟩,⟨⟨Z999,Z6260,Z999,Z999⟩,(R Z2453 u127 127),(R Z4787 u100 100),(R Z5297 u127 127)⟩,⟨⟨(R u91 Z1379 91),(R (R Z6790 u4 4) u80 80),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R (R Z2877 u87 87) u127 127),Z4924,(R Z5403 u114 114)⟩⟩,⟨⟨⟨(R u71 Z364 71),(R (R Z5695 u100 100) u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1925,(R Z7495 u19 19),Z1925,Z1925⟩,Z3762,Z5116⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5857 u114 114),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,(R u108 Z2217 108),(R (R Z4492 u100 100) u114 114),(R Z5223 u100 100)⟩,⟨⟨(R Z1075 u87 87),(R Z6428 u19 19),(R Z1075 u87 87),(R Z1075 u87 87)⟩,(R u121 Z2551 121),Z4829,Z5341⟩,⟨⟨Z1484,(R Z6858 u4 4),Z1484,Z1484⟩,(R u121 Z2961 121),(R Z4946 u114 114),Z5518⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5595 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z6911 u11 11),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,Z3373,(R Z5023 u114 114)⟩,⟨⟨Z476,Z5756,Z476,Z476⟩,Z2030,Z3884,(R Z5142 u114 114)⟩,⟨⟨(R u65 Z851 65),(R Z6028 u4 4),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2344,Z4747,(R Z5247 u100 100)⟩,⟨⟨Z1222,Z6664,Z1222,Z1222⟩,Z2719,Z4868,Z5364⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5620,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1756,(R Z7068 u80 80),Z1756,Z1756⟩,Z3570,Z5063⟩,⟨⟨(R u91 Z535 91),Z5793,(R u91 Z535 91),(R u91 Z535 91)⟩,(R u57 Z2086 57),(R Z4120 u127 127),Z5162⟩,⟨⟨Z907,(R Z6180 u11 11),Z907,Z907⟩,Z2404,(R Z4767 u127 127),Z5277⟩,⟨⟨(R u121 (R u91 Z1277 91) 121),(R Z6734 u4 4),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u62 (R u54 Z2790 54) 62),(R (R Z4893 u114 114) u127 127),Z5386⟩⟩,⟨⟨⟨Z296,Z5644,Z296,Z296⟩,⟨(R (R (R Z1894 u5 5) u33 33) u39 39),(R Z7227 u11 11),(R (R (R Z1894 u5 5) u33 33) u39 39),(R (R (R Z1894 u5 5) u33 33) u39 39)⟩,Z3716,Z5081⟩,⟨⟨Z646,(R (R Z5827 u114 114) u127 127),Z646,Z646⟩,(R (R Z2160 u44 44) u58 58),Z4224,(R Z5196 u100 100)⟩,⟨⟨(R u116 Z1006 116),Z6292,(R u116 Z1006 116),(R u116 Z1006 116)⟩,(R (R Z2478 u46 46) u64 64),Z4791,(R (R Z5302 u114 114) u127 127)⟩,⟨⟨(R (R (R u91 Z1390 91) u92 92) u123 123),(R Z6798 u4 4),(R (R (R u91 Z1390 91) u92 92) u123 123),(R (R (R u91 Z1390 91) u92 92) u123 123)⟩,(R u116 Z2910 116),Z4930,Z5408⟩⟩,⟨⟨⟨(R u65 Z415 65),(R Z5711 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1971 u118 118),Z7516,(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3782,Z5120⟩,⟨⟨(R u71 Z742 71),(R Z5870 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,Z2233,(R Z4568 u114 114),Z5228⟩,⟨⟨Z1082,(R Z6468 u35 35),Z1082,Z1082⟩,Z2613,Z4833,Z5345⟩,⟨⟨(R Z1496 u94 94),(R Z6884 u11 11),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u57 Z3029 57),Z4971,Z5552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5605,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z1695 65),(R Z6925 u35 35),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3458,Z5038⟩,⟨⟨Z482,Z5771,Z482,Z482⟩,Z2047,Z3988,Z5149⟩,⟨⟨Z864,(R Z6044 u80 80),Z864,Z864⟩,(R u126 Z2377 126),Z4754,Z5258⟩,⟨⟨Z1228,(R Z6713 u4 4),Z1228,Z1228⟩,(R Z2766 u118 118),(R Z4875 u127 127),Z5373⟩⟩,⟨⟨⟨Z247,(R Z5626 u114 114),Z247,Z247⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z7081 u80 80),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,Z3591,(R Z5067 u114 114)⟩,⟨⟨(R u28 Z558 28),(R Z5803 u114 114),(R u28 Z558 28),(R u28 Z558 28)⟩,(R u121 Z2117 121),Z4140,(R Z5172 u114 114)⟩,⟨⟨(R Z916 u114 114),(R (R Z6208 u11 11) u35 35),(R Z916 u114 114),(R Z916 u114 114)⟩,Z2431,Z4773,(R Z5284 u127 127)⟩,⟨⟨(R u28 Z1302 28),(R (R (R Z6749 u4 4) u11 11) u80 80),(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2827,Z4904,(R Z5391 u114 114)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z5660 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1902,(R Z7293 u80 80),Z1902,Z1902⟩,Z3722,Z5085⟩,⟨⟨Z651,(R Z5840 u114 114),Z651,Z651⟩,(R u108 Z2173 108),(R Z4292 u114 114),Z5200⟩,⟨⟨(R u116 Z1015 116),(R Z6328 u80 80),(R u116 Z1015 116),(R u116 Z1015 116)⟩,(R (R Z2504 u80 80) u128 128),Z4795,(R Z5309 u127 127)⟩,⟨⟨(R u28 Z1405 28),(R (R Z6812 u4 4) u19 19),(R u28 Z1405 28),(R u28 Z1405 28)⟩,(R (R Z2928 u118 118) u128 128),Z4934,(R Z5416 u127 127)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z5726 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1976 u118 118),(R Z7572 u19 19),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3830,Z5124⟩,⟨⟨(R u71 Z749 71),(R Z5968 u4 4),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u108 Z2275 108),(R Z4676 u114 114),Z5232⟩,⟨⟨Z1108,Z6492,Z1108,Z1108⟩,(R u116 Z2643 116),(R Z4838 u100 100),Z5349⟩,⟨⟨(R u91 Z1580 91),Z6890,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u126 (R u121 Z3156 121) 126),Z4981,(R Z5566 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5576 u114 114) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z1612 28),Z6896,(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R (R Z3232 u61 61) u64 64),(R (R Z4996 u100 100) u114 114)⟩,⟨⟨Z440,(R Z5739 u114 114),Z440,Z440⟩,(R u71 Z2016 71),Z3866,(R Z5130 u100 100)⟩,⟨⟨Z777,(R Z5988 u4 4),Z777,Z777⟩,(R u108 (R Z2290 u100 100) 108),Z4712,Z5238⟩,⟨⟨(R (R Z1127 u94 94) u118 118),Z6580,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2658,(R Z4853 u114 114),(R Z5356 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5612,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1706,Z6953,Z1706,Z1706⟩,Z3521,(R (R Z5046 u114 114) u127 127)⟩,⟨⟨Z489,Z5779,Z489,Z489⟩,Z2072,Z4060,Z5154⟩,⟨⟨(R (R Z885 u2 2) u17 17),Z6080,(R (R Z885 u2 2) u17 17),(R (R Z885 u2 2) u17 17)⟩,(R u126 Z2390 126),Z4759,Z5268⟩,⟨⟨(R u57 Z1242 57),(R Z6720 u4 4),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u62 (R u54 Z2777 54) 62),(R Z4883 u114 114),Z5378⟩⟩,⟨⟨⟨Z288,Z5634,Z288,Z288⟩,⟨(R (R Z1816 u67 67) u100 100),Z7107,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,Z3663,Z5074⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R Z5815 u127 127),(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,(R u121 Z2126 121),Z4164,(R Z5179 u114 114)⟩,⟨⟨Z970,(R Z6244 u19 19),Z970,Z970⟩,(R Z2450 u127 127),Z4781,(R Z5292 u114 114)⟩,⟨⟨(R (R Z1339 u94 94) u122 122),(R (R Z6764 u4 4) u80 80),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R (R Z2873 u87 87) u127 127),(R Z4915 u114 114),Z5399⟩⟩,⟨⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),(R Z5677 u100 100),(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨Z1921,(R Z7326 u19 19),Z1921,Z1921⟩,Z3758,Z5111⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5853 u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R (R Z2212 u11 11) u44 44),(R Z4448 u114 114),Z5205⟩,⟨⟨Z1067,Z6392,Z1067,Z1067⟩,(R u121 Z2547 121),(R Z4826 u100 100),Z5336⟩,⟨⟨(R (R u28 (R Z1419 u27 27) 28) u60 60),(R (R Z6832 u4 4) u35 35),(R (R u28 (R Z1419 u27 27) 28) u60 60),(R (R u28 (R Z1419 u27 27) 28) u60 60)⟩,(R u121 Z2958 121),Z4943,Z5514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5591 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z6905 u11 11),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,Z3318,Z5013⟩,⟨⟨Z459,Z5747,Z459,Z459⟩,(R u71 Z2022 71),Z3881,(R Z5135 u100 100)⟩,⟨⟨(R u65 Z845 65),(R Z6008 u4 4),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2334,Z4738,Z5243⟩,⟨⟨(R (R Z1203 u8 8) u23 23),(R Z6632 u35 35),(R (R Z1203 u8 8) u23 23),(R (R Z1203 u8 8) u23 23)⟩,(R u124 (R u116 Z2701 116) 124),(R Z4862 u114 114),(R Z5360 u100 100)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z5617,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨Z1726,Z7054,Z1726,Z1726⟩,Z3550,Z5060⟩,⟨⟨(R u91 Z522 91),(R Z5785 u127 127),(R u91 Z522 91),(R u91 Z522 91)⟩,(R Z2081 u100 100),(R u3 Z4105 3),(R Z5159 u114 114)⟩,⟨⟨Z901,(R Z6112 u80 80),Z901,Z901⟩,Z2396,Z4763,Z5273⟩,⟨⟨(R u121 Z1271 121),(R (R Z6731 u4 4) u11 11),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u62 (R u54 Z2786 54) 62),(R Z4889 u114 114),Z5383⟩⟩,⟨⟨⟨Z293,(R Z5640 u114 114),Z293,Z293⟩,⟨(R (R (R Z1844 u4 4) u44 44) u52 52),(R (R Z7199 u11 11) u80 80),(R (R (R Z1844 u4 4) u44 44) u52 52),(R (R (R Z1844 u4 4) u44 44) u52 52)⟩,Z3712,Z5078⟩,⟨⟨Z631,(R Z5823 u114 114),Z631,Z631⟩,Z2145,Z4180,(R Z5189 u127 127)⟩,⟨⟨(R u116 Z1000 116),Z6272,(R u116 Z1000 116),(R u116 Z1000 116)⟩,Z2463,Z4788,(R Z5298 u114 114)⟩,⟨⟨(R u91 Z1381 91),(R (R Z6793 u4 4) u19 19),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2878,(R Z4925 u100 100),(R Z5404 u114 114)⟩⟩,⟨⟨⟨(R u71 Z366 71),(R (R (R Z5697 u100 100) u114 114) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1928,Z7504,Z1928,Z1928⟩,Z3763,Z5117⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5859 u114 114) u127 127),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,(R u108 Z2219 108),Z4528,Z5225⟩,⟨⟨Z1076,(R Z6448 u19 19),Z1076,Z1076⟩,(R Z2556 u114 114),Z4830,Z5342⟩,⟨⟨Z1485,(R (R Z6866 u4 4) u35 35),Z1485,Z1485⟩,(R u121 Z2962 121),Z4948,(R Z5520 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z5597 u100 100) u127 127),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u65 Z1689 65),(R Z6912 u11 11),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z3378,Z5026⟩,⟨⟨Z477,Z5758,Z477,Z477⟩,Z2041,Z3885,Z5144⟩,⟨⟨(R u65 Z853 65),Z6032,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2345,Z4748,(R Z5248 u100 100)⟩,⟨⟨Z1223,Z6672,Z1223,Z1223⟩,(R u54 Z2722 54),Z4869,(R Z5367 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5622,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z7069 u19 19) u80 80),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,Z3581,Z5064⟩,⟨⟨(R u91 Z538 91),(R Z5796 u114 114),(R u91 Z538 91),(R u91 Z538 91)⟩,(R u57 Z2089 57),Z4124,(R Z5166 u114 114)⟩,⟨⟨(R Z912 u114 114),(R Z6188 u11 11),(R Z912 u114 114),(R Z912 u114 114)⟩,Z2407,Z4768,Z5278⟩,⟨⟨Z1288,(R Z6737 u4 4),Z1288,Z1288⟩,(R u62 (R u54 Z2792 54) 62),Z4895,Z5387⟩⟩,⟨⟨⟨Z297,Z5647,Z297,Z297⟩,⟨Z1898,(R Z7266 u11 11),Z1898,Z1898⟩,Z3718,(R Z5082 u114 114)⟩,⟨⟨Z647,(R Z5836 u127 127),Z647,Z647⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z4232 u114 114),Z5197⟩,⟨⟨Z1008,(R Z6304 u80 80),Z1008,Z1008⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z4792,Z5303⟩,⟨⟨(R (R (R u91 Z1391 91) u92 92) u123 123),(R Z6803 u4 4),(R (R (R u91 Z1391 91) u92 92) u123 123),(R (R (R u91 Z1391 91) u92 92) u123 123)⟩,(R u116 Z2911 116),(R Z4931 u114 114),Z5409⟩⟩,⟨⟨⟨(R u65 Z418 65),Z5714,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1973 u118 118),Z7519,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3784,(R Z5121 u114 114)⟩,⟨⟨(R u71 Z745 71),(R Z5956 u4 4),(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z2241 u123 123),(R Z4600 u114 114),(R Z5229 u114 114)⟩,⟨⟨(R u54 Z1083 54),Z6472,(R u54 Z1083 54),(R u54 Z1083 54)⟩,(R (R Z2634 u35 35) u52 52),Z4834,(R Z5346 u114 114)⟩,⟨⟨(R Z1498 u94 94),Z6885,(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u57 Z3030 57),Z4972,Z5556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5608,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z1698 65),(R Z6932 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3470,Z5039⟩,⟨⟨Z483,(R Z5774 u114 114),Z483,Z483⟩,Z2058,Z4012,Z5150⟩,⟨⟨Z875,Z6048,Z875,Z875⟩,(R u126 Z2380 126),Z4755,Z5261⟩,⟨⟨(R Z1229 u87 87),(R Z6715 u4 4),(R Z1229 u87 87),(R Z1229 u87 87)⟩,(R Z2767 u118 118),Z4876,Z5374⟩⟩,⟨⟨⟨Z267,Z5629,Z267,Z267⟩,⟨Z1805,Z7083,Z1805,Z1805⟩,Z3620,Z5068⟩,⟨⟨Z574,(R Z5804 u114 114),Z574,Z574⟩,(R u121 Z2119 121),(R Z4144 u100 100),Z5173⟩,⟨⟨(R u91 Z945 91),(R Z6212 u11 11),(R u91 Z945 91),(R u91 Z945 91)⟩,Z2432,Z4774,(R Z5286 u114 114)⟩,⟨⟨(R (R Z1313 u30 30) u58 58),(R (R Z6750 u4 4) u11 11),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2830,Z4905,Z5393⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5666 u100 100) u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1903,(R (R Z7294 u19 19) u80 80),Z1903,Z1903⟩,Z3733,(R Z5087 u127 127)⟩,⟨⟨Z653,(R (R Z5842 u114 114) u127 127),Z653,Z653⟩,(R u108 Z2175 108),Z4304,Z5201⟩,⟨⟨(R Z1017 u92 92),(R Z6340 u80 80),(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z2507,Z4796,Z5327⟩,⟨⟨(R u28 Z1406 28),(R (R Z6813 u4 4) u19 19),(R u28 Z1406 28),(R u28 Z1406 28)⟩,(R u57 Z2939 57),(R Z4936 u127 127),(R Z5509 u100 100)⟩⟩,⟨⟨⟨(R u65 Z427 65),Z5729,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z2007 71),(R Z7582 u19 19),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3835,(R Z5126 u127 127)⟩,⟨⟨(R u71 Z751 71),(R (R Z5972 u4 4) u80 80),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u124 (R u108 Z2278 108) 124),(R Z4680 u114 114),(R Z5234 u127 127)⟩,⟨⟨Z1114,Z6500,Z1114,Z1114⟩,(R u116 Z2645 116),(R Z4842 u100 100),(R Z5351 u127 127)⟩,⟨⟨(R u91 Z1585 91),Z6892,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u126 (R u121 Z3157 121) 126),Z4982,Z5569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z5585 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1614,Z6898,Z1614,Z1614⟩,(R (R Z3233 u61 61) u64 64),Z5005⟩,⟨⟨Z452,(R Z5740 u114 114),Z452,Z452⟩,(R u71 Z2018 71),Z3868,(R Z5131 u100 100)⟩,⟨⟨(R (R Z779 u8 8) u15 15),(R Z5996 u4 4),(R (R Z779 u8 8) u15 15),(R (R Z779 u8 8) u15 15)⟩,Z2310,Z4733,Z5240⟩,⟨⟨(R (R Z1128 u94 94) u118 118),Z6584,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R Z2665 u123 123),Z4855,(R (R Z5357 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5613,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1712,(R Z6965 u19 19),Z1712,Z1712⟩,Z3524,(R Z5053 u127 127)⟩,⟨⟨Z490,Z5780,Z490,Z490⟩,Z2076,Z4068,(R Z5156 u127 127)⟩,⟨⟨Z891,Z6092,Z891,Z891⟩,(R u126 Z2391 126),Z4760,Z5270⟩,⟨⟨(R u121 (R u91 Z1265 91) 121),(R Z6723 u4 4),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,(R u62 (R u54 Z2780 54) 62),Z4885,Z5379⟩⟩,⟨⟨⟨Z289,Z5635,Z289,Z289⟩,⟨(R Z1817 u67 67),Z7146,(R Z1817 u67 67),(R Z1817 u67 67)⟩,Z3707,Z5075⟩,⟨⟨Z599,(R Z5817 u114 114),Z599,Z599⟩,(R u121 Z2128 121),(R (R u3 Z4165 3) u114 114),(R Z5180 u114 114)⟩,⟨⟨(R u28 Z981 28),Z6248,(R u28 Z981 28),(R u28 Z981 28)⟩,(R Z2451 u127 127),Z4785,Z5294⟩,⟨⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z6780 u4 4) u19 19) u80 80),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R (R Z2875 u87 87) u127 127),Z4918,Z5400⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z5690 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1923,(R (R Z7398 u19 19) u80 80),Z1923,Z1923⟩,Z3759,Z5112⟩,⟨⟨Z696,(R Z5854 u114 114),Z696,Z696⟩,(R (R (R Z2213 u11 11) u35 35) u44 44),(R u3 Z4449 3),(R Z5207 u127 127)⟩,⟨⟨(R Z1070 u87 87),(R Z6404 u19 19),(R Z1070 u87 87),(R Z1070 u87 87)⟩,(R u121 Z2548 121),Z4827,Z5337⟩,⟨⟨Z1461,(R Z6836 u4 4),Z1461,Z1461⟩,(R u121 Z2959 121),Z4944,Z5516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5592 u100 100) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R Z6906 u11 11),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,Z3326,(R Z5015 u114 114)⟩,⟨⟨Z469,(R Z5751 u127 127),Z469,Z469⟩,(R u71 Z2023 71),Z3882,(R (R Z5137 u100 100) u127 127)⟩,⟨⟨(R u65 Z847 65),(R Z6012 u4 4),(R u65 Z847 65),(R u65 Z847 65)⟩,Z2336,Z4743,Z5244⟩,⟨⟨Z1219,(R Z6652 u35 35),Z1219,Z1219⟩,(R u124 (R u116 Z2710 116) 124),Z4864,(R (R Z5362 u100 100) u127 127)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z5618,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,⟨Z1729,(R Z7055 u19 19),Z1729,Z1729⟩,Z3564,(R Z5061 u100 100)⟩,⟨⟨(R u91 Z525 91),(R Z5787 u127 127),(R u91 Z525 91),(R u91 Z525 91)⟩,(R Z2082 u100 100),Z4108,Z5160⟩,⟨⟨Z902,(R Z6172 u11 11),Z902,Z902⟩,Z2401,Z4764,Z5274⟩,⟨⟨(R u121 (R u91 Z1274 91) 121),(R Z6732 u4 4),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R u62 (R u54 Z2787 54) 62),(R Z4890 u114 114),(R Z5384 u114 114)⟩⟩,⟨⟨⟨Z294,(R (R Z5642 u114 114) u127 127),Z294,Z294⟩,⟨Z1871,(R Z7203 u11 11),Z1871,Z1871⟩,Z3713,Z5079⟩,⟨⟨Z635,(R Z5824 u114 114),Z635,Z635⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z4188 u127 127),(R Z5191 u127 127)⟩,⟨⟨Z1002,Z6276,Z1002,Z1002⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z4789,(R Z5299 u114 114)⟩,⟨⟨(R u91 Z1384 91),(R Z6794 u4 4),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u54 Z2881 54),Z4927,(R Z5405 u114 114)⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z5699 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1931,Z7506,Z1931,Z1931⟩,Z3776,Z5118⟩,⟨⟨(R Z703 u94 94),(R (R Z5861 u114 114) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,(R u108 Z2222 108),(R Z4532 u114 114),Z5226⟩,⟨⟨Z1077,Z6452,Z1077,Z1077⟩,(R u54 Z2579 54),Z4831,Z5343⟩,⟨⟨Z1487,(R Z6869 u4 4),Z1487,Z1487⟩,(R u121 Z2963 121),Z4949,Z5535⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5598,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z1692 65),Z6918,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3452,Z5032⟩,⟨⟨Z478,Z5765,Z478,Z478⟩,Z2042,Z3976,Z5145⟩,⟨⟨(R u65 Z854 65),(R Z6036 u11 11),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2346,Z4751,(R Z5249 u100 100)⟩,⟨⟨Z1225,Z6688,Z1225,Z1225⟩,(R u54 Z2729 54),(R Z4870 u114 114),Z5369⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5624 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z7075 u35 35) u80 80),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,Z3582,Z5065⟩,⟨⟨(R Z541 u67 67),Z5799,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u57 Z2095 57),Z4128,Z5168⟩,⟨⟨(R Z913 u114 114),(R Z6192 u11 11),(R Z913 u114 114),(R Z913 u114 114)⟩,Z2413,Z4771,(R Z5279 u114 114)⟩,⟨⟨(R u28 Z1290 28),(R (R Z6741 u4 4) u35 35),(R u28 Z1290 28),(R u28 Z1290 28)⟩,Z2825,Z4898,(R Z5389 u127 127)⟩⟩,⟨⟨⟨Z298,(R Z5651 u127 127),Z298,Z298⟩,⟨Z1899,(R Z7267 u11 11),Z1899,Z1899⟩,Z3719,Z5083⟩,⟨⟨Z649,(R Z5838 u114 114),Z649,Z649⟩,(R u108 Z2163 108),Z4240,Z5198⟩,⟨⟨(R u116 Z1009 116),(R Z6308 u80 80),(R u116 Z1009 116),(R u116 Z1009 116)⟩,(R u108 Z2485 108),(R Z4793 u114 114),Z5304⟩,⟨⟨(R (R (R u91 Z1392 91) u92 92) u123 123),(R (R Z6807 u4 4) u19 19),(R (R (R u91 Z1392 91) u92 92) u123 123),(R (R (R u91 Z1392 91) u92 92) u123 123)⟩,Z2914,Z4932,Z5412⟩⟩,⟨⟨⟨(R u65 Z421 65),(R Z5719 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1974 u118 118),Z7543,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3789,Z5122⟩,⟨⟨(R u71 Z746 71),(R Z5960 u4 4),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u124 (R u108 Z2271 108) 124),(R u3 Z4633 3),Z5230⟩,⟨⟨Z1088,Z6476,Z1088,Z1088⟩,(R (R (R Z2637 u19 19) u35 35) u52 52),Z4835,Z5347⟩,⟨⟨Z1553,Z6887,Z1553,Z1553⟩,(R u57 Z3032 57),Z4975,Z5559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5609,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z1700 65),(R (R Z6933 u19 19) u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z3473,(R Z5042 u114 114)⟩,⟨⟨Z485,(R Z5775 u114 114),Z485,Z485⟩,Z2059,(R Z4028 u114 114),(R Z5151 u114 114)⟩,⟨⟨Z877,Z6056,Z877,Z877⟩,(R u126 Z2382 126),(R Z4756 u100 100),(R Z5262 u114 114)⟩,⟨⟨(R Z1231 u87 87),(R (R Z6716 u4 4) u80 80),(R Z1231 u87 87),(R Z1231 u87 87)⟩,(R Z2769 u118 118),(R Z4877 u114 114),Z5375⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u8 8),(R Z5631 u127 127),(R (R (R Z268 u2 2) u5 5) u8 8),(R (R (R Z268 u2 2) u5 5) u8 8)⟩,⟨(R (R Z1813 u67 67) u100 100),Z7084,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,Z3652,Z5069⟩,⟨⟨(R u108 Z576 108),(R (R Z5806 u114 114) u127 127),(R u108 Z576 108),(R u108 Z576 108)⟩,(R u121 Z2121 121),Z4152,Z5174⟩,⟨⟨(R u91 Z952 91),(R Z6232 u11 11),(R u91 Z952 91),(R u91 Z952 91)⟩,Z2438,(R Z4778 u114 114),Z5287⟩,⟨⟨Z1322,(R (R Z6756 u4 4) u11 11),Z1322,Z1322⟩,Z2836,Z4908,Z5394⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5669 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1905,(R (R Z7300 u35 35) u80 80),Z1905,Z1905⟩,Z3735,Z5102⟩,⟨⟨Z654,Z5844,Z654,Z654⟩,(R u108 Z2177 108),Z4392,(R Z5202 u114 114)⟩,⟨⟨Z1032,(R Z6348 u80 80),Z1032,Z1032⟩,(R u57 Z2509 57),(R Z4798 u127 127),(R Z5328 u100 100)⟩,⟨⟨(R u28 Z1408 28),(R (R Z6815 u4 4) u19 19),(R u28 Z1408 28),(R u28 Z1408 28)⟩,(R u57 Z2945 57),Z4939,Z5511⟩⟩,⟨⟨⟨(R u65 Z428 65),(R Z5732 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z2010 71),(R Z7624 u19 19),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3840,(R Z5127 u100 100)⟩,⟨⟨Z770,(R Z5976 u4 4),Z770,Z770⟩,(R u124 (R u108 Z2280 108) 124),(R (R u3 Z4681 3) u114 114),(R Z5235 u100 100)⟩,⟨⟨(R Z1123 u94 94),Z6512,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u116 Z2646 116),(R Z4845 u100 100),(R Z5352 u100 100)⟩,⟨⟨(R u91 Z1591 91),Z6893,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u126 Z3198 126),Z4983,(R Z5571 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16032 ok16032)
